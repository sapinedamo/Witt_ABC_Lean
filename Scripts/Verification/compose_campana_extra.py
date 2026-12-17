"""Rebuild the Campana proof package from Lean and the pinned Project 11 export."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import zstandard

from replay_campana_extra import (
    CONFIG, REGISTER, ROOT, SOLUTION, WORK, restore, sha256, upstream_archive,
)


def compress(source):
    path = source.with_suffix(".ndjson.zst")
    with source.open("rb") as file, path.open("wb") as out:
        zstandard.ZstdCompressor(level=5, threads=1).copy_stream(file, out)
    return path


def run(command, output):
    print("Running", *command, flush=True)
    with output.open("wb") as file:
        subprocess.run(command, stdout=file, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--exporter", default="lean4export")
    parser.add_argument("--checker", default="nanoda_bin")
    options = parser.parse_args()
    os.chdir(ROOT)
    os.environ["WITT_CAMPANA_EXTRA"] = "1"
    import compose_bounds11 as producer

    if not producer.campana_extra:
        raise ValueError("Wrong proof export mode")
    executable = shutil.which(options.exporter)
    checker = shutil.which(options.checker)
    if not executable or not checker:
        raise FileNotFoundError("Specify lean4export and nanoda_bin executable paths.")
    solution = upstream_archive()
    restore(SOLUTION, solution, producer.MIT)
    module = "WittABC.Campana.BoundsExtra"
    roots = [module, "--", *producer.targets.values()]
    local = WORK / "local.ndjson"
    extension = WORK / "extension.ndjson"
    scripts = Path("Scripts/Verification")
    run([options.lake, "env", executable, *roots], local)
    run([sys.executable, scripts / "compose_bounds11.py"], WORK / "compose.log")
    run([sys.executable, scripts / "intern_bounds11.py"], WORK / "intern.log")
    metadata = json.loads((WORK / "composition.json").read_bytes())
    expected = metadata["external_declarations"] + metadata["additional_declarations"] + len(producer.targets)
    combined = hashlib.sha256()
    for path in (SOLUTION, extension):
        with path.open("rb") as file:
            while block := file.read(4 * 1024 * 1024):
                combined.update(block)
    manuscripts = json.loads(REGISTER.read_bytes())["manuscripts"]
    for name, digest in manuscripts.items():
        source = Path(name)
        if source.is_file() and sha256(source) != digest:
            raise ValueError(f"Manuscript SHA-256 mismatch for {source}")
    log = Path("Logs/CampanaExtraNanoda.txt")
    log.parent.mkdir(exist_ok=True)
    replay = scripts / "replay_campana_extra.py"
    archives = (solution, compress(local), compress(extension))
    metadata.update(
        source_bytes=SOLUTION.stat().st_size,
        interned_sha256=combined.hexdigest(),
        extension_sha256=sha256(extension),
        compressed={path.name: sha256(path) for path in archives},
        config=CONFIG.as_posix(),
        config_sha256=sha256(CONFIG),
        checker="Nanoda distributed with Lean 4.36.0",
        checker_sha256=sha256(Path(checker)),
        exporter_sha256=sha256(Path(executable)),
        toolchain=Path("lean-toolchain").read_text().strip(),
        export_command=" ".join(["lake", "env", "lean4export", *roots]),
        replay_script=replay.as_posix(),
        manuscripts=manuscripts,
        project11_readable_revision=json.loads(Path("Provenance/AAC11.json").read_bytes())["commit"],
    )
    REGISTER.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf8", newline="\n")
    run([sys.executable, replay, "--checker", checker], log)
    result = log.read_text(encoding="utf8")
    if f"Checked {expected} declarations with no errors" not in result:
        raise ValueError("Missing kernel verification verdict")
    for name, decimal in zip(producer.targets, ("53754", "54065", "54065"), strict=True):
        signature = result.split(f"theorem WittABCIndependent.{name} :")[1].split(":=")[0]
        if decimal not in signature or "PrimitiveSum" not in signature or "Uniform" in signature:
            raise ValueError(f"Unexpected signature for {name}")
    # Match Git LF normalization when hashing the transcript.
    log.write_text(result, encoding="utf8", newline="\n")
    metadata.update(checked_declarations=expected, checked_log=log.as_posix(), log_sha256=sha256(log))
    REGISTER.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf8", newline="\n")
    print(result.strip().splitlines()[-1])


if __name__ == "__main__":
    main()
