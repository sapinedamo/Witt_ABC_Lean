"""Rebuild the refined Campana and H16 proof package from Lean and the pinned Project 11 export."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import zstandard

import replay_campana_extra as common
from replay_campana_extra import ROOT, SOLUTION, restore, sha256, upstream_archive
WORK = common.WORK = Path("tmp/Counted")
REGISTER = common.REGISTER = Path("Provenance/Counted.json")
CONFIG = common.CONFIG = Path("Independent/nanoda_counted.json")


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
    parser.add_argument("--direct", action="store_true", help="Use the active LEAN_PATH.")
    parser.add_argument("--replay-only", action="store_true", help="Check existing compressed artifacts.")
    options = parser.parse_args()
    if options.replay_only:
        os.chdir(ROOT)
        proof = Path("Independent/Counted.ndjson.zst")
        common.verify(json.loads(REGISTER.read_bytes()), options.checker, proof_extension=proof)
        return
    os.chdir(ROOT)
    os.environ["WITT_COUNTED"] = "1"
    import compose_bounds11 as producer

    if not producer.counted:
        raise ValueError("Wrong proof export mode")
    executable = shutil.which(options.exporter)
    checker = shutil.which(options.checker)
    if not executable or not checker:
        raise FileNotFoundError("Specify lean4export and nanoda_bin executable paths.")
    solution = upstream_archive()
    restore(SOLUTION, solution, producer.MIT)
    roots = ["WittABC.Project11.HeightCounted", "WittABC.Campana.Merged", "--", *producer.targets.values()]
    local = WORK / "local.ndjson"
    extension = WORK / "extension.ndjson"
    scripts = Path("Scripts/Verification")
    run(([] if options.direct else [options.lake, "env"]) + [executable, *roots], local)
    run([sys.executable, scripts / "compose_bounds11.py"], WORK / "compose.log")
    run([sys.executable, scripts / "intern_bounds11.py"], WORK / "intern.log")
    metadata = json.loads((WORK / "composition.json").read_bytes())
    expected = metadata["external_declarations"] + metadata["additional_declarations"] + len(producer.targets)
    combined = hashlib.sha256()
    for path in (SOLUTION, extension):
        with path.open("rb") as file:
            while block := file.read(4 * 1024 * 1024):
                combined.update(block)
    log = Path("Logs/CountedNanoda.txt")
    log.parent.mkdir(exist_ok=True)
    replay = Path(__file__).relative_to(ROOT)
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
        project11_readable_revision=json.loads(Path("Provenance/AAC11.json").read_bytes())["commit"],
        proof_extension="Independent/Counted.ndjson.zst",
    )
    shutil.copyfile(archives[-1], "Independent/Counted.ndjson.zst")
    REGISTER.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf8", newline="\n")
    run([sys.executable, replay, "--replay-only", "--checker", checker], log)
    result = log.read_text(encoding="utf8")
    if f"Checked {expected} declarations with no errors" not in result:
        raise ValueError("Missing kernel verification verdict")
    for name, decimal in zip(producer.targets, ("Counted", "525339", "52060", "52280", "52528", "52528",
                                               "51784", "52017", "52276", "52276"), strict=True):
        signature = result.split(f"theorem WittABCIndependent.{name} :")[1].split(":=")[0]
        if decimal not in signature or (name != "assembleCounted" and "Counted" in signature):
            raise ValueError(f"Unexpected signature for {name}")
        if name.startswith(("campana", "hyperbolic")) and "PrimitiveSum" not in signature:
            raise ValueError(f"Unexpected signature for {name}")
    # Match Git LF normalization when hashing the transcript.
    log.write_text(result, encoding="utf8", newline="\n")
    metadata.update(checked_declarations=expected, checked_log=log.as_posix(), log_sha256=sha256(log))
    REGISTER.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf8", newline="\n")
    print(result.strip().splitlines()[-1])


if __name__ == "__main__":
    main()
