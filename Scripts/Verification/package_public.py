"""Build the public source and proof archives for the checked applications."""

import hashlib
import json
import os
from pathlib import Path
import tempfile
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile

ROOT = Path(__file__).resolve().parents[2]
VERSION = "0.3.1"
NAME = f"Witt_ABC_Lean-{VERSION}"
PREFIX = "Witt_ABC_Lean/"
BUFFER = 4 * 1024 * 1024
ROOT_FILES = (
    ".gitattributes", ".gitignore", ".zenodo.json", "CITATION.cff", "LICENSE",
    "NOTICE", "README.md", "lake-manifest.json", "lakefile.lean",
    "lean-toolchain", "WittABC.lean",
)
EVIDENCE = (
    "Logs/HeightNanoda.txt", "Logs/ClosureNanoda.txt", "Logs/AACNanoda.txt",
    "Logs/HeightAxioms.txt", "Logs/ClosureAxioms.txt", "Logs/HeightBoundary.txt",
    "Provenance/Height.json", "Provenance/Closure.json",
    "Independent/nanoda_height.json", "Independent/nanoda_closure.json",
    "Tests/Height.lean", "Tests/Closure.lean", "Tests/CampanaExtra.lean",
    "Provenance/AAC11.json", "Provenance/CampanaExtra.json",
    "Independent/nanoda_campana_extra.json",
    "Reports/CampanaExtra.md", "Reports/CampanaExtraInventory.json",
    "Logs/CampanaExtraAxioms.txt", "Logs/CampanaExtraBuild.txt",
    "Logs/CampanaExtraNanoda.txt", "Logs/CampanaExtraReplay.txt",
)
SCRIPTS = (
    "package_public.py", "replay_height.py", "replay_closure.py",
    "compose_bounds11.py", "intern_bounds11.py", "height_laurent.py",
    "compose_campana_extra.py", "replay_campana_extra.py",
)


def file_digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def source_files():
    names = set(ROOT_FILES + EVIDENCE)
    names.update("Scripts/Verification/" + script for script in SCRIPTS)
    for directory in ("WittABC", "Vendor/OpenAI"):
        names.update(path.relative_to(ROOT).as_posix()
                     for path in (ROOT / directory).rglob("*.lean"))
    names.update(("Vendor/OpenAI/LICENSE", "Vendor/Project11/LICENSE",
                  "Vendor/Project11/NOTICE"))
    return {name: ROOT / name for name in sorted(names)}


def proof_files():
    paths = {}
    hashes = {}
    for section in ("Closure", "Height", "CampanaExtra"):
        lock = json.loads((ROOT / f"Provenance/{section}.json").read_bytes())
        for file, digest in lock["compressed"].items():
            folder = "Bounds11" if file == "solution.ndjson.zst" else section
            name = f"tmp/{folder}/{file}"
            path = ROOT / name
            if not path.exists() and file == "solution.ndjson.zst":
                path = ROOT / "tmp/AAC4" / file
            if name in hashes and hashes[name] != digest:
                raise ValueError(f"Conflicting proof registers for {name}")
            paths[name] = path
            hashes[name] = digest
    return paths, hashes


def make_archive(archive, paths, expected):
    with ZipFile(archive, "w") as out:
        for name, path in sorted(paths.items()):
            method = ZIP_STORED if name.endswith(".zst") else ZIP_DEFLATED
            out.write(path, PREFIX + name, compress_type=method)
    with ZipFile(archive) as reader:
        if set(reader.namelist()) != {PREFIX + name for name in expected}:
            raise ValueError(f"Unexpected files in {archive}")
        for name, digest in expected.items():
            with reader.open(PREFIX + name) as entry:
                actual = hashlib.sha256()
                while block := entry.read(BUFFER):
                    actual.update(block)
                if actual.hexdigest() != digest:
                    raise ValueError(f"Digest mismatch in {name}")


def main():
    out = ROOT / "dist" / f"publication-{VERSION}"
    out.mkdir(parents=True, exist_ok=True)
    sources = source_files()
    proofs, proof_hashes = proof_files()
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        stage = Path(tmp)
        source = stage / f"{NAME}-source.zip"
        proof = stage / f"{NAME}-proofs.zip"
        make_archive(source, sources, {k: file_digest(v) for k, v in sources.items()})
        make_archive(proof, proofs, proof_hashes)
        sums = stage / "SHA256SUMS"
        sums.write_text("".join(f"{file_digest(p)}  {p.name}\n" for p in (source, proof)),
                        encoding="ascii", newline="\n")
        for path in (source, proof, sums):
            os.replace(path, out / path.name)
    print(f"Verified {len(sources)} source files and {len(proofs)} proof streams.")
    print((out / "SHA256SUMS").read_text(encoding="ascii"), end="")


if __name__ == "__main__":
    main()
