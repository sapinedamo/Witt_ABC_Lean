"""Check the two additional Campana bounds and their hyperbolic consequence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

import zstandard

ROOT = Path(__file__).resolve().parents[2]
WORK = Path("tmp/CampanaExtra")
REGISTER = Path("Provenance/CampanaExtra.json")
CONFIG = Path("Independent/nanoda_campana_extra.json")
SOLUTION = Path("tmp/Bounds11/solution.ndjson")


def sha256(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def upstream_archive():
    archive = SOLUTION.with_suffix(".ndjson.zst")
    if archive.is_file():
        return archive
    return Path("tmp/AAC4/solution.ndjson.zst")


def transfer(path, expected, out=None, combined=None):
    """Verify one stream, optionally piping it to a checker or expanding it on disk."""
    digest = hashlib.sha256()
    with path.open("rb") as file, zstandard.ZstdDecompressor().stream_reader(file) as stream:
        while chunk := stream.read(4 * 1024 * 1024):
            digest.update(chunk)
            if combined is not None:
                combined.update(chunk)
            if out is not None:
                out.write(chunk)
    if digest.hexdigest() != expected:
        raise ValueError(f"Uncompressed SHA-256 mismatch for {path}")


def restore(path, archive, expected):
    """Refuse to overwrite a different existing input."""
    if path.exists():
        if sha256(path) != expected:
            raise ValueError(f"Different producer input already exists at {path}")
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as out:
        transfer(archive, expected, out)


def verify(lock, checker, *, proof_extension=None):
    solution = upstream_archive()
    extension = proof_extension or WORK / "extension.ndjson.zst"
    local = WORK / "local.ndjson.zst"
    if sha256(CONFIG) != lock["config_sha256"]:
        raise ValueError("Unexpected Nanoda configuration")
    if sha256(solution) != lock["compressed"]["solution.ndjson.zst"]:
        raise ValueError("Compressed SHA-256 mismatch for the Project 11 export")
    if sha256(extension) != lock["compressed"]["extension.ndjson.zst"]:
        raise ValueError("Compressed SHA-256 mismatch for the proof extension")
    if proof_extension is None:
        if sha256(local) != lock["compressed"][local.name]:
            raise ValueError("Compressed SHA-256 mismatch for the local producer input")
        transfer(local, lock["local_sha256"])

    def feed(out):
        combined = hashlib.sha256()
        transfer(solution, lock["solution_sha256"], out, combined)
        transfer(extension, lock["extension_sha256"], out, combined)
        if combined.hexdigest() != lock["interned_sha256"]:
            raise ValueError("Combined SHA-256 mismatch")
        print("Combined SHA-256", combined.hexdigest(), flush=True)

    if checker is None:
        feed(None)
        print("Stream integrity only. Kernel replay was skipped.")
        return
    with subprocess.Popen([checker, CONFIG], stdin=subprocess.PIPE) as process:
        with process.stdin as pipe:
            feed(pipe)
        if code := process.wait():
            raise subprocess.CalledProcessError(code, process.args)


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", default="nanoda_bin")
    parser.add_argument("--digest-only", action="store_true")
    parser.add_argument("--extract-inputs", action="store_true",
                        help="Also expand both producer inputs, requiring about 2.4 GB.")
    args = parser.parse_args()
    lock = json.loads(REGISTER.read_bytes())
    verify(lock, None if args.digest_only else args.checker)
    if args.extract_inputs:
        restore(SOLUTION, upstream_archive(), lock["solution_sha256"])
        restore(WORK / "local.ndjson", WORK / "local.ndjson.zst", lock["local_sha256"])


if __name__ == "__main__":
    main()
