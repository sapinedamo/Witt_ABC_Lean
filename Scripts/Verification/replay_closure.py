"""Reconstruct and check Campana 53.449 from the packaged proof streams."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess

import zstandard

os.chdir(Path(__file__).resolve().parents[2])
work = Path("tmp/Closure")
lock = json.loads(Path("Provenance/Closure.json").read_bytes())


def stream(name, out, digest):
    file = name + ".ndjson.zst"
    src = (Path("tmp/Bounds11") if name == "solution" else work) / file
    if name == "solution" and not src.exists():
        src = Path("tmp/AAC4") / file
    with src.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != lock["compressed"][file]:
            raise ValueError(f"Unexpected SHA-256 for {src}")
        f.seek(0)
        with zstandard.ZstdDecompressor().stream_reader(f) as inp:
            while buf := inp.read(4 * 1024 * 1024):
                digest.update(buf)
                if out is not None:
                    out.write(buf)


def expand(out):
    digest = hashlib.sha256()
    stream("solution", out, digest)
    if digest.hexdigest() != lock["solution_sha256"]:
        raise ValueError("Upstream export digest mismatch")
    stream("extension", out, digest)
    if digest.hexdigest() != lock["interned_sha256"]:
        raise ValueError("Combined export digest mismatch")
    print("Combined proof digest", digest.hexdigest(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", default="nanoda_bin")
    parser.add_argument("--digest-only", action="store_true")
    parser.add_argument("--local-export", action="store_true")
    args = parser.parse_args()
    if args.local_export:
        digest = hashlib.sha256()
        with (work / "local.ndjson").open("wb") as out:
            stream("local", out, digest)
        if digest.hexdigest() != lock["local_sha256"]:
            raise ValueError("Local export digest mismatch")
    if args.digest_only:
        expand(None)
        print("Only stream integrity was tested.")
        return
    with (work / "interned.ndjson").open("wb") as out:
        expand(out)
    subprocess.run([args.checker, lock["config"]], check=True)


if __name__ == "__main__":
    main()
