"""Check the revision, and optionally compare the public files on Zenodo."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://zenodo.org/records/24545866/files/"
ORIGINAL = {
    "Ren_No_uniform_weakening_v005.pdf": (129457, "5509a60d829b35dd387178bd1895873bcf2763846abaf66e261a380d2a13f082"),
    "Ren_No_uniform_weakening_v005.tex": (35762, "8293c3cecfb0a12f1b6191a4abb165dbd1e942091bec71e36b0a21da12f568eb"),
}
REVISION = {
    "Ren_Lean_revision.pdf": (119772, "f3a266b337d9d6ba802804465dd4b19d5c2cfdf0427b7482c2bfe41bd971561b"),
    "Ren_Lean_revision.tex": (29092, "1a8e1043971b94dbd9c74b1a9683a1493b9f5ac5f3f34dc1a98b71d914aff62c"),
}


def compare(name, body, expected):
    got = (len(body), hashlib.sha256(body).hexdigest())
    if got != expected:
        raise ValueError(f"Size or SHA-256 mismatch for {name}")
    print(f"PASS {name}  {got[0]} bytes  {got[1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true", help="also compare the two original files")
    args = parser.parse_args()
    print("Revised manuscript")
    for name, expected in REVISION.items():
        compare(name, (ROOT / "manuscript" / name).read_bytes(), expected)
    if args.online:
        print("Jiaxuan Ren, Zenodo v006, DOI 10.5281/zenodo.24545866")
        for name, expected in ORIGINAL.items():
            req = Request(BASE + name + "?download=1", headers={"User-Agent": "TDA-Lean-source-check/1.0"})
            with urlopen(req, timeout=60) as r:
                data = r.read(expected[0] + 1)
            compare(name, data, expected)


if __name__ == "__main__":
    main()
