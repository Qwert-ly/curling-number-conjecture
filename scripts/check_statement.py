"""Compare the definitions and original theorem header to the pinned upstream text.

Pass the upstream CurlingNumberConjecture.lean as an optional argument for
a direct comparison. The offline fingerprints cover UTF-8 with LF endings.
This is a source regression check. Comparator checks the elaborated claims.
"""

import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
DEFINITIONS = ("Challenge.lean", "Curling/Basic.lean")
FRAGMENTS = [
    (r"^noncomputable def k [^\n]*\n[^\n]*",
     "62614e92f4dcf2e01250fa5659119b699133a9af0b261a64fc53f232b7150019", DEFINITIONS),
    (r"^noncomputable def S [^\n]*(?:\n[^\n]*){3}",
     "7e9c89497ce69bd3e4f3077a73f535873c65405ca848e40add3314ed74388100", DEFINITIONS),
    (r"^theorem curling_number_conjecture [^\n]*",
     "67450b9898ca31e0b7d90907a407420a88ac16ff843e44db3cb98049d68ace95",
     ("Curling/Termination.lean",)),
]


def extract(path, pattern):
    hits = re.findall(pattern, path.read_text(encoding="utf-8"), re.MULTILINE)
    if len(hits) != 1:
        raise SystemExit(f"Expected one match for {pattern!r} in {path}")
    return hits[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", nargs="?", type=Path)
    args = parser.parse_args()
    for pattern, expected, files in FRAGMENTS:
        for name in files:
            part = extract(ROOT / name, pattern)
            if hashlib.sha256(part.encode("utf-8")).hexdigest() != expected:
                raise SystemExit(f"Unexpected source text in {name}. Check {pattern!r}.")
            if args.upstream and part != extract(args.upstream, pattern):
                raise SystemExit(f"{name} differs from {args.upstream}")
    print(f"Definitions and original theorem header match the fingerprints for {FC}.")
    if args.upstream:
        print("Direct comparison with the supplied source also passed.")


if __name__ == "__main__":
    main()
