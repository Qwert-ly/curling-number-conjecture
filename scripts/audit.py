"""Fail if a public proof is missing or its axioms exceed the stated allowlist."""

import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
ORIGINAL = "Arxiv.«0912.2382».curling_number_conjecture"
NAMES = ["Curling." + n for n in ("termination", "recurrence", "finiteTrace", "uniform", "eight")]


def audit():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if (config["challenge_module"], config["solution_module"]) != ("Challenge", "Solution"):
        raise SystemExit("Unexpected comparison targets")
    if config["theorem_names"] != NAMES or set(config["permitted_axioms"]) != APPROVED:
        raise SystemExit("Check the list of public claims and permitted axioms")
    if "external_kernels" in config:
        raise SystemExit("The registry supplies its own external kernels")
    report = subprocess.run(
        ["lake", "env", "lean", "Verify.lean"], cwd=ROOT, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
    )
    print(report.stdout, end="")
    report.check_returncode()
    for name in [ORIGINAL, *NAMES]:
        found = re.findall(
            rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", report.stdout
        )
        if len(found) != 1:
            raise SystemExit(f"Missing or repeated report for {name}")
        extra = {a.strip() for a in found[0].split(",")} - APPROVED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {sorted(extra)}")


if __name__ == "__main__":
    audit()
