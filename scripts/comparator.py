"""Run the template's three-kernel check on Linux using the pinned Lean installation."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
KERNELS = ("Lean default", "nanoda", "con-ron")


def check_report(result, expected_names):
    """Accept only a sandboxed run that checked all requested statements and kernels."""
    if result.get("sandboxed") is not True or result.get("judgement") != "accepted":
        raise SystemExit("Comparator did not accept the solution in a sandbox.")
    report = result["report"]
    if report["config"]["theorem_names"] != expected_names:
        raise SystemExit("Comparator reported a different list of claims.")
    for key in ("compare_statements", "check_axioms"):
        if report[key]["judgement"] != "success":
            raise SystemExit(f"Comparator did not complete {key}.")
    for kernel in KERNELS:
        if report["kernel_reports"][kernel]["judgement"] != "success":
            raise SystemExit(f"Missing successful kernel replay for {kernel}.")


def summarize(result):
    report = result["report"]
    names = report["config"]["theorem_names"]
    lines = [
        "### Lean Comparator on Linux",
        "",
        f"**{result['judgement']}** · `sandboxed: {json.dumps(result['sandboxed'])}` · bubblewrap",
        "",
        "| Check | Result |", "| --- | --- |",
        f"| Statement comparison | {report['compare_statements']['judgement']} |",
        f"| Axiom check | {report['check_axioms']['judgement']} |",
    ]
    for kernel in KERNELS:
        lines.append(f"| {kernel} | {report['kernel_reports'][kernel]['judgement']} |")
    lines.extend(["", f"**{len(names)} verified declarations**", ""])
    lines.extend(f"- `{name}`" for name in names)
    summary = "\n".join(lines) + "\n"
    print(summary)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as handle:
            handle.write(summary)


def main():
    bwrap = shutil.which("bwrap")
    if not sys.platform.startswith("linux") or not bwrap:
        raise SystemExit("Use Linux with bubblewrap for the sandboxed comparison.")
    prefix = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=ROOT, encoding="utf-8"
    ).strip())
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if "external_kernels" in config:
        raise SystemExit("Only the verifier may supply external_kernels")
    config.pop("enable_nanoda", None)
    config["external_kernels"] = {
        name: [str(prefix / "bin" / binary)]
        for name, binary in (("nanoda", "nanoda_bin"), ("con-ron", "con-ron"))
    }
    with tempfile.TemporaryDirectory() as temp:
        judge = Path(temp) / "judge.json"
        judge.write_text(json.dumps(config), encoding="utf-8")
        proc = subprocess.run(
            ["lake", "comparator", "--config", str(judge), "--json"],
            cwd=ROOT, env={**os.environ, "COMPARATOR_BWRAP": bwrap},
            stdout=subprocess.PIPE, encoding="utf-8",
        )
        if proc.returncode:
            print(proc.stdout, file=sys.stderr)
            proc.check_returncode()
        result = json.loads(proc.stdout)
        check_report(result, config["theorem_names"])
        summarize(result)


if __name__ == "__main__":
    main()
