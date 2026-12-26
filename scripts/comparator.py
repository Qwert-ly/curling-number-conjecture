"""Run the template's three-kernel check on Linux using the pinned Lean installation."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    if not sys.platform.startswith("linux") or not shutil.which("bwrap"):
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
        subprocess.run(
            ["lake", "comparator", "--config", str(judge)], cwd=ROOT, check=True
        )


if __name__ == "__main__":
    main()
