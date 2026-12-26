"""Fetch just the Mathlib modules imported by this development and their dependencies."""

from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
imports = set()
for path in [*root.glob("*.lean"), *(root / "Curling").glob("*.lean")]:
    imports.update(re.findall(
        r"^(?:public )?import (Mathlib(?:\.\w+)*)\s*$", path.read_text("utf-8"), re.M
    ))
if not imports:
    raise SystemExit("Could not find Mathlib imports")
subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=root, check=True)
