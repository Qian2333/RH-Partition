"""Run only in the disposable selection stage of a Harbor agent build."""
import json
from pathlib import Path
import shutil
import sys

root = Path(__file__).resolve().parents[1]
target = Path(sys.argv[2])
target.mkdir(parents=True, exist_ok=True)
modules = json.loads(Path(sys.argv[1]).read_text())
known = json.loads((root / "interface_sha256.json").read_text())
for module in modules:
    if module not in known:
        raise ValueError(f"unknown ancestor: {module}")
    for base, ext in ((root / "interfaces", ".lean"), (root / "cache/lib", ".olean")):
        path = Path(module.replace(".", "/") + ext)
        (target / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(base / path, target / path)
