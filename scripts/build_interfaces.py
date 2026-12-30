"""Compile the shared signature catalog from verified text sources."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
from runtime import build, read, rel, sha, version


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".rh-cache")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--task", action="append", help="limit a local cache to selected tasks")
    args = parser.parse_args()
    modules = read(ROOT / "partition_plan.json")["modules"]
    expected = read(ROOT / "interface_sha256.json")
    if args.task:
        selected = set()
        for tid in args.task:
            contract = read(ROOT / "tasks" / tid / "verifier/interface.json")
            selected.update(contract["upstream"] + contract["modules"])
        modules = {m: modules[m] for m in selected}
    compiler = version()
    print(compiler, flush=True)
    for m in modules:
        if sha(ROOT / "interfaces" / rel(m)) != expected[m]:
            raise ValueError(f"interface digest mismatch: {m}")
    out = args.output.resolve()
    if out.exists():
        parser.error(f"choose a fresh output directory: {out}")
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "cache"
        checks = build(modules, ROOT / "interfaces", stage / "lib", args.workers)
        manifest = {"compiler": compiler, "objects": checks,
                    "sources": {m: expected[m] for m in checks}}
        (stage / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
        stage.rename(out)


if __name__ == "__main__":
    main()
