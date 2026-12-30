"""Shared paths, compiler settings and dependency scheduling for Lean 4.35.0."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import subprocess

FLAGS = [
    "-j", "1", "--tstack=400000", "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", "-DmaxHeartbeats=4000000",
]
LEAN = os.environ.get("LEAN", "lean")


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rel(module, suffix=".lean"):
    return Path(module.replace(".", "/") + suffix)


def filenames(modules):
    return {m: rel(m) if m != modules[-1] else Path("Problem.lean") for m in modules}


def lean_env(lib):
    # LEAN_PATH must contain only the pinned external packages, never a project build.
    packages = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    paths = [lib, *(Path(p).resolve() for p in packages if p)]
    for path in paths[1:]:
        if (path / "Main.olean").exists() or (path / "Lib/Speed.olean").exists():
            raise ValueError(f"project modules in external search path: {path}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
    if Path(LEAN).is_absolute():
        env["PATH"] = str(Path(LEAN).parent) + os.pathsep + env["PATH"]
    return env


def version():
    result = subprocess.check_output([LEAN, "--version"], text=True).strip()
    if "version 4.35.0," not in result:
        raise RuntimeError(f"expected Lean 4.35.0, got {result}")
    return result


def compile_module(module, src, lib, search=None, **options):
    obj = lib / rel(module, ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    if "user" in options:
        os.chown(obj.parent, options["user"], options["group"])
    proc = subprocess.run(
        [LEAN, *FLAGS, "-o", obj, rel(module)], cwd=src, env=lean_env(search or lib),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
        **options,
    )
    if proc.returncode or not obj.is_file():
        raise ValueError(f"compilation failed for {module}\n{proc.stdout[-4000:]}")
    return sha(obj)


def build(modules, sources, lib, workers):
    """Release a module to the compiler as soon as all local imports finish."""
    order = TopologicalSorter({m: spec["imports"] for m, spec in modules.items()})
    order.prepare()
    checks = {}
    jobs = {}
    with ThreadPoolExecutor(workers) as pool:
        while order.is_active():
            for m in order.get_ready():
                jobs[pool.submit(compile_module, m, sources, lib)] = m
            for job in wait(jobs, return_when=FIRST_COMPLETED).done:
                module = jobs.pop(job)
                checks[module] = job.result()
                order.done(module)
                if len(checks) % 20 == 0 or len(checks) == len(modules):
                    print(f"compiled {len(checks)}/{len(modules)}", flush=True)
    return checks
