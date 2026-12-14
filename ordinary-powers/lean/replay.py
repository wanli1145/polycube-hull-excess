#!/usr/bin/env python3
"""Export named theorems and replay their transitive dependencies in Lean4Lean.

Example: python3 -Bu run.py --out weight -m Allocation Ordinary.weight_bound
Set LEAN_BIN, MATH_PACKAGES and LEAN_BUILD before running this script.
Use one -m per module and a new output directory per run. No compilation is done.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-m", "--module", required=True, action="append")
parser.add_argument("--out", required=True, help="new subdirectory beside this script")
parser.add_argument("theorems", nargs="+")
args = parser.parse_args()
if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", args.out):
    parser.error("use a simple output directory name")
if len(set(args.theorems)) != len(args.theorems):
    parser.error("duplicate theorem name")
if any(not re.fullmatch(r"[\w']+(?:\.[\w']+)*", name) for name in args.module + args.theorems):
    parser.error("expected ordinary names separated by dots")

tools = Path(os.environ["LEAN_BIN"]).expanduser().resolve(strict=True)
packages = Path(os.environ["MATH_PACKAGES"]).expanduser().resolve(strict=True)
build = Path(os.environ["LEAN_BUILD"]).expanduser().resolve(strict=True)
paths = [build] + sorted(packages.glob("*/.lake/build/lib/lean"))
env = dict(os.environ, PATH=str(tools)+os.pathsep+os.environ.get("PATH",""),
           LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, paths)))
out = here / args.out
out.mkdir()
log = out / "lean4lean.log"
summary = out / "summary.log"

def report(*items):
    print(*items, flush=True)
    with summary.open("a", encoding="utf-8") as f:
        print(*items, file=f)

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for data in iter(lambda: f.read(2**20), b""):
            h.update(data)
    return h.hexdigest()

def require(ok, message):
    if not ok:
        report("FAIL", message)
        raise RuntimeError(message)

def replay():
    report("modules", *args.module)
    report("theorems", *args.theorems)
    for tool in ["leanexport", "lean4lean"]:
        report(tool, "sha256", sha(tools/tool))
    for name in args.module:
        path = build.joinpath(*name.split("."))
        for suffix in [".lean", ".olean"]:
            file = path.with_suffix(suffix)
            if suffix == ".olean" or file.exists():
                report(name+suffix, "sha256", sha(file))
    with tempfile.TemporaryDirectory(dir=out) as temp:
        nd = Path(temp) / "goals.ndjson"
        start = time.monotonic()
        with nd.open("wb") as f, (out/"export.stderr").open("wb") as err:
            result = subprocess.run([tools/"leanexport", *args.module, "--", *args.theorems],
                                    cwd=out, env=env, stdout=f, stderr=err)
        report("leanexport exit", result.returncode, "seconds", round(time.monotonic()-start, 1))
        require(result.returncode == 0, "export failed, see export.stderr")
        with nd.open("rb") as f:
            report("metadata", json.dumps(json.loads(f.readline())["meta"], sort_keys=True))
        report("export bytes", nd.stat().st_size, "sha256", sha(nd))
        start = time.monotonic()
        with log.open("wb") as f:
            result = subprocess.run([tools/"lean4lean", "--import", nd, "-v"],
                                    cwd=out, env=env, stdout=f, stderr=subprocess.STDOUT)
        report("lean4lean exit", result.returncode, "seconds", round(time.monotonic()-start, 1))
        require(result.returncode == 0, "checker failed, see lean4lean.log")

    report("lean4lean.log sha256", sha(log))
    lines = log.read_text(encoding="utf-8").splitlines()
    require(len(lines) > 1, "empty checker log")
    require(lines[-1] == f"checked {len(lines)-1} declarations", "wrong final declaration count")
    axioms, targets = [], []
    for i, line in enumerate(lines[:-1], 1):
        require(line.startswith("adding "), f"unexpected checker output at line {i}")
        if line.startswith("adding axiomDecl "):
            axioms.append(line[len("adding axiomDecl "):])
            report(i, line)
        if line.startswith("adding thmDecl ") and line[len("adding thmDecl "):] in args.theorems:
            targets.append(line[len("adding thmDecl "):])
            report(i, line)
    report(lines[-1])
    require(sorted(axioms) == sorted(["propext", "Classical.choice", "Quot.sound"]), "unexpected axiom list")
    require(sorted(targets) == sorted(args.theorems), "target missing or repeated")
    report("PASS", len(targets), "target theorem(s) checked with their dependencies")

if __name__ == "__main__":
    replay()
