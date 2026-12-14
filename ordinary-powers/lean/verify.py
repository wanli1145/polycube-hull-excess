"""Build the ordinary powers proofs and check the printed axiom lists.

Run with Python 3.9+ and an existing Lake package cache:
  python3 ordinary-powers/lean/verify.py --packages "$PACKAGES" --bin "$LEAN_BIN" --out build-ordinary

The default build compiles all local dependencies from source. --prior-build
trusts the old compiled objects, after comparing every corresponding source.
Matching source files alone do not authenticate the supplied objects.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
TARGETS = {"FinitePowers": "Ordinary.ordinary_powers_explicit",
           "EqualityPower": "Ordinary.ordinary_powers_equality"}
MODULES = ("Ordinary Allocation Mass Balanced Coefficients Combine Hinges Symmetry "
           "FinitePowers Exchange PairBridge Decompose ExactCost EqualityPower").split()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources(old_dir, new_dir, roots):
    # The two source trees use flat module names and one import per line.
    old = {p.stem: p for p in old_dir.glob("*.lean")}
    new = {p.stem: p for p in new_dir.glob("*.lean")}
    require(not old.keys() & new.keys(), "Ambiguous local module names")
    files = {**old, **new}
    inputs, deps = {}, {}

    def visit(name):
        if name in inputs:
            return
        require(name in files, f"Missing local module {name}")
        data = files[name].read_bytes()
        text = data.decode("utf-8")
        bad = re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b", text)
        if bad:
            raise SystemExit(f"Unexpected token {bad.group()} in {name}.lean")
        inputs[name] = data
        deps[name] = set()
        for dep in re.findall(r"^[ \t]*import[ \t]+(\S+)", text, re.M):
            if dep.startswith("Mathlib."):
                continue
            require(name in new or dep in old, f"Invalid old dependency {name} -> {dep}")
            deps[name].add(dep)
            visit(dep)

    for root in roots:
        require(root in new, f"Missing new source {root}.lean")
        visit(root)
    return inputs, deps, old.keys() & inputs.keys()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--bin", type=Path, required=True, help="Lean 4.36.0 bin directory")
    parser.add_argument("--out", type=Path, required=True, help="empty or absent directory")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent single-threaded Lean invocations")
    parser.add_argument("--prior-build", type=Path, help="trusted old .lean and .olean pairs")
    parser.add_argument("--new-sources", type=Path, default=HERE)
    parser.add_argument("--old-sources", type=Path, default=HERE.parent.parent/"formal")
    parser.add_argument("--target", choices=TARGETS, help="only build this target and its imports")
    args = parser.parse_args()
    require(args.jobs > 0, "Expected a positive job count")
    packages, tools, out = (x.resolve() for x in (args.packages, args.bin, args.out))
    mathlib = packages / "mathlib"
    version = subprocess.check_output([tools/"lean", "--version"], text=True).strip()
    require("version 4.36.0," in version, f"Unexpected Lean version: {version}")
    rev = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    require(rev == MATHLIB, f"Expected mathlib {MATHLIB}, found {rev}")
    require((mathlib/".lake/build/lib/lean/Mathlib").is_dir(), "Missing mathlib cache")
    print(version, "\nmathlib", rev, flush=True)
    roots = [args.target] if args.target else MODULES
    inputs, deps, old = sources(args.old_sources, args.new_sources, roots)
    new = inputs.keys() - old
    prior = args.prior_build
    if prior:
        for name in sorted(old):
            src, obj = prior/(name+".lean"), prior/(name+".olean")
            require(src.is_file() and src.read_bytes() == inputs[name], f"Source mismatch: {name}")
            require(obj.is_file() and obj.stat().st_size, f"Missing object: {name}")
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), f"Output directory must be empty: {out}")
    paths = [out, *sorted(packages.glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
               PATH=str(tools)+os.pathsep+os.environ.get("PATH", ""), LEAN_NUM_THREADS="1")
    for name, data in sorted(inputs.items()):
        (out/(name+".lean")).write_bytes(data)
        print("source", name, hashlib.sha256(data).hexdigest())

    def build(name):
        if prior and name in old:
            shutil.copyfile(prior/(name+".olean"), out/(name+".olean"))
            return "cached", "", []
        command = [tools/"lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean"]
        proc = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        (out/(name+".log")).write_text(proc.stdout, encoding="utf-8")
        require(proc.returncode == 0, f"{name} failed\n{proc.stdout}")
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout)
        expected = re.findall(rb"^[ \t]*#print[ \t]+axioms[ \t]+", inputs[name], re.M)
        require(len(reports) == len(expected), f"Missing axiom report in {name}")
        for theorem, axioms in reports:
            require(set(axioms.split(", ")) <= ALLOWED, f"Unexpected axioms for {theorem}: {axioms}")
        names = [theorem for theorem, _ in reports]
        if name in TARGETS:
            require(TARGETS[name] in names, f"Missing audit for {TARGETS[name]}")
        return "built", proc.stdout, names

    done, audits = set(), []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for group in (old, new):
            while group - done:
                ready = sorted(name for name in group - done if deps[name] <= done)
                require(ready, f"Cyclic imports in {sorted(group - done)}")
                for name, (status, report, names) in zip(ready, pool.map(build, ready)):
                    print(status, name, flush=True)
                    print(report, end="", flush=True)
                    done.add(name)
                    audits.extend(names)
    print("PASS", len(old), "old modules", "reused" if prior else "compiled",
          len(new), "new modules compiled,", len(audits), "axiom checks,",
          len(set(audits)), "distinct declarations audited")


if __name__ == "__main__":
    run()
