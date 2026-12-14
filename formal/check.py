"""Rebuild the local proofs from source and check every displayed axiom list.

Run with an existing Lake project containing the pinned mathlib checkout:
    python3 check.py --packages /path/to/project/.lake/packages
With no argument, the project's own .lake/packages directory is used.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REVISION = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
VERSION = '4.36.0'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, default=ROOT/'.lake'/'packages')
    parser.add_argument('--lean', default='lean')
    args = parser.parse_args()
    packages = args.packages.resolve()
    mathlib = packages / 'mathlib'
    rev = subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip()
    if rev != REVISION:
        raise SystemExit(f'Expected mathlib {REVISION}, found {rev}')
    version = subprocess.check_output([args.lean, '--version'], cwd=ROOT, text=True).strip()
    if not re.search(r'\bversion ' + re.escape(VERSION) + r'\b', version):
        raise SystemExit(f'Unexpected Lean version {version}')
    print(version, '\nmathlib', rev, flush=True)
    paths = sorted(path for path in packages.glob('*/.lake/build/lib/lean') if path.is_dir())
    if not (mathlib / '.lake/build/lib/lean/Mathlib').is_dir():
        raise SystemExit('First fetch the mathlib cache using lake exe cache get.')
    sources = {p.stem: p for p in sorted(ROOT.glob('*.lean'))}
    inputs = {name: p.read_text(encoding='utf-8') for name, p in sources.items()}
    required = {'Main', 'Sharp', 'OrthantRule', 'Monomial', 'Poly'}
    if not required.issubset(sources):
        raise SystemExit('Some entry points are missing.')
    deps = {}
    for name, source in inputs.items():
        if re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b', source):
            raise SystemExit('Unexpected term in ' + name)
        deps[name] = {dep for dep in re.findall(r'^import (\S+)', source, re.M)
                      if not dep.startswith('Mathlib.')}
    checked = set()
    proved = []
    with tempfile.TemporaryDirectory(prefix='orthant-lean-') as tmp:
        for path in sources.values():
            shutil.copyfile(path, Path(tmp)/path.name)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *map(str, paths)]))
        while len(checked) < len(sources):
            ready = [name for name in sources if name not in checked and deps[name] <= checked]
            if not ready:
                raise SystemExit('Missing dependency or cyclic imports')
            for name in ready:
                print('Checking', name, flush=True)
                cmd = [args.lean, '-j1', '-DwarningAsError=true', '-o', name+'.olean', name+'.lean']
                proc = subprocess.run(cmd, cwd=tmp, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                print(proc.stdout, end='', flush=True)
                proc.check_returncode()
                audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout)
                if len(audits) != len(re.findall(r'^#print axioms ', inputs[name], re.M)):
                    raise SystemExit('Missing audit output for ' + name)
                for theorem, ax in audits:
                    if not set(ax.split(', ')) <= STANDARD:
                        raise SystemExit('Unexpected axiom in ' + theorem)
                    proved.append(theorem)
                checked.add(name)
    print('PASS', len(checked), 'files,', len(proved), 'axiom checks,',
          len(set(proved)), 'distinct declarations audited')


if __name__ == '__main__':
    run()
