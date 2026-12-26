#!/usr/bin/env bash
# Rebuild the local graph from source in a fresh directory on the pinned toolchain.
set -euo pipefail
cd "$(dirname -- "$0")"
exec python3 -I -B -u - <<'PY'
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

root = Path.cwd()
base = root.parents[1] / 'portal_lsernau_abc_lean/repo'
sysroot = Path.home() / '.elan/toolchains/leanprover--lean4---v4.36.0'
lean = sysroot / 'bin/lean'
checker = sysroot / 'bin/leanchecker'
daze = root.parents[1] / 'lpi163_daze_full_paper/DazeCounting.lean'
lanes = [
    'DazeCounting StarPick PickDet PickPhase StarInertia Fourteen PickInertiaWinding'.split(),
    'BookPath BookMetric BookSupport Book BookStar SignedBarrier'.split(),
    'FoldDefect Apex FoldStar StarBorder'.split(),
]
tail = ['BookMaster', 'BookMinimum', 'DuoSymbolMaster', 'TiltedSharp']
order = sum(lanes, []) + tail
sources = {f.stem: f for f in root.rglob('*.lean')}
if set(order) != set(sources) | {'DazeCounting'} or len(order) != len(list(root.rglob('*.lean'))) + 1:
    raise SystemExit(f'Unexpected module inventory. Check the build graph: {sorted(sources)}')
sources['DazeCounting'] = daze
version = subprocess.check_output([lean, '--version'], text=True).strip()
print(version)
if 'version 4.36.0,' not in version:
    raise SystemExit('Wrong toolchain')
forbidden = re.compile(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b', re.M)
names, counts, hashes = [], {}, {}
for mod in order:
    src = sources[mod].read_text()
    hashes[mod] = sha256(src.encode()).hexdigest()
    match = forbidden.search(src)
    if match:
        raise SystemExit(f'Forbidden token in {mod} at offset {match.start()}')
    # All named source theorems in this stack have one declaration header per line.
    scopes = []
    names_here = []
    for line in src.splitlines():
        line = line.strip()
        if line.startswith('namespace '):
            scopes.append(line.split()[1])
        elif re.fullmatch(r'(?:noncomputable )?section(?: \S+)?',line):
            scopes.append('')
        elif line == 'end' or line.startswith('end '):
            scopes.pop()
        elif m := re.match(r'(?:theorem|lemma)\s+(\S+)',line):
            names_here.append('.'.join(x for x in scopes+[m.group(1)] if x))
    if mod == 'DuoSymbolMaster':
        printed = set(re.findall(r'^#print axioms (\S+)',src,re.M))
        if printed != {n.split('.')[-1] for n in names_here}:
            raise SystemExit('Capstone axiom print list is incomplete')
    counts[mod] = len(names_here)
    names.extend(names_here)
    print(f'{mod:22s}  {counts[mod]:3} theorems  sha256 {hashes[mod]}')
print('Forbidden-token scan PASS')
if len(names) != len(set(names)):
    raise SystemExit('Duplicate audited name')
with TemporaryDirectory(dir='/tmp', prefix='lpi171_duo-symbol_all.') as tmp:
    out = Path(tmp)
    print('Build directory',out)
    paths = [out,base/'.lake/build/lib/lean',
             *sorted((base/'.lake/packages').glob('*/.lake/build/lib/lean')),sysroot/'lib/lean']
    env = dict(os.environ, LEAN_SYSROOT=str(sysroot), LEAN_PATH=os.pathsep.join(map(str,paths)))
    def call(args, stdin=None):
        p = subprocess.run(args, env=env, text=True, input=stdin,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout)
            raise SystemExit(f'{args} failed with status {p.returncode}')
        return p.stdout
    def build(group):
        for mod in group:
            file = sources[mod]
            result = call([lean,'-R',file.parent,'-o',out/(mod+'.olean'),file])
            result += call([checker,'-v',mod])
            print(result.rstrip() + f'\nPASS lean + leanchecker -v {mod}')
    with ThreadPoolExecutor(max_workers=len(lanes)) as pool:
        jobs = [pool.submit(build,group) for group in lanes]
        for job in jobs:
            job.result()
    build(tail)
    # Query the imported final environment, independently of the per-file print statements.
    audit = 'import TiltedSharp\nset_option pp.fullNames true\n'
    audit += ''.join(f'#print axioms {n}\n' for n in names)
    report = call([lean,'--stdin'],audit)
    seen, deps = set(), set()
    for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
        seen.add(n)
        deps.update(s.strip() for s in ax.split(',') if s.strip())
    seen.update(re.findall(r"'([^']+)' does not depend on any axioms",report))
    if seen != set(names) or not deps <= {'propext','Classical.choice','Quot.sound'}:
        print(report)
        raise SystemExit(f'Unexpected audit results: {seen ^ set(names)}, {deps}')
    for mod,file in sources.items():
        if sha256(file.read_bytes()).hexdigest() != hashes[mod]:
            raise SystemExit(f'Source changed while building {mod}')
    print(f'Axiom audit PASS for {len(seen)} named theorems. Union {sorted(deps)}')
print(f'PASS {len(order)-1} local modules, {len(names)-counts["DazeCounting"]} local theorems'
      f' plus DazeCounting ({counts["DazeCounting"]} theorems). Temporary build removed.')
PY
