#!/usr/bin/env bash
# Rebuild the standalone module, audit all theorem dependencies, and replay from scratch.
set -euo pipefail
cd -- "$(dirname -- "$0")"
module=SplitG2TorusShtukaTomography
oracle=verify_door14_split_g2_tomography.py
work=$(mktemp -d "$PWD/.door14.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

verify_lean() {
    local version="$1"
    local bin="$HOME/.elan/toolchains/leanprover--lean4---v$version/bin"
    local out="$work/$version"
    mkdir -p "$out"
    export PATH="$bin:$PATH" LEAN_PATH="$out" LEAN_NUM_THREADS=4
    "$bin/lean" --version > "$out/version" || return 1
    grep -Fq "version $version," "$out/version" || return 1
    "$bin/lean" -j 4 -DwarningAsError=true -o "$out/$module.olean" "$module.lean" >"$out/compile" 2>&1 ||
        { cat "$out/compile" >&2; return 1; }
    echo "Lean $version accepted the file" >&2
    "$bin/leanchecker" --fresh -v "$module" > "$out/replay" 2>&1 ||
        { cat "$out/replay" >&2; return 1; }
    echo "Lean $version fresh replay passed" >&2
}

verify_lean 4.33.1 &
first=$!
verify_lean 4.36.0 &
second=$!
failed=0
wait "$first" || failed=1
wait "$second" || failed=1
if (( failed )); then exit 1; fi

python3 -I -B "$oracle" > "$work/normal"
python3 -I -O -B "$oracle" > "$work/optimized"
python3 -I -B -W error "$oracle" > "$work/warnings"
cmp "$work/normal" "$work/optimized"
cmp "$work/normal" "$work/warnings"
python3 -I -B - "$work" "$module" "$oracle" <<'PY'
import ast
import collections
import hashlib
from pathlib import Path
import re
import sys

work, module, oracle = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
source = Path(module + '.lean')
def require(condition, text):
    if not condition:
        raise SystemExit(text)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def audit_source():
    text = source.read_text()
    require(re.findall(r'^import .*', text, re.M) == ['import Init'], 'unexpected imports')
    require('set_option autoImplicit false' in text, 'implicit variables')
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',
                          text), 'forbidden Lean token')
    names, namespaces = [], []
    for line in text.splitlines():
        if line.startswith('namespace '):
            namespaces.append(line.split()[1])
        if line.startswith('end '):
            require(namespaces.pop() == line.split()[1], 'namespace mismatch')
        if line.startswith('theorem '):
            names.append('.'.join(namespaces + [line.split()[1]]))
    printed = re.findall(r'^#print axioms (\S+)$', text, re.M)
    require(printed == names and len(names) == len(set(names)), 'incomplete theorem inventory')
    for node in ast.walk(ast.parse(oracle.read_text())):
        require(not isinstance(node, ast.Assert), 'bare Python assertion')
        if isinstance(node, ast.Constant):
            require(not isinstance(node.value, (float, complex)), 'nonexact literal')
        if isinstance(node, ast.Name):
            require(node.id not in ('float', 'complex'), 'floating conversion')
    return names

names = audit_source()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
report = ['Door 14 local verification', f'{digest(source)}  {source}', f'{digest(oracle)}  {oracle}',
          'import Init only. autoImplicit false. No proof holes or custom axioms.',
          'lean -j 4 -DwarningAsError=true -o <build>/'+module+'.olean '+source.name]
columns = []
for version in ('4.33.1', '4.36.0'):
    d = work / version
    audit = {}
    for line in (d / 'compile').read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(m, 'unrecognized output ' + line)
        name = m[1]
        deps = set(m[2].split(', ')) if m[2] else set()
        require(name not in audit and deps <= allowed, 'invalid audit ' + line)
        audit[name] = ', '.join(sorted(deps)) or 'none'
    require(set(audit) == set(names), 'missing theorem or unexpected dependency line')
    columns.append(audit)
    report.extend(['', (d / 'version').read_text().strip(), 'compile RC=0',
                   'leanchecker --fresh -v ' + module + ' RC=0', (d / 'replay').read_text().strip(),
                   f'{len(audit)} named theorems audited'])
    for deps, n in sorted(collections.Counter(audit.values()).items()):
        report.append(f'{n}  {deps}')
report.extend(['', 'R4 3/3. Python '+sys.version.split()[0]])
for key, flags in [('normal', '-I -B'), ('optimized', '-I -O -B'), ('warnings', '-I -B -W error')]:
    report.append(f'python3 {flags} {oracle} RC=0 stdout SHA256 {digest(work / key)}')
report.extend(['', (work / 'normal').read_text().strip(), '', 'Theorem\t4.33.1\t4.36.0'])
report.extend(f'{name}\t{columns[0][name]}\t{columns[1][name]}' for name in names)
(work / 'audit').write_text('\n'.join(report)+'\n')
PY
mv -- "$work/audit" VERIFICATION.txt
head -n 35 VERIFICATION.txt
