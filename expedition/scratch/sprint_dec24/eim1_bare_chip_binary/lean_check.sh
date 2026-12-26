#!/usr/bin/env bash
# Elaborate and kernel-recheck Eim1BareChip.lean through the host guard. Waits for the shared Lean slot; never bypasses it.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
N=Eim1BareChip; mkdir -p /tmp/eim1_lean; cp "$N.lean" /tmp/eim1_lean/
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|bv_decide)\b' "$N.lean" | grep -v '^[0-9]*:#print axioms'; then echo 'forbidden token'; exit 1; fi
for _ in $(seq "${TRIES:-600}"); do
    rc=0
    out=$(python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 12 --timeout-seconds 180 -- bash -lc "cd /tmp/eim1_lean && lean -o $N.olean $N.lean && LEAN_PATH=. leanchecker --fresh $N </dev/null && lean --version" 2>&1) || rc=$?
    grep -qE 'POOL_FULL|HEAVY_LEAN_CONFLICT' <<<"$out" || break
    sleep 2
done
printf '%s\n' "$out" > lean_stdout.txt
[ "$rc" = 0 ] || { head -c 6000 lean_stdout.txt; echo "FAIL rc=$rc"; exit 1; }
if grep -nE 'warning|error|sorryAx' lean_stdout.txt; then echo 'FAIL warnings or sorry'; exit 1; fi
python3 -I -B - "$N.lean" lean_stdout.txt <<'P'
import re, sys
src, out = open(sys.argv[1]).read(), open(sys.argv[2]).read()
want = [n.rsplit('.', 1)[-1] for n in re.findall(r'^#print axioms (\S+)', src, re.M)]
thms = re.findall(r'^theorem (\S+)', src, re.M)
dep = {n.rsplit('.', 1)[-1]: a for n, a in re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", out)}
dep |= {n.rsplit('.', 1)[-1]: '' for n in re.findall(r"'(\S+)' does not depend on any axioms", out)}
ok = {'propext', 'Classical.choice', 'Quot.sound'}
bad = [n for n in thms if n not in dep or not set(re.findall(r'[\w.]+', dep[n])) <= ok]
if bad or sorted(want) != sorted(thms):
    sys.exit(f'FAIL axioms {bad} {len(want)} {len(thms)}')
print(f'LEAN PASS: {len(thms)}/{len(thms)} theorems, axioms within propext, Classical.choice, Quot.sound; 0 warnings, 0 sorry; leanchecker --fresh exit 0')
P
