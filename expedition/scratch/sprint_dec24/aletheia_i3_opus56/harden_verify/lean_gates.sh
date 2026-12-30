#!/bin/bash
# lean_gates.sh REPO: the auditor's two probes (unchanged copies) and planted-faults in both modes, side by side in one Lean slot.
repo=$1; here=$(cd "$(dirname "$0")" && pwd); export PYTHONDONTWRITEBYTECODE=1; proj=$here/planted_project; rm -rf "$proj"; mkdir -p "$proj/Audited"
printf 'name = "P"\ndefaultTargets = ["Audited"]\n\n[[lean_lib]]\nname = "Audited"\nglobs = ["Audited.+"]\n' > "$proj/lakefile.toml"; cp "$repo/lean-toolchain" "$proj/"
printf 'theorem band (n : Nat) (h1 : n > 10) (h2 : n < 20) : n \xe2\x89\xa0 0 := by omega\n' > "$proj/Audited/A.lean"; (cd "$proj" && lake build > /dev/null 2>&1) || exit 9
run() { local n=$1 c=$2; shift 2; taskset -c $c "$@" > "$here/$n.log" 2>&1; echo "$n rc $? at ${SECONDS}s"; }
run auditor_probe_i3 0-2 python3 -I -B "$here/auditor_rerun/probe_i3.py" &
run auditor_probe_lock 3-5 python3 -I -B "$here/auditor_rerun/probe_lock_and_source.py" &
run planted_lean 6-8 python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv.pop(1)); from aletheia.cli import main; sys.exit(main(sys.argv[1:]))' "$repo" claims-lock planted-faults "$proj/Audited" --satisfiable-hypotheses lean --json &
run planted_source 9 python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv.pop(1)); from aletheia.cli import main; sys.exit(main(sys.argv[1:]))' "$repo" claims-lock planted-faults "$proj/Audited" --satisfiable-hypotheses source --json &
wait
