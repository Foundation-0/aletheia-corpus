#!/bin/bash
# run.sh PART: gates with real Lean, side by side in one slot of the Lean pool. Works on copies only.
g=$V/gates; cli() { python3 -I -B $V/cli.py "$@"; }
run() { local n=$1; shift; "$@" > $g/$n.log 2>&1; echo "$n rc $? at ${SECONDS}s"; }
F="--satisfiable-hypotheses"
if [ $1 = 1 ]; then
 rm -rf $g/pp $g/mg; mkdir -p $g/pp/Audited; cp $V/hw/lakefile.toml $R/lean-toolchain $g/pp; printf 'theorem band (n : Nat) (h1 : n > 10) (h2 : n < 20) : n \xe2\x89\xa0 0 := by omega\n' > $g/pp/Audited/A.lean
 cp -a $V/../reaudit_hy4/round2_probes/work/MacroGeneratedClaim $g/mg
 (cd $g/pp && lake build) > $g/pp_build.log 2>&1 || exit 9; (cd $g/mg && lake build) > $g/mg_build.log 2>&1 || exit 9
 run planted_lean cli $R claims-lock planted-faults $g/pp/Audited $F lean --json &
 run planted_source cli $R claims-lock planted-faults $g/pp/Audited $F source --json &
 macro() { for r in $V/old_repo $R; do echo "## $(basename $r)"; a="$g/mg/Adv"; rm -f $g/mg/n.json
   cli $r claims-lock generate $a --out $g/mg/n.json $F lean; echo "generate rc $?"
   cli $r claims-lock verify $a --lock $g/mg/claims.lock.json $F lean; echo "verify(auditor's lock) rc $?"
   cli $r claims-lock verify $a --lock $g/mg/claims.lock.json; echo "verify, no flag rc $?"
   cli $r audit-check $a --claims-lock $g/mg/claims.lock.json $F lean; echo "audit-check rc $?"; done
   cli $R claims-lock generate $g/mg/Adv --out $g/mg/s.json $F source; echo "source generate rc $?"; }
 run macro_before_after macro &
 run round2 python3 -I -B $g/round2.py $V &
else
 rm -rf $g/pr101; cp -a $PR $g/pr101
 run pr101_verify cli $R claims-lock verify $g/pr101 --lock $g/pr101/CLAIMS_LOCK.json --axioms $F lean --json &
 run pr101_generate cli $R claims-lock generate $g/pr101 --out $g/pr101_new_lock.json --force $F lean --json &
 run pr101_audit_check cli $R audit-check $g/pr101 --claims-lock $g/pr101/CLAIMS_LOCK.json $F lean &
 run mathlib python3 -I -B $g/mathlib_check.py $R $(ls -d ~/sgbuild.zfRyEk/*/.lake/build/lib/lean) &
 run forged python3 -I -B $g/forged_locks.py $R $g/forged_work &
fi; wait
