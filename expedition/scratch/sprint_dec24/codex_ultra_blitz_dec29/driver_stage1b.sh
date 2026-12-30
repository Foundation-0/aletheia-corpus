#!/bin/bash
# Stage 1b: remaining runs after the audit fix (verifier 3x R4 already done).
set -u
export CUDA_VISIBLE_DEVICES=""
D="$HOME/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold"
S="$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29"
STATUS="$S/driver1b_status.txt"
cd "$D" || { echo "no dir" > "$STATUS"; exit 1; }
: > "$STATUS"
log(){ echo "[$(date -u +%H:%M:%S)] $*" >> "$STATUS"; }
fail(){ log "FAIL: $*"; exit 1; }

log "audit start"
python3 -I -B -W error audit_kg3_mutations.py > "$S/a_base.out" 2> "$S/a_base.err"; rc=$?
log "audit rc=$rc errbytes=$(stat -c%s "$S/a_base.err")"
[ $rc -eq 0 ] || { tail -5 "$S/a_base.err" >> "$STATUS"; fail "audit rc=$rc"; }
[ -s "$S/a_base.err" ] && fail "audit stderr nonempty"
grep -q "survivors 0" "$S/a_base.out" || fail "audit survivors nonzero"
grep -q "ALL MUTANTS KILLED" "$S/a_base.out" || fail "audit not all killed"
cp "$S/a_base.out" audit_stdout.txt
log "audit OK; audit_stdout.txt sha=$(sha256sum audit_stdout.txt | cut -d' ' -f1)"

log "independent -I -B -W error all start"
python3 -I -B -W error independent_kg3_recheck.py all > "$S/i_werr.out" 2> "$S/i_werr.err"; rc=$?
log "independent werr rc=$rc errbytes=$(stat -c%s "$S/i_werr.err")"
[ $rc -eq 0 ] || { tail -5 "$S/i_werr.err" >> "$STATUS"; fail "independent werr rc=$rc"; }
[ -s "$S/i_werr.err" ] && fail "independent werr stderr nonempty"

log "independent -I -O -B all start"
python3 -I -O -B independent_kg3_recheck.py all > "$S/i_opt.out" 2> "$S/i_opt.err"; rc=$?
log "independent opt rc=$rc errbytes=$(stat -c%s "$S/i_opt.err")"
[ $rc -eq 0 ] || { tail -5 "$S/i_opt.err" >> "$STATUS"; fail "independent opt rc=$rc"; }
[ -s "$S/i_opt.err" ] && fail "independent opt stderr nonempty"

cmp -s "$S/i_werr.out" "$S/i_opt.out" || fail "independent stdout differs between flag modes"
cp "$S/i_werr.out" independent_stdout.txt
git status --porcelain > "$S/git_status_after_runs.txt"
log "independent byte-identical; independent_stdout.txt sha=$(sha256sum independent_stdout.txt | cut -d' ' -f1)"
log "ALL STAGE-1b RUNS COMPLETE"
