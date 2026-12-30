#!/bin/bash
# Sequential verification driver for the kg3 Werner study staging.
# NEVER runs two multi-process verifiers simultaneously.
set -u
export CUDA_VISIBLE_DEVICES=""
D="$HOME/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold"
S="$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29"
STATUS="$S/driver_status.txt"
cd "$D" || { echo "no dir" > "$STATUS"; exit 1; }
: > "$STATUS"
log(){ echo "[$(date -u +%H:%M:%S)] $*" >> "$STATUS"; }

fail(){ log "FAIL: $*"; exit 1; }

# --- 1. verifier 3x R4 ---
log "verify -I -B start"
python3 -I -B verify_kg3_werner.py > "$S/v_base.out" 2> "$S/v_base.err"; rc=$?
log "verify -I -B rc=$rc errbytes=$(stat -c%s "$S/v_base.err")"
[ $rc -eq 0 ] || fail "verify base rc=$rc"
[ -s "$S/v_base.err" ] && fail "verify base stderr nonempty"

log "verify -I -O -B start"
python3 -I -O -B verify_kg3_werner.py > "$S/v_opt.out" 2> "$S/v_opt.err"; rc=$?
log "verify -I -O -B rc=$rc errbytes=$(stat -c%s "$S/v_opt.err")"
[ $rc -eq 0 ] || fail "verify opt rc=$rc"
[ -s "$S/v_opt.err" ] && fail "verify opt stderr nonempty"

log "verify -I -B -W error start"
python3 -I -B -W error verify_kg3_werner.py > "$S/v_werr.out" 2> "$S/v_werr.err"; rc=$?
log "verify -I -B -W error rc=$rc errbytes=$(stat -c%s "$S/v_werr.err")"
[ $rc -eq 0 ] || fail "verify werr rc=$rc"
[ -s "$S/v_werr.err" ] && fail "verify werr stderr nonempty"

cmp -s "$S/v_base.out" "$S/v_opt.out" || fail "base vs opt stdout differ"
cmp -s "$S/v_base.out" "$S/v_werr.out" || fail "base vs werr stdout differ"
cp "$S/v_base.out" verify_stdout.txt
log "verify 3x R4 byte-identical; verify_stdout.txt written sha=$(sha256sum verify_stdout.txt | cut -d' ' -f1)"

# --- 2. mutation audit ---
log "audit start"
python3 -I -B -W error audit_kg3_mutations.py > "$S/a_base.out" 2> "$S/a_base.err"; rc=$?
log "audit rc=$rc errbytes=$(stat -c%s "$S/a_base.err")"
[ $rc -eq 0 ] || fail "audit rc=$rc"
[ -s "$S/a_base.err" ] && fail "audit stderr nonempty"
grep -q "survivors 0" "$S/a_base.out" || fail "audit survivors nonzero"
grep -q "ALL MUTANTS KILLED" "$S/a_base.out" || fail "audit not all killed"
cp "$S/a_base.out" audit_stdout.txt
log "audit OK; audit_stdout.txt written sha=$(sha256sum audit_stdout.txt | cut -d' ' -f1)"

# --- 3. independent recheck, full all, two flag modes ---
log "independent -I -B -W error all start"
python3 -I -B -W error independent_kg3_recheck.py all > "$S/i_werr.out" 2> "$S/i_werr.err"; rc=$?
log "independent werr rc=$rc errbytes=$(stat -c%s "$S/i_werr.err")"
[ $rc -eq 0 ] || fail "independent werr rc=$rc"
[ -s "$S/i_werr.err" ] && fail "independent werr stderr nonempty"

log "independent -I -O -B all start"
python3 -I -O -B independent_kg3_recheck.py all > "$S/i_opt.out" 2> "$S/i_opt.err"; rc=$?
log "independent opt rc=$rc errbytes=$(stat -c%s "$S/i_opt.err")"
[ $rc -eq 0 ] || fail "independent opt rc=$rc"
[ -s "$S/i_opt.err" ] && fail "independent opt stderr nonempty"

cmp -s "$S/i_werr.out" "$S/i_opt.out" || fail "independent stdout differs between flag modes"
cp "$S/i_werr.out" independent_stdout.txt
git status --porcelain > "$S/git_status_after_runs.txt"
log "independent byte-identical; independent_stdout.txt written sha=$(sha256sum independent_stdout.txt | cut -d' ' -f1)"
log "ALL STAGE-1 RUNS COMPLETE"
