#!/bin/bash
# Stage 2: fresh-clone verification of the pushed branch. Run AFTER the PR exists.
set -u
export CUDA_VISIBLE_DEVICES=""
S="$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29"
F="$HOME/.cache/pr_stage/math0_kg3_werner_fresh_verify"
STATUS="$S/driver2_status.txt"
: > "$STATUS"
log(){ echo "[$(date -u +%H:%M:%S)] $*" >> "$STATUS"; }
fail(){ log "FAIL: $*"; exit 1; }

rm -rf "$F"
log "fresh clone start"
git clone --quiet --branch feat/grothendieck-kg3-werner-threshold --single-branch https://github.com/Foundation-0/math0.git "$F" || fail "clone"
cd "$F/studies/grothendieck-kg3-werner-threshold" || fail "no study dir"
log "clone done, commit $(git -C "$F" rev-parse HEAD)"

log "sha256sum -c start"
sha256sum -c SHA256SUMS > "$S/fresh_sha.out" 2>&1; rc=$?
log "sha256sum rc=$rc"
[ $rc -eq 0 ] || { cat "$S/fresh_sha.out" >> "$STATUS"; fail "sha256sum"; }
grep -c ": OK" "$S/fresh_sha.out" >> "$STATUS"

log "git grep /home/ start"
git -C "$F" grep -n '/home/' -- studies/grothendieck-kg3-werner-threshold/ > "$S/fresh_grep.out" 2>&1; rc=$?
log "git grep rc=$rc (1 means 0 hits)"
[ $rc -eq 1 ] || { cat "$S/fresh_grep.out" >> "$STATUS"; fail "home path leak"; }

log "fresh verify run start"
python3 -I -B -W error verify_kg3_werner.py > "$S/f_v.out" 2> "$S/f_v.err"; rc=$?
log "fresh verify rc=$rc errbytes=$(stat -c%s "$S/f_v.err")"
[ $rc -eq 0 ] || fail "fresh verify rc=$rc"
[ -s "$S/f_v.err" ] && fail "fresh verify stderr"
cmp -s "$S/f_v.out" verify_stdout.txt || fail "fresh verify stdout differs from verify_stdout.txt"
log "fresh verify stdout byte-identical to verify_stdout.txt"

log "fresh independent run start"
python3 -I -B -W error independent_kg3_recheck.py > "$S/f_i.out" 2> "$S/f_i.err"; rc=$?
log "fresh independent rc=$rc errbytes=$(stat -c%s "$S/f_i.err")"
[ $rc -eq 0 ] || fail "fresh independent rc=$rc"
[ -s "$S/f_i.err" ] && fail "fresh independent stderr"
cmp -s "$S/f_i.out" independent_stdout.txt || fail "fresh independent stdout differs"
log "fresh independent stdout byte-identical to independent_stdout.txt"

git -C "$F" status --porcelain > "$S/fresh_gitstatus.out"
[ -s "$S/fresh_gitstatus.out" ] && { cat "$S/fresh_gitstatus.out" >> "$STATUS"; fail "working tree not clean"; }
log "working tree clean after independent run"
log "ALL STAGE-2 CHECKS COMPLETE"
