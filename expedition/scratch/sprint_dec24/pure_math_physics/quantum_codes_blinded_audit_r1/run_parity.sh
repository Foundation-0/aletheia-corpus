#!/bin/bash
# 3x R4 parity on candidate scripts (run from snapshot dir, read-only).
SNAP=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quantum_codes_blinded_r1
OUT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_codes_blinded_audit_r1/logs
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd "$SNAP"
python3 --version
for s in verify_quantum_codes.py mutate_quantum_codes.py audit_comparisons.py crosscheck_balance.py; do
  for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
    tag=$(echo "$s $mode" | tr ' ' '_')
    python3 $mode "$s" >"$OUT/cand_$tag.out" 2>"$OUT/cand_$tag.err"; ec=$?
    echo "python3 $mode $s exit=$ec stderr=$(stat -c %s "$OUT/cand_$tag.err") stdout_sha256=$(sha256sum < "$OUT/cand_$tag.out" | cut -d' ' -f1)"
  done
done
