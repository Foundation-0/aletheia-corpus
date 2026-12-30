#!/bin/bash
# Replay candidate programs under three interpreter flag sets; record stdout hashes and stderr sizes.
S=$HOME/.cache/aletheia-snaps/magnets_3d_blinded_r1
A=$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd "$S"
for prog in verify_3d_magnets.py mutate_3d_magnets.py; do
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    tag=$(echo "$prog $flags" | tr ' ' '_')
    python3 $flags $prog > "$A/logs/$tag.out" 2> "$A/logs/$tag.err"; rc=$?
    echo "$prog [$flags] rc=$rc stdout_sha256=$(sha256sum < "$A/logs/$tag.out" | cut -c1-64) stdout_bytes=$(wc -c < "$A/logs/$tag.out") stderr_bytes=$(wc -c < "$A/logs/$tag.err")"
  done
done
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  tag=$(echo "replay $flags" | tr ' ' '_')
  python3 $flags replay_3d_magnets.py > "$A/logs/$tag.out" 2> "$A/logs/$tag.err"; rc=$?
  echo "replay_3d_magnets.py [$flags] rc=$rc stdout=$(cat "$A/logs/$tag.out") stderr_bytes=$(wc -c < "$A/logs/$tag.err")"
done
