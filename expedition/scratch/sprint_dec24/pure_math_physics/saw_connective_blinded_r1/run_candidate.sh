#!/bin/bash
# 3x R4 parity + mutation suite on the read-only candidate
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1
cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/saw_connective_blinded_r1
i=0
for f in "-I -B" "-I -O -B" "-I -B -W error"; do i=$((i+1))
 /usr/bin/env python3 $f verify_saw_bounds.py > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/logs/cand_$i.out 2> [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/logs/cand_$i.err; echo "verify [$f] exit=$?" >> [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/logs/cand_status.txt
 python3 $f mutate_saw_bounds.py > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/logs/mut_$i.out 2> [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/logs/mut_$i.err; echo "mutate [$f] exit=$?" >> [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/logs/cand_status.txt
done
