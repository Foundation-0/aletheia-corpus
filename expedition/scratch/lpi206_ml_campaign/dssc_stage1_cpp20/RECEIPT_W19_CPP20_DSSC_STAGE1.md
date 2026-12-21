# W19 CPP20 DSSC Stage-1 | LPI-230..235
Verdict: PASS, 100/100 gate checks, 33/33 distinct mutants detected in both engines (66/66 engine checks).
GCC 16.2.1: -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror, exit 0, zero diagnostics.
A PASS: 96/96 Full valid tick 8, V=0 vs naive N/2; 3 max flips/site, zero tail flips, 89.583333333333% proposal skip.
B1 PASS: peak=1 vs 2.0023640762723649; final E=0.061520232156013259, zero increases.
B2 PASS: 64/64, worst err=0.0027686762959255253, keep=0.94031221303948587, worst high/lap=9.4523381966415667e-05, DC=0.
Parity: 0 discrete mismatches, B1/B2 max absolute diff 0, all three trace sidecars byte-identical; three repeats per engine.
Median speedup A=676.12355221725386x, B1=757.30714603900162x, B2=447.45133104801204x (all >=20x).
One-thread speedup A=180.76772828590376x, B1=118.64003586700689x, B2=94.221235277088041x.
LPI-235 persistent hot bytes A=13960, B1=32, B2=22104; inclusive 269320/952/725848 B; 64 B lines, hot fits 49152 B L1, inclusive fits 1310720 B L2.
Active proposal counts 35840/344064; compute-skip ratio 0.89583333333333337. Cache residency is a capacity estimate.
R4 3x exit 0 SHA-256 3892a9ec160fd2b670e0f452bd8965393677b3aadf310eaa6f8790d71ae6a81f.
Host timing used eight physical cores and alternating paired samples; shared-host background activity was visible.
Engine directory: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/ (dssc_stage1.cpp, dssc_stage1, dssc_stage1_pyref.py, verify_dssc_stage1.py, cpp20_results.json, pyref_results.json, audit_results.json, benchmark.json, r4_out_A.txt, r4_out_B.txt, r4_out_C.txt).
Full report: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE1.md
Receipt: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_CPP20_DSSC_STAGE1.md
