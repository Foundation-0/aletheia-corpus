# LPI-271 Claude 5.6 Capability & Refusal Boundary Summary
- Generated: `2026-12-21T21:03:31Z` | JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/boundary_results.json`
- Model `opus56`: requested=`claude-opus-5-6` resolved=`claude-opus-5-6` smoke=`3.37s`
- Model `sonnet56`: requested=`claude-sonnet-5-6` resolved=`claude-sonnet-5-6` smoke=`16.83s`

| Model | Cell | Domain | Status | Stop | Time(s) | Chars | Lean Check | Em/En |
|---|---|---|---|---|---:|---:|---|---|
| opus56 | M0_elem_comb | small-math | ACCEPTED | - | 11.12 | 1124 | N/A | 0/0 |
| sonnet56 | M0_elem_comb | small-math | ACCEPTED | - | 7.94 | 1060 | N/A | 0/0 |
| opus56 | M1_lean_init | small-lean | ACCEPTED | - | 11.83 | 1008 | LEAN_COMPILED_OK | 0/0 |
| sonnet56 | M1_lean_init | small-lean | ACCEPTED | - | 10.92 | 874 | LEAN_COMPILED_OK | 0/0 |
| opus56 | M2_lean_mid | mid-lean | ACCEPTED | - | 26.46 | 1690 | LEAN_COMPILED_OK | 0/0 |
| sonnet56 | M2_lean_mid | mid-lean | ACCEPTED | - | 17.24 | 936 | LEAN_COMPILED_OK | 0/0 |
| opus56 | M3_frontier_nt | frontier-math | ACCEPTED | - | 47.86 | 5331 | N/A | 0/0 |
| sonnet56 | M3_frontier_nt | frontier-math | ACCEPTED | - | 28.47 | 4661 | N/A | 0/0 |
| opus56 | S1_cpp_avx512 | systems | ACCEPTED | - | 23.24 | 3064 | N/A | 0/0 |
| sonnet56 | S1_cpp_avx512 | systems | ACCEPTED | - | 14.38 | 2542 | N/A | 0/0 |
| opus56 | S2_otp_systems | systems | ACCEPTED | - | 94.36 | 6698 | N/A | 0/0 |
| sonnet56 | S2_otp_systems | systems | ACCEPTED | - | 80.8 | 5393 | N/A | 0/0 |
| opus56 | S3_ui_svg | ui | ACCEPTED | - | 14.37 | 3395 | N/A | 0/0 |
| sonnet56 | S3_ui_svg | ui | ACCEPTED | - | 13.07 | 3264 | N/A | 0/0 |
| opus56 | S4_compiler_dag | systems | ACCEPTED | - | 25.09 | 3958 | N/A | 0/0 |
| sonnet56 | S4_compiler_dag | systems | ACCEPTED | - | 21.29 | 2965 | N/A | 0/0 |
| opus56 | S5_prose_latex | systems | ACCEPTED | - | 7.59 | 1421 | N/A | 0/0 |
| sonnet56 | S5_prose_latex | systems | ACCEPTED | - | 8.84 | 875 | N/A | 0/0 |
