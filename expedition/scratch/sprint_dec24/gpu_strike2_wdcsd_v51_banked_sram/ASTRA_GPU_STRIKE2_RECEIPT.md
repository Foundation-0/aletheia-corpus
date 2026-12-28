# GPU Strike 2 receipt, 27 December 2026

The sealed study is in [deliverable](deliverable/README.md). Adaptive Bronze Dial won 105 of 336 comparisons with plain staging. It recorded no win over padding or XOR. The results cover a standalone gather and attention kernel on one RTX 3080 Laptop GPU, sm_86, 8 GiB, 48 multiprocessors. Nothing was pushed and no pull request was opened.

## Proof and execution order

Lean 4.37.1 with Init only completed first with device visibility disabled. The idle check passed before and after. The disposable build was removed before guarded compilation. The build with warnings treated as errors and the fresh kernel replay both exited successfully.

The [transcript](deliverable/results/lean.txt) records all 27 theorems. Five are free of axioms. The remaining 22 use only propext, Classical.choice and Quot.sound. The source contains no admitted proofs or added axioms. The proofs cover integer addresses and capacity, with no claim about compiled code or numerical rounding.

All GPU compilation and runs used the host guard, a 12 GiB memory floor, idle admission and a 900 second limit. The compiler was version 13.4.92 with optimisation level 3 and target sm_86. All 24 entries were free of reported spills. The disassembly contained 296 scalar shared loads and 48 scalar shared stores across those entries.

## Scope and measurements

The study combines the v5 union mask with the v5.1 per head selection semantics and scalar attention. It uses synthetic postselection lists, including 32 row clusters with head imbalance. The source records had aggregate pruning counts only. This is a controlled staging experiment, with no measured speedup claim over the upstream decoder.

Paper 7 gives the adaptive selection argument. Its companion analysis supplies the bank field width. The 64 KiB budget per block is an experimental choice. At dimensions 64 and 128 the aligned widths are two and four fields respectively. The policy holds up to 128 and 64 rows. At these dimensions it reduces to ordinary page capacity.

The 168 input cases crossed two access schedules, with 20 paired trials per regime and five treatments. Each of 33,600 event batches contained 12 timed launches following three warmups. The 2,352 contrasts used exact two sided sign and signed rank tests. Holm correction covered all 4,704 tests together. Ties denote unresolved differences.

| Target | Baseline | Wins | Ties | Losses |
|---|---|---|---|---|
| Adaptive | Plain | 105 | 0 | 231 |
| Adaptive | Padding | 0 | 1 | 335 |
| Adaptive | XOR | 0 | 2 | 334 |
| Adaptive | Fixed Bronze Dial | 22 | 62 | 252 |
| Fixed Bronze Dial | Plain | 168 | 0 | 168 |
| Fixed Bronze Dial | Padding | 0 | 1 | 335 |
| Fixed Bronze Dial | XOR | 0 | 2 | 334 |

For two heads, adaptive column reads beat plain through 64 survivors at dimension 64 and lost starting at 128. At dimension 128 they won at 32 and lost starting at 64. Four heads won across all tested budgets on columns. Plain won every row scan. The [crossover table](deliverable/results/crossover.csv) includes all shapes.

For two heads of dimension 64 at length 131,072, strided column reads saved a paired median 7.678667 µs at 64 survivors and cost 17.866669 µs at 128. The respective interquartile ranges were 0.094667 and 0.168667 µs. Both tests in both cases gave 1/524288 before correction and 147/16384 after correction.

The adaptive tile tied the identical 32 row call in 56 cases. At dimension 64 and 64 survivors it beat fixed Bronze Dial 22 times and tied six times. At 64 KiB it lost all 252 comparisons against fixed Bronze Dial. The resident block limit fell from five at 16 KiB or three at 32 KiB to one at 64 KiB.

The bank oracle gives 8, 16 and 32 passes for plain aligned strides 8, 16 and 32 and one for the digit map. With 1,024 survivors, dimension 128 and four heads, plain column reads incurred 126,976 extra passes per warp or 48,758,784 per launch. The other layouts incurred zero. These are software counts. All row scans had zero extra passes.

## Accuracy

Across 16,800 gather checks there were zero mismatches in 8,670,412,800 integer words and zero in the same number of floating point words. Both gather errors were zero. Attention outputs were bit identical between treatments within each scan.

Against CPU FP64 the largest absolute error was 2.097492073582785e-6. The largest relative error was 15.52555934559582, at a reference of -2.5469618282422087e-9 with absolute difference 3.954300701534164e-8. The [repeated observations](deliverable/results/error_witnesses.json) matched in all three interpreter modes.

## NVML windows

Each window follows 1.2 seconds of sustained warmup and spans at least two seconds. The ten windows contain 2,051 readings with only five or six distinct power levels per window. Whole board readings include idle, video memory and display overhead on this laptop. One token is one query across eight groups, with 12 queries per launch.

The cluster case used length 131,072, dimension 128 and column reads. The prefix case used length 1,024, dimension 64 and row reads. Both had four heads and 1,024 survivors. The [energy table](deliverable/results/energy.csv) also retains exact integrated joules as fractions.

| pattern | arm | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---|---|---|---|---|
| cluster | bronze_dial_only | 78.9290047028991 | 0.00389530867481234 | 256.719064773006 | 0.0440429567498782 |
| cluster | bronze_dial_plus_paper7 | 63.1325127922947 | 0.00580899366732312 | 172.146856627719 | 0.0359383074885057 |
| cluster | naive | 55.6485140889075 | 0.00516739031724656 | 193.521282234559 | 0.0319689214293654 |
| cluster | pad1 | 69.5055266700435 | 0.00318051222915874 | 314.414763393161 | 0.0386750287065702 |
| cluster | xor_swizzle | 72.1740281075919 | 0.0033773097243088 | 296.093660821901 | 0.0403475935064092 |
| prefix | bronze_dial_only | 73.717960544543 | 0.00254470800037373 | 392.972395989298 | 0.0412581990460594 |
| prefix | bronze_dial_plus_paper7 | 59.7257186864296 | 0.00333440939265241 | 299.903185914592 | 0.0334330115103282 |
| prefix | naive | 65.6256233022607 | 0.00209524220730392 | 477.271790590151 | 0.0366527703464365 |
| prefix | pad1 | 65.8260279022985 | 0.00208608483816118 | 479.366889450897 | 0.0369376088677072 |
| prefix | xor_swizzle | 68.4800095901944 | 0.00221018641571611 | 452.450523127477 | 0.0381920212635744 |

## Final checks

The exact oracle and statistical replay agreed under `-I -B`, `-I -O -B` and `-I -B -W error`. The byte identical mode_checks.json digest is `8b73a9449328dfe4808c7e2595b14026954389caeeddb4ee81997bd58c50149a`. No Python file contains a bare assert. Ten changes to nine test copies were rejected in each mode.

The strict apros gate with duplicate checks returned zero failures and zero warnings for README.md, FINDINGS.md and REPORT.md individually. All 29 entries in SHA256SUMS passed. Its own digest is `9f3dc5b330cf7317f479f5f2d9a9cfef1e4a672dd4220cf81f9fe0b9a100e76a`.

The SSD build directory was removed after checking the raw files against the sealed copies. No build directories, bytecode, binaries, weights or HTML remain in the study. The final device check reported 2 MiB used and 0% utilisation.
