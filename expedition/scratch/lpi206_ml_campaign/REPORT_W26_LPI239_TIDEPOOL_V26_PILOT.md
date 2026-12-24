# Tidepool v2.6 pilot report

Verdict: FIX_HOTLOOP_V26B_FIRST. The throughput regression blocks promotion; its precise cause and speedup remain unmeasured.

Frozen SHA-256 before and after evaluation: `11f2da128132481d4f688598c7087f32e2d1baccd7ce8996013381727171ed75`. Existing self-test: 276/276. Evaluations used one sequential resource guard, seed 23901, four threads, identical manifest and held-out sites. All six evaluations report DIAGNOSTIC, not gate passes.

| Arm | G1 sites/s | G2 mixture BPB | G2 deterministic BPB | G3 distinct2 | G3 invalid sequences | G3 accuracy | G4 W4 BPB | G6 random MSE | G6 central MSE | R_ret |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| v2.6 | 3413.333267 | 3.9957480814161253 | 4.0024772827186297 | 0.9432291666666669 | 0 / 128 | 0.09033203125 | 3.9962010182644354 | 0.0089136462501926954 | 0.015975968360258039 | 0.3606254649074957 |
| No-OrthBypass | 3549.866600 | 4.0157749203431603 | 4.0191889554337461 | 0.94895833333333324 | 0 / 128 | 0.09619140625 | 4.0160463601596224 | 0.0089048069622181866 | 0.015974173049855284 | 0.24891092007447224 |
| AR | 13516.799818 | 2.7923697471840327 | not measured | 0.93593749999999953 | 6.000000 / 128 | 0.22265625 | 2.8251995828442329 | 0.026403618129856712 | 0.035052598428769295 | 0.50772288194017301 |

G4 held-out KL and full coverage parity are not measured by evaluate mode. The earlier self-test reports 16/16 parity, which is not held-out KL. G5 held-out certificate accuracy, ratio and flips were not measured: replay was omitted from the guarded command. AR has no deterministic prefix BPB metric in this evaluator. Generation invalid counts are invalid sequences among 128 samples, not invalid byte counts. G6 is FP32. R_ret uses 1024 held-out sites; maps differ as deployed. v2.5 checkpoint exists but was not evaluated for compatibility and no matched v2.5 claim is made.

Mixture BPB difference v2.6 minus No-OrthBypass = -0.0200268389270350. Deterministic prefix difference = -0.0167116727151164. These are single-seed, equal-wall-time ablation differences, not isolated causal estimates: updates and data streams differ (106 versus 110 updates). OBD pruned 0 parameters in both arms.

SOP-25: v2.5 to v2.6 reported rates are 25450 to 3413.333267 sites/s, AR 22337 to 13516.799818 sites/s. Comparability and the cause of the AR change are unproven. `src/v26_pilot.hpp:210` through 232 places checkpoint saving after the measured slice, excluding that save from its timer. `src/optimizer.hpp:75` runs OBD only each 256 updates; the two snapshots have 106 and 110 updates, so OBD did not run. `src/optimizer.hpp:58` through 73 performs the auxiliary parameter update and geometric clamp on the full region per step. `src/model.hpp:166` through 168 rebuilds B with 256*16*192 multiply-adds per update for full v2.6, but `src/model.hpp:150` through 152 skips that work for No-OrthBypass. This cannot alone explain the similar slowdown in both arms. Build flags in Makefile specify -O3, but binary provenance does not establish a profile. No measured attribution, exact speedup, or demonstrated minimal fix is available. Candidate v2.6b investigation: profile auxiliary optimizer and backward passes with matched workloads; optimize the measured dominant operation while preserving the geometric update and results. Test before predicting speedup.

WEIGHTS=0 for this evaluation run: evaluate reads checkpoints and writes receipts under the dataset output directory. Earlier logs record lock rejection, so zero historical rejections cannot be claimed.
