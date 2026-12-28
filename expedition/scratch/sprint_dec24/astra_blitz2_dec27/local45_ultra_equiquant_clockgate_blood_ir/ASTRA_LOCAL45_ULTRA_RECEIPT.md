# CPU verification receipt

ClockGate ran 15,840 sequences across ten seeds. The fixed attention loop used two tokens, three classes and a limit of 22 steps. Both implementations agreed on every exit and prediction. The times below sum the medians of three Python and seven C++ trials per seed and input family.

| Rule | Steps | Saved | Flips | Python ns | Speedup | C++ ns | Speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| Full depth | 348480 | 0% | 0 | 493051981 | 1× | 1978084 | 1× |
| L1 | 77018 | 77.898875% | 0 | 230447052 | 2.139546× | 1052960 | 1.878594× |
| Fisher | 75721 | 78.271063% | 0 | 294085809 | 1.676558× | 1922300 | 1.029019× |
| Entropy | 309324 | 11.236226% | 1280 | 738017134 | 0.668077× | 8925458 | 0.221623× |
| Logit change | 231992 | 33.427456% | 1897 | 465077384 | 1.060150× | 2533985 | 0.780622× |

At 5, 4, 3 and 2 bits both uniform controls scored 32, 0, 32 and 0 out of 32. Guarded EquiQuant scored 32 throughout. On a second trap the guard reused two bits at a three-bit budget, recovering 182 of 182 labels.

On 597 held-out digits, dense scored 535. EquiQuant scored 531, 534, 536 and 510 in descending width order. At two bits nearest rounding scored 488 and the spectral guard abstained 597 times. The separate region check certified 479 boxes across all six learned and projected variants.

TensorInterp-IR rejected 1,355 of 1,355 edits, including 237 weights, 12 gains, 60 table entries, 768 codes and 16 margin terms. All 5,920 sampled coordinate enclosures passed. One gain change produced a concrete class reversal.

All 34 unit tests and 156 quantisation comparisons passed. The C++17 build emitted zero warnings. The standalone replay matched the saved deterministic results.

Lean 4.37.1 built `DecisionBounds` with `lake build --wfail`. All 87 theorem declarations reported zero axioms. `leanchecker --fresh -v DecisionBounds` passed. The proofs cover the mathematical rules under their stated assumptions.

The strict apros gate with duplicate checks passed both package documents with 0 failures and 0 warnings. All 37 manifest entries verified.

`SHA256SUMS` digest `91c3bff9033825eb7d171ed3988413ba00a9300b12bda381f900c1467d191491`

The standalone archive contains the 37 listed files and their manifest. Its SHA-256 digest is `31025efe48647666373030e48581f191e0f672f446f6eb884cfb37b2dab7922f`.
