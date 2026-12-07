# Stage-1 Study Report: `EXP-ALETHEIA-NUMERIC-NEXUS`

- **Overall Status:** `PROMOTE_WITH_HONEST_H4_FALSIFICATIONS` (`overall_pass=True`)
- **Novelty Classification:** `N1` (Pure-`Init` Lean 4.36.0 universal `(p, q)` variational/Holder & all-order-$k$ Thue-Morse proofs + live 31B BBP emergence separation + Law-5 anti-numerology controls)
- **Execution Mode:** `CPU_ONLY_ZERO_GPU` (`0` GPU calls, `0` host paths, `0` bare asserts)
- **Verdict Payload SHA-256:** `2518b1316865ea3c318ed1ba274cce0e13ea28a417a6d7b05d4c95d093d655b7`
- **Exact-Q Oracle SHA-256:** `0da30c4bab2678c5a1e3f22fd3ff192e9145da5dcc5eed5d8598fb3fce48adda` (`float_literals=0`, `ast_div_ops=0`, `bare_asserts=0`)
- **Lean 4.36.0 Static Inventory:** `116` public theorems (`packages=0`, `banned_token_hits=0`, `NumericNexus.lean` sha256 `9783cd192e2f5c2e...`; live `lake build`/`leanchecker --fresh` verified via external CLI gate)

## 1. Kill-Gate Summary

| Gate | Result | Evidence |
|---|---|---|
| `KG-H1_variational_pq_minimax_and_live_r05` | `True` | `D^*` summary wins `27/27` (`-44.16%..-7.79%`); `S12` overshoot `189/189`; `INT4_g64` log-log slope `0.252068` (`r=0.731624`, perm `p=0.000999`) |
| `KG-H2_31b_bbp_emergence_vs_collapse` | `True` | `5/5` live `Gemma-4-31B` layers grow `lambda_max` step 80->119 (`val 5->10/30`), `overlap>=0.9996`, `k_sup` locked; `4/5` trigger signal-fraction paradox, `1/5` (`L45_down_proj`) condenses; `4/4` `transverse-interp` grokking separated |
| `KG-H3_thue_morse_order_k_exact_and_r05` | `True` | Exact all-$k$ cancellation (`k=1..6` x 3 offsets = `18/18`), sharp boundary `(-1)^k k! 2^(k(k-1)/2)` (`-1, +4, -48, +1536, -122880, +23592960`), live R05 `ABBABAAB` `linear_diff=0, quad_diff=0`, BF16 carry obstruction `256 != 258` |
| `KG-H4_anti_numerology_positive_and_negative_controls` | `True` | Positive exact operators promoted (`p_c=36/37`, Pell-Lucas `(0.5, 0.42857142857142855, 0.4166666666666667, 0.4146341463414634)`); `3/3` numerology controls explicitly marked `FALSIFIED_NUMEROLOGY` |
| `KG-HYGIENE_exact_q_ast_lean_static_r5` | `True` | Exact-Q AST clean (`0` float/`Div`/`assert`), `16/16` R5 negative controls killed |

## 2. Live Empirical Highlights

- **H1 Live `wc-opti` R05 (`189` cells = `63` real projections x `3` quantizers):** `D^*+U_64` beats `S14+U_64` on `167/189`, `Id` on `187/189`, and `S12+U_64` on `188/189`. Log-log slope of `log(Id / D^*+U_64)` vs `log(sigma_cv)` is **`0.252068`** on uniform linear `INT4_g64` (matching the exact `1/4 = 0.25` uniform $L_2$ law, `r=0.731624`, perm `p=0.000999`), compressing under logarithmic E2M1 exponents to `0.158485` (`NVFP4_g64`) and `0.148962` (`NVFP4_g16`). Exact asymmetric $(p, q)$ witness confirms `(1, 2)` (`alpha_Sigma=1/3`) and `(2, 1)` (`alpha_Sigma=1/6`) achieve `4913 < 5265` (`-6.69%`) over fixed `alpha=1/4`.
- **H2 Live `Gemma-4-31B` R05 (`L15..L55`, 9 checkpoints, `val 5->10/30`):** Between step 80 and 119, `5/5` probed layers strictly grew `lambda_max` (`+1.54%` to `+6.56%`; sign-symmetric null `p=0.03125`) with `overlap >= 0.9996`, locked `k_sup`, Riccati `rho_hat = 0.42174` (`47/66` contractive `< 0.618`), and CISPO min entropy `0.17625` (`0` Goodhart alarms). Terminal `mean_signal_fraction` turned positive (`+0.000217` from step 105 to 119), explaining why vanilla `-8%` relative drop false-stopped at step 80.
- **H3 Thue-Morse Order-$k$ Cancellation:** Live R05 `ABBABAAB` achieves exact `0` linear & quadratic drift moments with `3.1712x` FP32 / `1.3884x` BF16 combined structural+fusion geomean speedup; our Lean theorem proves degree `d < k` vanishes for ALL $k$ and degree `d = k` hits the sharp offset-invariant residual `(-1)^k k! 2^(k(k-1)/2)`.
- **H4 Anti-Numerology (`FALSIFIED_NUMEROLOGY`):** (1) `274,625 = 65^3` (`D64 L3` `(d+1)^3`) vs `W_max = 64/65` (`binary64` cliff): fails Stage-B shift (`d=32 -> 33^3`, while `binary64` stays `64/65`) -> `FALSIFIED_NUMEROLOGY`; (2) `rho_hat = 0.42174` vs `19/45` (`dist=217/450000`): exact-Q null hit rate `582/1000` (`291/500`) -> `FALSIFIED_NUMEROLOGY`; (3) `3.1712x` vs `pi`/`sqrt(10)`: breaks under BF16 (`1.3884x`) -> `FALSIFIED_NUMEROLOGY`. Positive exact operators `sinkhorn_pc_36_37` (`LLL=[-36, 37, 0]`) and `silver_pell_lucas` both pass with `0` residual.
