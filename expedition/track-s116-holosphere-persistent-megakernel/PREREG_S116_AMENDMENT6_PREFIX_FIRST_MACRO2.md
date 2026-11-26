# Pre-Registration — Track S116 Amendment 6 (`H16e-v4b` / `S116-OBS-06`): Associative Prefix-First Post-Cayley `V_ring` Macro Composition

- **Date / Status:** `2026-11-26` | **PRE-RUN LOCKED** (strictly before any execution on preregistered seeds `[42, 137, 2026]`)
- **Supersedes / Extends:** `PREREG_S116_AMENDMENT5_H16E_V4.md` (`H16e-v4` Zone-B receipt `9098a10c93f0c99a665b6d27ec3425421f29be5c85d71d20921c39486c9ae1b2`)
- **Naming Convention:** Strictly neutral public identifiers (`0` collaborator handles in filenames, schemas, arm IDs, or observation IDs).
- **Script Under Test (Verified CPU-Only Before Lock):**
  - `track-s116-holosphere-persistent-megakernel/s116_h16e_v4_macro2.py`
  - `track-s116-holosphere-persistent-megakernel/test_s116_h16e_v4_macro2_r5.py`
  - Stock Python `-I` ×3 budget SHA-256: `b49ff98de2dcf9475034176b8f3a5a32df6b0c0f6ec7ee177f8e801272f0d73b` (`payload_sha256 = e9286229dbc6decfc82f5030cb7194c2fbdad8c0353ed9142bcc198f9c5b7515`)
  - PyTorch CPU smoke: `vring_causality_leak = 0.0`, `logit_causality_leak = 0.0`, `prefix_du2_so3_max_err = 8.3e-7 <= 1e-4`, `100.0%` acute init `< tan(pi/5)` (`max ||w|| = 0.267364`), `CS-08 <= 0.2876% <= 0.5%` across all 4 tasks.

## 1. Scientific Motivation (`S116-OBS-06`)

In `H16e-v4` (`mlos_zone_b_s116_h16e_v4.json`, `clean_hardware_run=true`), additive null-slot gating plus acute $\mathcal{C}_{10}^+$ singular-value initialization (`sigma_max == tan(pi/10)`) confirmed `H16e_v4-G1`, and feature-space post-Cayley `V_ring` reached `100.00% ± 0.00%` (`3/3` seeds) at `T = 128` / `99.74%` at `T = 256` on pure non-solvable $A_5$ words (`H16e_W_A5`), `98.70%` at `T = 128` on $S_3$ macros (`H16e_M_S3`), and `57.68%` at `T = 128` (`2.19×` baseline) on 1-step $A_5$ macros (`H16e_M_A5`). However, 2-step non-Abelian composite $A_5$ macros (`H16e_M2_A5`, `80` `BIND1/BIND2` tokens, `25` pairwise products $g_1 \cdot g_2 \in A_5$) only broke chance at `T = 64` (`5.66%` vs `1.76%` baseline, `H16e_v4-G2 = FALSIFIED`) due to (i) half-angle carry shrinkage (`carry_init = 0.5`) before the prefix composition, (ii) absence of a learned token-level step-nulling gate to suppress `BIND` prefix transitions in Stage 2, and (iii) cosine/$\beta$ convergence before `M2_A5` completed representation alignment at `2,000` steps.

`A5_PostCayley_PrefixFirst` cures both architectural obstructions while preserving `O(log T)` parallel scan depth (`0` sequential token loops, `0.0` causality leak, `CS-08 <= 0.5%`):
1. Runs the associative `O(log T)` `CayleySU2` prefix scan **FIRST** (`U_pre[t] = dq_0 * ... * dq_t`).
2. Extracts exact gauge-invariant multi-span post-Cayley $SO(3)$ holonomies (`Delta_U^(1)[t] = conj(U_pre[t-1]) * U_pre[t]` and `Delta_U^(2)[t] = conj(U_pre[t-2]) * U_pre[t] = dq[t-1] * dq[t]`), blended by a learned per-token span selector `c_span = sigmoid(W_span(x))`, and projected per-spinor (`[n_q, 9, 4]`) into feature-space `V_ring`.
3. Retrieves via `HardFMNMXAttentionSTE` with null key `k_0` (`v_0 = 0`) and additive residual `norm(x + g_kv * W_mem_out(y_mem))`.
4. Applies a learned per-token step-magnitude gate `g_step = sigmoid(W_step(x))` before the Stage-2 associative `CayleySU2` scan (`0` hardcoded positions).

## 2. Locked Experimental Protocol (RTX 3080 Zone-B)

- **Hardware & Provenance:** Live RTX 3080 Laptop GPU (8 GB) under `mlos gpu-lease --mode train` + `mlos stamp-run --profile <ml-os>/profiles/ux582hs-rtx3080-8gb.toml --zone B --require-gpu`.
- **Preregistered Seeds:** `[42, 137, 2026]` (strictly disjoint from engineering diagnostic `seed = 7`).
- **Matched Arms (`CS-08 <= 0.5%` non-embedding parameters):**
  1. `A5_Baseline`: pre-Cayley `V_ring`, convex gate `(1 - g_kv)*x + g_kv*W_mem(y_kv)`, standard init.
  2. `A5_NullAcute`: learned null key `k_0` (`v_0 = 0`) + additive null-slot gate + acute $\tan(\pi/10)$ init.
  3. `A5_PostCayley_PrefixFirst`: associative prefix-first multi-span post-Cayley `V_ring` + null-slot additive gate + acute $\tan(\pi/10)$ init + learned token step-nulling gate.
- **Tasks & Matched Step Budgets (identical step budget across all 3 arms within each task):**
  1. `H16e_M2_A5` (2-step non-Abelian $A_5$ composite macros, `vocab = 93`, `T_train = 40`, eval `T ∈ {64, 128, 256}`): **`4,500` steps** per arm × `3` seeds.
  2. `H16e_M_A5` (1-step $A_5$ macros, `vocab = 53`, `T_train = 32`, eval `T ∈ {64, 128, 256}`): **`2,000` steps** per arm × `3` seeds.
  3. `H16e_M_S3` (1-step $S_3$ macros, `vocab = 44`, `T_train = 32`, eval `T ∈ {64, 128, 256}`): **`2,000` steps** per arm × `3` seeds.
  4. `H16e_W_A5` (pure non-solvable $A_5$ words, `vocab = 5`, `T_train = 32`, eval `T ∈ {64, 128, 256}`): **`2,000` steps** per arm × `3` seeds.
- **Statistical Control:** Paired two-sided Student-$t$ test on `T = 128` across `[42, 137, 2026]` with Holm–Bonferroni correction across the 3 arm comparisons (`NullAcute_vs_Base`, `PrefixFirst_vs_Base`, `PrefixFirst_vs_NullAcute`).

## 3. Locked Pass / Fail Decision Gates (Zero Post-Hoc Edits)

- **Primary Gate `H16e_v4b-G1` (`H16e_M2_A5` 2-Step Non-Abelian Macro Composition):**
  - **`CONFIRMED`** iff `A5_PostCayley_PrefixFirst` mean `T64 >= 50.0%` **AND** mean `T128 >= 50.0%` **AND** `A5_Baseline` mean `T128 <= 5.0%` **AND** Holm-adjusted `p_Holm(PrefixFirst_vs_Base) < 0.05`.
  - **`PARTIAL`** iff (`A5_PostCayley_PrefixFirst` mean `T64 >= 15.0%` **OR** mean `T128 >= 15.0%`) **AND** `A5_Baseline` mean `T128 <= 5.0%` (and `CONFIRMED` criteria not all met).
  - **`FALSIFIED`** otherwise.
- **Secondary Preservation Gate `H16e_v4b-G2` (No Regression on 1-Step Macros & Pure $A_5$ Words):**
  - `A5_PostCayley_PrefixFirst` achieves mean `T128 >= 95.0%` on `H16e_M_S3`, mean `T128 >= 90.0%` on `H16e_W_A5`, and beats `A5_Baseline` mean `T128` on `H16e_M_A5`.
- **Hardware & Hygiene Gate:**
  - `mlos_zone_b_s116_h16e_v4_macro2.json` must report `clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`, `gpu-lease held: false` afterward, and dual external `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded PASS`.
