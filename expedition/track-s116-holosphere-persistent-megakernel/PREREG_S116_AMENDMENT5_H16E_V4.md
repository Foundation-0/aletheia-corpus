# `PREREG-S116-AMENDMENT5` (`EXP-Q27a/b/c`): `H16e-v4` Ablation of `@orda-aska`'s Three `A5` Macro-Composition Upgrades

- **Document ID:** `PREREG-S116-AMENDMENT5-H16E-V4-V1`
- **Status:** **IMMUTABLE PRE-RUN LOCK** (written & SHA-256-logged in `verification/AUDIT_LOG.md` strictly BEFORE live RTX 3080 Zone-B GPU execution; all earlier `PREREG_S116*` locks remain 100% untouched).
- **Date (UTC):** `2026-11-26`
- **Owner:** `fractals-probe` (`Track S116` — `Moissanite-Labs/silikernels#2#issuecomment-7184268363`).
- **Pre-Run CPU Verification Anchors (`CUDA_VISIBLE_DEVICES=""`):**
  - `s116_h16e_v4_orda_macro2.py` `--budget-json` `CS-08 <= 0.5%` parity verified across all 4 tasks (`H16e_M_S3 = 0.1517%`, `H16e_M_A5 / H16e_M2_A5 / H16e_W_A5 = 0.1257%`), exact `0.0` post-Cayley `V_ring` & logit causality leak, `100.0%` (`29,760 / 29,760`) initial `||w|| < tan(pi/5) = 0.72654` under `sigma_max(W_cayley) == tan(pi/10) = 0.32492` (`err = 1.24e-7`), and finite 2-step CPU gradients.

---

## 1. Locked `3`-Arm `CS-08 <= 0.5%` Protocol

- **Seeds:** `[42, 137, 2026]` (identical batch streams across all 3 arms per seed).
- **Budget:** `2,000` steps per task (`bsz = 256`, `AdamW(lr=3e-3 -> 1e-4)`, `beta: 4.0 [first 25%] -> 16.0 [linear]`, `T_train = 32` [`40` for `H16e_M2_A5`], `T_eval ∈ {64, 128, 256}` `8×` OOD).
- **Arms (`d_model = 128, n_heads = 4`):**
  1. `A5_Baseline`: exact `A5_CellOp_Unified_A3plusA4` (pre-Cayley `V_ring`, convex gate `(1 - g_kv)*x + g_kv*W_mem(y_kv)`, standard init).
  2. `A5_Orda_NullAcute` (`EXP-Q27a + EXP-Q27b`): learned null key `k_0` (`v_0 = 0`, always unmasked) + additive null-slot gating `norm(x + g_kv * W_mem(y_kv))` + acute $\mathcal{C}_{10}^+$ singular-value init $\sigma_{\max}(W_{\mathrm{cayley}}) = \tan(\pi/10) = 0.32492$, bias norm $0.5 \tan(\pi/10)$.
  3. `A5_Orda_PostCayley` (`EXP-Q27a + EXP-Q27b + EXP-Q27c`): adds strictly causal post-Cayley `V_ring` write (`0.0` future leak) via learned carry gate `c_t = sigmoid(W_carry(x_t))` composing `q_post[t] = q_prev_gated[t] * dq_1[t]` and projecting per-spinor $\pm I$-invariant $SO(3)$ `R(q_post[t])` into feature-space `V_ring`.
- **Benchmarks (`mlos_zone_b_s116_h16e_v4.json` -> `s116_h16e_v4_gpu_results.json`):**
  1. `H16e_M_S3`: 1-step Scoped Macro Recall `L0..L7` in $S_3$.
  2. `H16e_M_A5`: 1-step Scoped Macro Recall `L0..L7` in non-solvable $A_5$.
  3. `H16e_M2_A5`: 2-step Composed Relational Macro Recall (`L_k = g_{k,1} g_{k,2}`) in $A_5$.
  4. `H16e_W_A5`: Pure $A_5$ word tracking (`T_eval ∈ {64, 128, 256}`, directly testing `EXP-Q27a`'s 256-step under-rotation fix).

---

## 2. Locked Falsifiable Pass / Kill Gates

### `H16e_v4-G1` (`EXP-Q27a/b`: Additive Null-Slot + Acute $\tan(\pi/10)$ Init)
- **`CONFIRMED`:** On `H16e_M_A5` (`T128`), `A5_Orda_NullAcute` achieves `3/3` seeds converging (`>= 20.0%` on every seed `[42, 137, 2026]`) AND strictly raises BOTH `T128` and `T256` mean accuracy over `A5_Baseline`, AND preserves `>= 90.0%` on `H16e_M_S3` (`T128`).
- **`PARTIAL`:** `A5_Orda_NullAcute` strictly raises `H16e_M_A5` (`T128` or `T256`) OR `H16e_W_A5` (`T256`) mean over `A5_Baseline` without clearing `3/3 >= 20.0%` and `M_S3 >= 90.0%` simultaneously.
- **`FALSIFIED`:** `A5_Orda_NullAcute` fails to beat `A5_Baseline` on `H16e_M_A5` (`T128` and `T256`) and on `H16e_W_A5` (`T256`).

### `H16e_v4-G2` (`EXP-Q27c`: Post-Cayley `V_ring` 2-Step Macro Composition)
- **`CONFIRMED`:** On `H16e_M2_A5`, `A5_Orda_PostCayley` achieves **`>= 50.0%`** mean accuracy at `T64` AND `T128` vs `A5_Baseline <= 5.0%` with paired two-sided Student-$t$ **`p_Holm < 0.05`**.
- **`PARTIAL`:** `A5_Orda_PostCayley` breaks chance cleanly (`>= 15.0%` at `T64` or `T128` vs `A5_Baseline <= 5.0%`) without clearing both `>= 50.0%` and `p_Holm < 0.05`.
- **`FALSIFIED`:** `A5_Orda_PostCayley` stays `< 15.0%` at both `T64` and `T128` on `H16e_M2_A5`.
