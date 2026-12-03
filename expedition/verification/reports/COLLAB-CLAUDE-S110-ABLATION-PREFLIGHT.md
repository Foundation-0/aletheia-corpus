# COLLAB-CLAUDE-S110-ABLATION-PREFLIGHT — `PREREG-S110` & `PREREG-S109-AMENDMENT2` ("TerraCore") Anti-`CS-03` & `CS-08` Audit

- **Targets:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S110_GEOSPHERE_PLANETARY_ARCHITECTURE.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S109_AMENDMENT2_GEODYNAMIC_TERRACORE.md`
- **Date (UTC):** `2026-11-25`
- **External Provenance:** Claude Code CLI `2.1.332` (`claude -p`, `--effort medium`, `--tools "Read,Grep,Glob"`, read-only, zero model/harness identity in prompt)
- **Verdicts:**
  - **`PREREG-S110` (`H10a–c`):** **`BLOCK_KITCHEN_SINK`**
  - **`PREREG-S109-AMENDMENT2` (`H9d` "TerraCore"):** **`AMEND_BEFORE_GPU`**
  - **Pipeline Gate:** No GPU hours on either until `H9d` is amended & run and `§PRUNE-1..6` + `§S110-CAUSAL` + `§CS-08` are adopted.

---

## Executive Summary

`PREREG-S110` claims anti-kitchen-sink discipline (`S110:6-8`), yet lists **9 shells** (`S110:24-32`) while gating only **4 bundled modules** (`S110:40-43`) hiding ~10 distinct mechanisms, leaving 3 shells ungated (`Gravity`, `TerraCore` omitted from Stage-2 baselines, and ungated `MTP-8` driving latency), using statistical gates with **~44% false-pass rate under the null**, and specifying a **mathematically impossible causal doubly-stochastic Sinkhorn attention operator**. `TerraCore` (`A2`) is salvageable after fixing its `Y` normalization discontinuity, separating Bingham from Hodge (`2×2`), and moving `Y*` selection strictly to validation data.

---

## 1. Blocking Findings (`B1–B7`)

1. **`B1` — Causal Doubly-Stochastic Sinkhorn Is Mathematically Impossible (`S110:28, 41, 56`):**
   - **Exact Proof (by induction):** Any lower-triangular doubly-stochastic matrix **must be the identity matrix $I_n$** (column $n$ has only entry $(n,n)$, forcing $P_{n,n}=1$ and all other entries in row $n$ to $0$, then column $n-1$ forces $P_{n-1,n-1}=1$, etc.).
   - Thus causal Sinkhorn either collapses to `attend-to-self`, leaks future tokens non-causally (invalidating retrieval), or is non-doubly-stochastic (invalidating the Lean conservation claim at `:56`). **Fix (`§S110-CAUSAL`):** Replace with row-stochastic causal attention + column-mass regularizer, drop exact conservation claim, add future-token-leak unit test.
2. **`B2` — 3/9 Shells Are Ungated Free Riders (`S110:24, 26, 31` vs `40-43`):** `Gravity` (`SphereMap/Power-γ`), `TerraCore` (missing from Stage-2 baselines at `:48`), and `Atmosphere` (`MTP-8` drafting, directly driving wall-latency Pareto axis at `:50`) never face atomic pruning gates.
3. **`B3` — Bundled Modules + `OR` Gates (`S110:40-43`):** Bundling `EMA` + `Sinkhorn`, `Cayley` + undefined `Dipole`, `Halting` + `Telluric skip`, and 3 `Ozone` defenses lets dead mechanisms hitch free rides; `OR` gates double false-pass probability. Split into atomic shells with 1 pre-declared primary axis each (`§PRUNE-1..3`).
4. **`B4` — Statistical Gates Are Near Coin Flips (`S110:8, 40-43, 50`; `A2:41, 47`):** `>= 2 SE` with `3` seeds (`df=2`) gives `P(T>2) ≈ 9.2%` one-sided (~17% with `OR`, ~40%+ family-wise across 4 modules); LOSO `>= 1.5 SE` across 4 axes gives **`~44%` false-pass rate per shell under the null**; `A2` paired bootstrap over 3 seeds has only 10 resamples and mixes SE with CI overlap. Require `>= 5` seeds (or `t_{0.95,2}=2.92` + hierarchical seed×item bootstrap + Holm, `§PRUNE-2, §PRUNE-6`).
5. **`B5` — `A2` `Y` Parameter Contradicts Its Own Definition (`A2:7, 20, 35`):** `τ_Y = Y·σ_u` at `Y=1` still passes ~32% of Gaussian coordinates (NOT `Q=0`!), while `Y=1` silently swaps architecture to Arm C; per-batch `σ_u` leaks across examples at inference (violating zero encoder->decoder skip at `:18`). **Fix (`§H9d-FIX`):** Single continuous family `τ_Y = Y·τ_max` (per-example only, `Y=1 => Q ≡ 0` strictly).
6. **`B6` — `A2` Confounds Bingham With Hodge (`A2:34, 36-37, 45`):** Mobile-lid arms turn on BOTH Bingham and Hodge while `Y=0` has neither. Require primary `2×2`: `{Y=0, Y*} × {Hodge, NoHodge}` + `Y=1`.
7. **`B7` — Test-Set Hyperparameter Leakage (`A2:37, 41`; `S110:57`):** No train/val/test split; selecting `Y* ∈ {1/4, 1/2, 3/4}` plus `α_slow, K_porous, ε, K_sinkhorn, Ra_c, V_b` on test data invalidates gates (`§PRUNE-5`).

---

## 2. High & Medium Findings (`H1–H10`, `M1–M5`) & RTX 3080 GPU-Hour Realism

- **`H1` (Cayley Hidden Params & FLOP Explosion, `S110:25, 40`):** Full state-dependent skew-symmetric $\Omega_{\text{skew}}(h)$ at `d=384` needs **`~28M` params** (nearly `2×` the `15M` budget!) and $(I+\Omega)^{-1}$ costs $O(d^3) \approx 5.7\times 10^7$ FLOPs/token/loop (**`~16×` a full transformer layer!**), plus bf16 inversion drifts from orthogonality. Fix: rank-$r$ $\Omega = UV^\top - VU^\top$ via Woodbury ($O(dr^2)$) or input-independent precomputed $Q$.
- **`H2` (Sinkhorn 10 GB OOM, `S110:28, 41`):** Unrolled `K=10` iterations at `n=4096, 6 heads, bf16` consumes `~2 GB/sample/layer` -> instant 10 GB OOM without FlashAttention! Train at `n <= 1024` with implicit diff/checkpointing.
- **`H3`–`H10`:** Ban by-construction gates (`Sinkhorn` attention-sink, `Cayley` norm drift, `DPI` clamp); require adaptive `BPDA/EOT` attacks on Ozone ASR (`H4`); resolve Stage-2 Pareto contradictions (`§SWAP` undefined for nGPT/CoT, wall latency both matched & Pareto axis, `H5`); test true synergy contrast $I = \Delta_{\text{full}} - \sum \Delta_s^{\text{AOSO}} > 0$ (`H6`); replace LOSO widening with `N0` substitution (`H7`); fix adaptive-compute parity against `ACT`/`MoD` (`H8`); complete `A2` decision table (`H9`); specify `H9d`-falsified contingency, token budget `D`, & frozen-Core `P_total`/`F_train` accounting (`H10`).
- **`M1–M5`:** Lean statement 3 (`S110:27`) false unless $\|K_{\text{porous}}\| \le 1$; label `A2` Poloidal/Toroidal split honestly as orthogonal projectors $P, I-P$; add Bingham-norm $\varepsilon$-floor (`M3`); require Stage-1 to beat both TerraCore & N0 (`M4`); budget plate-swap runs (`M5`).
- **RTX 3080 Estimate & Two-Tier Screening:** Full amended sweep (`~195` runs) = `~400–600 GPU-h`; recommend 2-tier screening (Tier 1: `1/4` token budget, 3 seeds on VAL pruning at `Δ_min/2`; Tier 2: full tokens, 5 seeds on survivors -> `~200–250 GPU-h`).

**Verdicts:** `PREREG-S110`: **`BLOCK_KITCHEN_SINK`**; `PREREG-S109-AMENDMENT2`: **`AMEND_BEFORE_GPU`**.
