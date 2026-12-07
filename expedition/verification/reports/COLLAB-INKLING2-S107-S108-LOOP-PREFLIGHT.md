# COLLAB-INKLING2-S107-S108-LOOP-PREFLIGHT — Adversarial Architectural Red-Team (`H7c` & `H8c`)

- **Targets:** `notes/sphere_pi_forces_2026_11_25/PREREG_S107_NATIVE_HYPERSPHERE_TRANSFORMER.md`, `PREREG_S108_TOKENIZER_CROSS_POLLINATION_INKLING_LOOP.md`, `track-s96-beyond-lora-and-inkling2-loop/REPORT.md`, `track-s104-kronecker-factored-embeddings-and-triple-gate/REPORT.md`
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `thinkingmachines/inkling-2-mini` via CommandCode CLI `1.93.3` (`--permission-mode plan`, read-only, zero model/harness identity in prompt)
- **Readiness Verdict:** **`REVISE_BEFORE_GPU`** *(16 concrete `BLOCKING` items `B1–B16`, all closable on CPU via prereg amendment + 9 `<5 min` pre-flight smoke gates before authorizing GPU hours!)*

---

## Executive Summary

Both `H7c` (Clifford-Torus Hopf-phase looped core) and `H8c` (adaptive loop pacing + Markov-coupled `MTP-8` byte-patch head + `nullmodem` sphere cell bus) are promising but **not GPU-safe as preregistered**. Every blocking defect below is resolvable on CPU before launching any RTX 3080 training run.

---

## 1. `H7c` — Clifford-Torus Hopf-Phase Looped Core (`REVISE_BEFORE_GPU`)

### Blocking Findings
- **`B1` — Hopf clock law undefined for test-time extrapolation (`PREREG_S107:68, :79`):** Fixing $\phi_r = 2\pi r / R$ at $R=3$ causes exact aliasing at $R_{\text{test}} \in \{4,6,8\}$ ($\phi_3 = 2\pi \equiv 0$, replaying pass `r=0`), whereas rescaling to $2\pi r / R_{\text{test}}$ breaks train/test phase alignment. Must explicitly define the clock law and stop conflating clock aliasing with extrapolation stability.
- **`B2` — Singular SLERP update & missing norm floor (`PREREG_S107:67`):** `h^(r+1) = Norm(cos α_r h^(r) + sin α_r Norm(R_Hopf(φ_r) F(h^(r))))` hits `Norm(0) -> NaN` and a `1/||x||` gradient blowup when `F` is antipodal to `h` at $\alpha_r = \pi/4$. Missing $\varepsilon$-floor, missing $\alpha_r$ clamp, and missing declaration of fixed vs learnable $\alpha_r$.
- **`B3` — No contraction bound guaranteeing $G_3(\rho)$ (`PREREG_S107:57-82`, `S96:26, :85`):** Spherical contraction requires $\cos\alpha_r + \sin\alpha_r \cdot L < 1$, which is unconstrained in the prereg.
- **`B4` & `B5` — KV-cache geometry & inference FLOP semantics undefined:** Cross-pass KV caching is **mathematically wrong** because $h^{(r)}$ mutates every pass; per-pass KV recompute implies $O(R \cdot L_{\text{core}})$ per-token FLOPs at fixed $R=3$ (zero test-time FLOP win without adaptive halting).

### High / Medium Notes (`H1–H4`)
- **`H1`:** Unspecified BPTT policy (full-through vs truncated vs checkpointed at `R_test = 8` on 8–10 GiB VRAM).
- **`H2`:** Repeated geodesic `Norm` induces $(\cos\alpha_r)$-per-pass gradient contraction + `1/||x||` singularity.
- **`H3`:** `R_Hopf(φ_r)` rotates only output `F(h^(r))`, not state `h^(r)` (overstates "dual-clock state rotation").
- **`H4`:** `φ_r` is parameter-free while learnability of `α_r` is undeclared.

---

## 2. `H8c` — Adaptive Loop Pacing + Markov-Coupled `MTP-8` + `nullmodem` Bus (`REVISE_BEFORE_GPU`)

### Blocking Findings
- **`B6`–`B9` — Adaptive Loop Pacing (`PREREG_S108:75, :88`):**
  - `B6`: No router loss objective, differentiable estimator (Gumbel/ST/REINFORCE), or batch-vs-global mean spec -> classic ACT collapse to `k=1`.
  - `B7`: Stochastic patch mean $\bar{r}=2.0$ does **not** enforce per-batch `CS-08` exact FLOP equality with uniform `R=2`.
  - `B8`: Soft-router training vs argmax inference mismatch unaddressed.
  - `B9`: Variable per-patch depth causes ragged-tensor padding waste or poor GPU utilization.
- **`B10`–`B12` — Markov-Coupled `MTP-8` Byte-Patch Head (`PREREG_S108:75, :78-79, :89`, `S96:81`):**
  - `B10`: **Direct composition bug** — variable-length SpherePatch patches do not align with fixed `MTP-8 block_size=8` (no padding/masking/re-anchor rule).
  - `B11`: No auxiliary loss weight and no explicit declaration whether `BPB` is evaluated strictly from the primary next-byte head vs the MTP-8 head (rendering `>= 5% BPB` unmeasurable).
  - `B12`: Exposure bias (teacher-forcing vs unrolled Markov sampling) unspecified, contaminating the `Markov-coupled` vs `independent parallel` ablation.
- **`B13`–`B16` — `nullmodem` Sphere Cell Bus & $G_3(\rho)$ (`PREREG_S108:84, :90`, `S96:26, :85`):**
  - `B13`: `EQ(S^{d-1})` and `E_8` lattice projection onto arbitrary $S^{d-1}$ ($d \approx 48$ or $1024$) are undefined/type-incorrect without an explicit block-8 decomposition map.
  - `B14` & `B15`: Lean-proved $G_3(\rho)$ assumes exact arithmetic and frozen $\rho$; in BF16/FP16 with non-stationary training $\rho_t \to 1$, `1/||x||` noise amplification breaks the `<= 2` bound. Measurement protocol for $\rho_t$ (checkpoints vs convergence) is missing.
  - `B16`: "≥ 95% human-readable audit-decoder fidelity" (`PREREG_S108:90`) has no mathematical metric definition (exact byte match vs cosine vs KL).

---

## 3. Steelmanned Micro-Architecture Fixes & 9 `<5 Min` CPU Pre-Flight Kill Gates

- **`H7c` Fixes:** Parameterize $\hat{\alpha}_r = \text{sigmoid}(\tilde{\alpha}_r)\cdot \frac{\pi}{2}$ (clamped), apply safe floor `h^(r+1) = x / max(||x||, 1e-4)`, pin `R_clock = 3` cleanly (label $R_{\text{test}} > 3$ honestly as clock-aliased or define an explicit un-aliased phase step), mandate per-pass KV recompute + checkpointed full BPTT.
- **`H8c` Fixes:** Soft-Gumbel router with **per-batch exact top-k hard-budgeting** ($\sum k(p) = \lfloor \bar{r} \cdot n_{\text{patches}}\rfloor$ exact per batch!) + quality+budget hinge loss (`λ_budget >= λ_quality` early); resolve `MTP-8` via masked pad-to-8 or 8-byte boundary re-anchor with primary `BPB` measured strictly on the next-byte head; define explicit spherical-sector or 8D block-$E_8$ quantization + per-checkpoint empirical $\rho_t = \|h^{(r+1)}-h^{(r)}\|/\|h^{(r)}-h^{(r-1)}\|$ across BF16 vs FP32.
- **9 CPU Pre-Flight Smoke Gates (`< 5 min`, gate before `mlos gpu-lease`):** (1) SLERP antipodal `Norm(0)` zero-NaN; (2) explicit clock law at $R_{\text{test}}\in\{4,6,8\}$; (3) unit-norm drift `<= 1e-3`; (4) `R=3` vs `R=8` KV/FLOP profile; (5) 1,000-trial exact per-batch $\sum r(p) == \lfloor \bar{r} n\rfloor$; (6) router anti-collapse (`>= 2` distinct $r(p)$ >= 30%); (7) primary-only `BPB` & explicit $\lambda_{\text{MTP}}$; (8) variable patch lengths `3..12` vs `block_size=8` padding/splitting; (9) per-checkpoint $\rho_t$ + BF16/FP32 sweep protocol.

**Verdict: `REVISE_BEFORE_GPU`.**
