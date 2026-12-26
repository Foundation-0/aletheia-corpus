# 3-Continent Non-Claude Council Synthesis — `LPI-69` / `EXP-TUBEGUARD-1`
**Title:** The Macroscopic Wilkinson Tube Unification (`Vector #4 × Vector #5 × SiliQuant × SiliGoedel-V3.2 × Qwen4-35B-A3B MoE × Blackwell NVFP4`)
**Date:** 2026-12-14 (UTC)
**Compliance:** STRICT `H4` (0 Claude anywhere) | Law 2 (Steelman) | Law 3 (Adversarial Multi-Basis Tomography) | Law 4 (Honest Scope) | Law 5 (Exact-Operator Discipline, 0 Smuggling)
**Council Seats (all non-Claude):**
- **Asia (`qwen` / `qwen4-max`):** Mathematical theory, exact bounds, rational witnesses `W1–W6`, and adversarial obstructions (`COUNCIL_LPI69_ASIA_QWEN.md`, sha `0809d1543aa7`, 49.4 KB).
- **Europe (`vibe` / `mistral-large-4-0`):** Adversarial falsification, strict inference-observable selection rules, matched null controls, and Holm-Bonferroni kill gates (`COUNCIL_LPI69_EU_VIBE.md`, 22.1 KB).
- **North America (`muse` / `muse-ember-1.1`):** Zero-overhead inference-time `TubeGuard` / MoE Router-`TubeGuard` architecture, Blackwell `sm_120` `NVFP4` + Mean-Centered `FWHT` fused CUDA/PTX kernel design, and Brev `sm_120` benchmark spec (`COUNCIL_LPI69_NA_MUSE.md`, 64.6 KB; sign typo `mean - val` corrected to `val - mean` below).

---

## 1. Core Unification Thesis (Exact Geometry vs. Broken Analogies)

**What IS an exact operator equivalence between Vector #4 (binary64 discriminant sign-flip cliffs) and Vector #5 (low-bit LLM quantization cliffs):**
Both are backward-perturbation problems around codimension-1 discriminant hypersurfaces $\Sigma$, governed by an exact norm-dependent tube radius $\mathrm{dist}(x, \Sigma)$ and sharp ejection certificates:

| Locus | Discriminant $\Sigma$ | Exact Tube Radius | Sharp Certificate / Ejection | Structural Status |
|---|---|---|---|---|
| **Cholesky / `PC-WSC` Hessian** | $\Sigma_{\mathrm{PSD}} = \bigcup_k \{\det H_{1:k,1:k}=0\}$ | $\mathrm{dist}_2(H, \Sigma_{\mathrm{PSD}}) = \lambda_{\min}(H)$ | $a > a_c := \max(0, \varepsilon_H \lambda_1 - \lambda_{\min})$; $s_k(a) \ge s_k(0) + a$ | **EXACT** (curved determinantal cone) |
| **MoE Top-$k$ Router** | $\Sigma_{\mathrm{route}} = \{g : g_{(k)} = g_{(k+1)}\}$ (sub-arrangement of braid $\mathcal{A}_{E-1}$) | $\mathrm{dist}_\infty = \Delta_{\mathrm{router}}/2$, $\mathrm{dist}_2 = \Delta_{\mathrm{router}}/\sqrt{2}$ | $\Delta_{\mathrm{router}} > \max_{i\in S_k, j\notin S_k}(\delta g_j - \delta g_i)$ (tightest); $\Delta_{\mathrm{router}} > 2\|\delta g\|_\infty$ (sharp symmetric) | **EXACT** (flat hyperplane arrangement) |
| **Autoregressive Logit Argmax** | $\Sigma_{\mathrm{argmax}} = \{z : z_{(1)} = z_{(2)}\}$ | $\mathrm{dist}_\infty = \Delta_{\mathrm{logit}}/2$, $\mathrm{dist}_2 = \Delta_{\mathrm{logit}}/\sqrt{2}$ | Order-statistic 1-Lipschitz (not literally Weyl): $\Delta_{\mathrm{logit}} > \rho_{\mathrm{quant}}$ (head-only exact iff $\delta h = 0$) | **EXACT** locally; **INCOMPLETE** under $\delta h \ne 0$ |
| **Blackwell `NVFP4` Block-16 Microscaling** | E2M1 dead-zone $|x_i| < \|x\|_\infty / 24$ | Tube inflation $\Phi_{16}(x) = 4\|x\|_\infty / \|x\|_2 \in [1, 4]$ | Worst-case rel. MSE bound $\Phi_{16}(x)^2 / 36$ (`16×` spike vs flat); `MC-FWHT` strictly lowers scale iff $4|\bar{x}| > \|H_{16} x_c\|_\infty$ | **EXACT** (orthogonal uncertainty; no universal flattener) |

**Where the naive unification BREAKS (Asia Theorems 4.6, 4.9, 5.1, 5.3, 5.5 + Europe Audit):**
1. **Incoherent Cancellation vs. Worst-Case Vacuity (Theorem 5.1, Corollary 5.2):** Worst-case entrywise alignment yields $\|h\|_1 / \|h\|_2 \in [1, \sqrt{d}]$ (`45.25×` at $d=2048$). Under exponential logit gaps, a worst-case radius escalates `98.9%` of tokens (vacuous) vs `9.5%` under RMS calibration. Conversely, deterministic RTN and Hessian-aware rounding can produce coherent $O(d\varepsilon)$ drift (`Δw = -(ε/2)1`, `h = 1`), so stochastic cancellation is an explicit noise-model assumption, not a free theorem.
2. **Upstream-Drift False-Safe Impossibility (`H5`, Theorem 5.3, Witness `W6`):** Any guard operating solely on output observables $(\tilde{z}, \widetilde{W}_{\mathrm{head}}, \|\tilde{h}\|)$ is provably incapable of certifying reference fidelity when early-layer drift flips $\tilde{h}$ across the decision hyperplane into the opposite high-margin chamber (`W6`: $W=(1,-1)^\top$, $h=1 \to \tilde{h}=-1$ yields $\tilde{\Delta}_{\mathrm{logit}} = 2$ and $\rho_{\mathrm{head}} = 0$, indistinguishable from a clean input $h=-1$). Mid-network guards at discontinuity loci (MoE routers) are mathematically necessary, not optional.
3. **Softmax Placement & Peakedness Modulation (Theorem 5.5):** Softmax does *not* remove the top-$k$ jump discontinuity (exact crossing limit $\|\tilde{y}-y\|_2 = p_{(k)} \|f_{e_{\mathrm{in}}}(h) - f_{e_{\mathrm{out}}}(h)\|_2$ vs smooth in-chamber bound $\frac{k}{2}F\|\delta g\|_\infty + \bar{L}\|\delta h\|_2$), **nor** is every flip an $O(1)$ catastrophe. Post-top-$k$ renormalization (`Qwen4MoeTopKRouter` with `norm_topk_prob=True`) amplifies the jump relative to pre-top-$k$ softmax by $Z_{\mathrm{all}}/(C+e^b) \ge 1$; peaked gating ($p_{(k)} \ll 1$) reduces the jump to an $O(p_{(k)})$ ripple while flat gating ($p_{(k)} \approx 1/k$) realizes a full $\Theta(1)$ shock.
4. **Hadamard Uncertainty & No Universal Flattener (Theorems 4.4–4.9):** $H_{16}$ is an isometric involution swapping spikes and flats ($\Phi_{16}(e_1)=4 \leftrightarrow \Phi_{16}(H_{16}e_1)=1$; $\Phi_{16}(\mathbf{1})=1 \leftrightarrow \Phi_{16}(H_{16}\mathbf{1})=4$). No fixed $U \in O(16)$ bounds $\Phi_{16}(Ux) < 4$ uniformly; randomized Hadamard contracts in expectation ($\mathbb{E}[\Phi_{16}(HDx)] \le \sqrt{2\ln 16} \approx 2.36$). Un-centered `FWHT` *re-creates* a $\Phi \to 4$ spike on high-DC blocks; Mean-Centered `FWHT` strictly shrinks block scale **if and only if** $4|\bar{x}| > \|H_{16} x_c\|_\infty$ (and requires a nonempty rescue window $[\frac{m}{24}, \frac{d}{24})$ plus accurate DC storage since DC error scales by $16\,\delta_{\mathrm{DC}}^2$).
5. **1-D Path Percolation Is a Finite-Size Crossover (Theorem 3.1, Corollary 3.2):** Exact reference survival $P_{\mathrm{survive}}(L) = \prod_{t=1}^L (1 - p_{\mathrm{flip},t}) \in [e^{-pL/(1-p)}, e^{-pL}]$ exhibits a sharp finite-size crossover at $p_c \asymp 1/L$ (`p <= 1.96e-5` for `99%` survival at $L=512$), NOT a thermodynamic phase transition; and reference survival is a lower bound on formal proof success under an absorbing-error model.

---

## 2. Exact Closed-Form Operators & Rational Witnesses ($\mathbb{Q}$)

All 6 exact rational witnesses from Asia (`W1–W6`) are directly machine-verifiable in pure `fractions.Fraction`:
- **`W1` (Schur sign flip & ejection):** $H = [[1,1],[1,1]]$, $\Delta H = \mathrm{diag}(0, -1/100) \implies s_2 = -1/100 < 0$; adding $a = 1/100$ ejects to $s_2 = 1/101 > 0$.
- **`W2` (Fixed $a=0.15$ over-damping):** Scalar $H=[1], g=[1], \varepsilon_b^2 = 1/100$: exact $a^* = 1/100 \implies J(a^*) = 1/101$ vs $a_{\mathrm{heur}} = 3/20 \implies J = 13/529$ (suboptimality ratio `1313/529 ≈ 2.482×`, diverging as $O(2^{2b})$ as $b\to\infty$).
- **`W3` (Fixed $a=0.15$ under-damping sign flip):** $H=\mathrm{diag}(1,0)$, $\bar{\lambda}=1/2$, $a_{\mathrm{heur}} = 3/40$, $\varepsilon_H = 1/10$: $\Delta H = \mathrm{diag}(0, -1/10)$ breaks $H + a_{\mathrm{heur}}I + \Delta H = \mathrm{diag}(43/40, -1/40)$ (negative pivot!), whereas exact floor $a_c = 1/10$ (+ margin $a=11/100$) certifies $\lambda_{\min} \ge 1/100 > 0$.
- **`W4` (`NVFP4` dead-zone annihilation):** $x = e_1 + \frac{1}{100}\sum_{i=2}^{16} e_i$: $s = 1/6$, dead-zone $1/24 > 1/100$ annihilates all 15 tail coordinates ($\mathrm{MSE} = 15/10^4$, rel. MSE $15/10015$).
- **`W5` (`MC-FWHT` infinite improvement ratio):** $x = \mathbf{1}_{16} + \frac{1}{8}(e_1 - e_2)$: un-centered `FWHT` hits DC peak $d=4 > m=1/16$, dead-zone $1/6$ wipes out all AC ($\mathrm{MSE} = 1/32$, $\Phi \approx 3.995$); mean-centered `FWHT` sets $s_c = 1/96$, landing AC entries exactly on E2M1 value $6$ ($\mathrm{MSE} = 0$, $\Phi = \sqrt{2}$).
- **`W6` (`H5` false-safe upstream drift):** $W_{\mathrm{head}} = (1, -1)^\top$, $\Delta W = 0$, $h=1 \to \tilde{h}=-1$: argmax flips $1 \to 2$ while $\tilde{\Delta}_{\mathrm{logit}} = 2$ and $\rho_{\mathrm{head}} = 0$.
- **Exact Per-Layer Optimal Damping (Definition 1.9 + Minimax Dual):**
  - Statistical + stability floor: $a_\ell^*(H_\ell, \varepsilon_b) = \max\{a_{\mathrm{stat}}^*(H_\ell, \varepsilon_b),\; \max(0, \varepsilon_H \lambda_1 - \lambda_{\min})\} + \delta_{\mathrm{margin}}$ where $a_i^* = \varepsilon_b^2 / w_i^2$.
  - Minimax spectral dual on signal band $[\lambda_{\mathrm{sig}}, \lambda_1]$:
    $$a_{\mathrm{mm}}^* = \frac{-(1-\varepsilon_b^2)(\lambda_1+\lambda_{\mathrm{sig}}) + \sqrt{(1-\varepsilon_b^2)^2(\lambda_1+\lambda_{\mathrm{sig}})^2 + 16\varepsilon_b^2 \lambda_1 \lambda_{\mathrm{sig}}}}{4}.$$

---

## 3. Europe Seat Falsification Protocol, Matched Nulls & Kill Gates

Europe (`mistral-large-4-0`) audited every claim for leakage, confounding, and post-hoc threshold gaming, establishing 5 strict experimental rules embedded verbatim into Exp 1A & Exp 1B:
1. **Strict Inference-Observable Selection:** Every `TubeGuard` and Router-`TubeGuard` policy MUST score tokens using ONLY quantized-run observables ($\tilde{\Delta}_{\mathrm{logit}} = \tilde{z}_{(1)} - \tilde{z}_{(2)}$, $\tilde{\Delta}_{\mathrm{router}} = \tilde{g}_{(k)} - \tilde{g}_{(k+1)}$, quantized entropy, quantized hidden norm). Never select escalated tokens using FP16/BF16 reference margins (report reference-margin oracle separately as an upper-bound diagnostic only).
2. **Tier-1 vs. Tier-2 Escalation Honesty:** Separate *Tier-1* (recompute `lm_head` only in FP16 on the quantized hidden state $\tilde{h}$) from *Tier-2* (full FP16 step on clean context) so head quantization error vs. upstream backbone drift (`H5`) are never conflated.
3. **Matched Nulls Required for Every Claim:**
   - `H1` (`PC-WSC` $a_\ell^*$): Compare against fixed $a \in \{0.0, 0.01, 0.15\}$ AND a **5-seed layer-permuted $a_\ell^*$ null** (destroys per-layer spectral matching while preserving the global damping distribution!).
   - `H2` (Logit `TubeGuard`): Compare against **5-seed Random-$k\%$** and **Top-Entropy-$k\%$** at matched budgets $k \in \{1\%, 2\%, 5\%, 10\%, 20\%\}$. Exact paired McNemar + DeLong 95% AUROC CI + Wilson 95% CIs.
   - `H3` (MoE Router Cliff): Norm-normalized relative L2 shock $\|\tilde{y}-y\|_2 / \|y\|_2$ stratified across `3 layer buckets × 3 input-norm terciles` (kills high-norm confounding!) with Mann-Whitney U + 2,000-permutation stratified test + graded shock by swapped-expert count; plus **LIVE causal forward-hook** Router-`TubeGuard` (`<= 5%` budget) vs Random-5% and Router-Entropy-5%.
   - `H4` (`NVFP4` `MC-FWHT`): Verify Walsh-DC dominance frequency ($4|\bar{x}| > \|H_{16} x_c\|_\infty$) + stratified gain across $|\bar{x}|$ deciles + end-to-end 64-layer held-out Lean NLL/flips across BF16, Naive `NVFP4`, Un-centered `FWHT-16`, and Mean-Centered `FWHT-16`.
   - `H5` (False-Safe Upstream Drift): Measure exact fraction of flipped tokens with high quantized margin ($\tilde{\Delta}_{\mathrm{logit}} \ge \text{median}$ and top-quartile) — quantifying the live empirical footprint of Asia Theorem 5.3!
4. **Holm-Bonferroni FWER Control:** All 5 primary preregistered hypotheses (`H1`–`H5`, `PREREG_LPI69_WILKINSON_TUBEGUARD_DEC14.json`, sha `e7da7f55e88f`) tested at $\alpha = 0.05$ with Holm step-down adjustment. Any failed primary kill gate (e.g., `TubeGuard-10%` failing to beat `Random-10%` by `>= 25 pp` or AUROC `< 0.80`) MUST be reported honestly as `PARTIAL` or `FALSIFIED` (Law 4).

---

## 4. North America Seat Systems Architecture & Blackwell `sm_120` Kernel Spec

North America (`muse-ember-1.1`) designed the zero-overhead production systems layer:
1. **Inference-Time `TubeGuard` (Two-Tier Decode Pipeline):**
   - **Zero extra pass for monitoring:** Fused warp-level top-2 reduction on the logit output computes $\tilde{\Delta}_{\mathrm{logit}} = \tilde{z}_{(1)} - \tilde{z}_{(2)}$ in `< 8 µs` (`< 0.1%` decode latency) with `0` extra HBM traffic.
   - **Calibration:** Calibrate $\hat{\rho}_b$ from 128 held-out calibration prompts as the empirical quantile matching target budget $k \le 10\%$ (avoiding worst-case $\sqrt{d}$ vacuity!).
   - **Two-tier escalation:** Tier-1 (FP16 `lm_head` matvec on $\tilde{h}$) is ultra-cheap (`~0.15 ms` for $V=151\text{k}, d=4096$); Tier-2 (full FP16 step on flagged prefix/step) handles deep upstream drift (`H5`) via KV-cache parity check.
2. **MoE Router-`TubeGuard` (`Qwen4-35B-A3B`):**
   - Keeping all 40 router weight matrices (`40 × 256 × 2048` in FP16) costs only **41.94 MB** (`0.06%` of 35B weights) and eliminates router weight quantization error completely — mandatory baseline before any router quantization!
   - When upstream hidden-state drift $\delta h$ pushes a token into the router tube $\tilde{\Delta}_{\mathrm{router}} < \hat{\rho}_{\mathrm{router}}$, **Router-`TubeGuard`** either (a) recomputes the current MoE block/router in higher precision, or (b) expands top-$k \to k+1$ on the boundary tie pair for the `< 5%` flagged tokens (`<= 1.006×` active FLOPs overhead at `k=8`!).
3. **Blackwell `sm_120` Fused `MC-FWHT` + `NVFP4` Microscaling Kernel (Brev Benchmark Spec, `<= $14.18` Pool):**
   - **16-lane sub-warp register-only implementation:** 16 consecutive threads hold 1 block-16 slice in registers (`float val`):
     1. Compute block mean $\bar{x} = \frac{1}{16}\sum_{i=0}^{15} x_i$ via 4 `__shfl_xor_sync(0xFFFFFFFF, ..., delta)` butterflies (`delta = 1, 2, 4, 8`).
     2. **Center (sign verified!):** `float c = val - mean;` *(corrected from draft typo `mean - val` in `COUNCIL_LPI69_NA_MUSE.md` L317!)*
     3. 4-stage in-register Sylvester `FWHT-16` butterfly (`__shfl_xor_sync` with sign from `(lane & delta) ? -1.f : 1.f`, multiplied by `0.25f`).
     4. Sub-warp `amax = max(|y_i|)` via 4 `__shfl_xor_sync` max-reductions; E4M3 scale $s = \mathrm{E4M3}(\mathrm{amax}/6.0)$; hardware PTX `cvt.rn.satfinite.e2m1x2.f32` packing 8 FP4 pairs (`uint32_t`) + FP16 side-channel DC scalar `mean` (16 bits per 16 values = `1.0 bpw` raw, or `0.5 bpw` in E4M3 / folded into linear bias $W\bar{x}\mathbf{1}$ at **`0.0` extra bpw**!).
   - **Brev `sm_120` Hardware Validation Gates (`G1–G6`):**
     - `G1`: Zero PTX fallback — `cuobjdump --dump-sass` confirms native `F2FP` / `CVT` E2M1 SASS and `SHFL.BFLY` with `0` local memory spills (`STL`/`LDL = 0`).
     - `G2`: Exact bit-level match against CPU golden reference (`0` E2M1 nibble mismatches across random + adversarial `W4/W5` blocks).
     - `G3`: Bandwidth efficiency `>= 80%` of HBM/GDDR7 peak on `4096 × 4096` and `16384 × 4096` tensors (memory-bound; fused `MC-FWHT` adds `<= 10%` wall-clock over naive `NVFP4`).
     - `G4`: `ncu` confirms `smsp__sass_inst_executed_op_shared_ld/st == 0` (100% register-resident butterfly).
     - `G5`: `W5` DC-dominated blocks achieve `>= 10×` lower MSE than un-centered `FWHT` on actual `sm_120` silicon.
     - `G6`: Total Brev run cost `<= $3.00` (well within `$14.18` Brev credit pool) with real NVML power/energy receipts.
