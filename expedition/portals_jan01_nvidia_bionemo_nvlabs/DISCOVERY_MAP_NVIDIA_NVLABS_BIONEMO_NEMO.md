# Phase-1 Discovery Map: Four-Org NVIDIA Research Portal (`NVlabs`, `nvidia-bionemo`, `nvidia-nemo`, `NVIDIA`)

- **Protocol:** `LPI-479` Phase-1 Discovery Ring ONLY (`SOP-28` Tangential Aperture + `SOP-27` Why-Peeling & T1–T4 False-Bedrock Sieve). Zero Lean boilerplate, zero Mathlib, zero Grok/Astra, zero GPU, zero external writes/PRs (`SOP-23`: strict `HOLD_NO_PR` on all upstream NVIDIA orgs).
- **Date:** 2027-01-01 | **Agent:** `arch-genesis-neon` | **Assignment:** `#9426` (PI Request #5)
- **Exact Adversarial Oracle:** `probe_nvidia_nvlabs_bionemo_nemo.py`
  - File SHA-256: `f5c95f451810e87b9a7f0ef03cbf3e3adf2980309e4355edf929856d41e03bd6`
  - R4 3-Mode (`-I -B`, `-I -O -B`, `-I -B -W error`) Byte-Identical Stdout SHA-256: `a64894f489ef317ceda739453605e282160234fd39d421516ddf2aa3e066d9f0`
  - Canonical Payload SHA-256: `111e189486c60cb97e406e34d2e1ee5472a2a9818e415a9b3022079e7cbe5e59`
  - Purity Audit: `0` floats, `0` `float()` calls, `0` bare `assert`s, `0` `__pycache__`, pure Python stdlib (`fractions.Fraction`, exact `int`, `math.isqrt`).

---

## 0. Step-0 Anti-Dupe Audit & Four-Org Cartography

Before selecting targets, we audited both `epistemic_rag.sqlite` and prior `portals_jan01_*` artifacts:
- `lpi:LPI-446` covers Dec-31 `weft-loom#101` + HKL `U-3P` `math0` work (zero overlap).
- `portals_jan01_diffusion_convergence/DISCOVERY_MAP_DIFFUSION_CONVERGENCE.md` (and PR `Moissanite-Labs/diffusion#12`) already covered `NVlabs/Sana` (`sana_gdn_blocks.py`, `scm_scheduler.py`) and `NVlabs/SoloSpec` (`rollout.py`); both were explicitly excluded to guarantee zero duplication.
- Live `epistemic_rag.sqlite` query returned **0 hits** on all five selected repositories (earlier `GatedDeltaNet` RAG entries `P077..P390` targeted GDN-1 scalar gates, not `GatedDeltaNet-2`'s channel-wise `b_t ⊙ k_t` non-normal operator or Triton `_gdn2_beta_guard_fwd_kernel`).

### Four-Org High-Signal Cartography & Pinned T0 Sources

| Org | High-Signal Repos Surveyed (Read-Only `gh api`) | Selected Pinned Target | Pinned Commit SHA | Non-`main` / Open PR Surface Inspected |
| :--- | :--- | :--- | :--- | :--- |
| `NVlabs` | `GatedDeltaNet-2`, `FastGen`, `ChronoEdit`, `OmniVinci`, `VILA` (skipped `Sana`, `SoloSpec` per anti-dupe) | `NVlabs/GatedDeltaNet-2` | `de8476de0fecae08fc16f0bf3154900244c61c73` | `main`; `lit_gpt/gdn2.py`, `fused_recurrent_gdn2.py`, `chunk_gdn2.py` |
| `NVlabs` | `FastGen` (trajectory matching: MeanFlow, AYF, sCM, transition weights) | `NVlabs/FastGen` | `21ac80c78c6cf9b84025ce1443f4c71544a6aaff` | `main`; `mean_flow.py`, `ayf.py`, `sCM.py`, `common_loss.py` |
| `nvidia-nemo` | `Emerging-Optimizers`, `RL`, `Automodel`, `Megatron-Bridge` | `nvidia-nemo/Emerging-Optimizers` | `298c02b5d7c071b729f2398ef8420a99a8028d83` | `main`; `muon_utils.py`, `muon.py`, `procrustes_step.py`, `stiefel.py`, `isospectral.py`, `sinkhorn_utils.py`, `spectral_clipping_utils.py`, `polargrad.py` |
| `nvidia-bionemo` | `avgflow`, `Proteina-Complexa`, `mlip_splice`, `bionemo-framework` | `nvidia-bionemo/avgflow` | `5cca12f6bcc26ee61d707fc3a1164cd272ea6695` | `main`; `minimal_avg_flow.py`, `flow_matcher.py` |
| `NVIDIA` | `Model-Optimizer` (NVFP4/MXFP4 kernels & quantization), `cutlass`, `PhysicsNeMo` (skipped boilerplate SDKs) | `NVIDIA/Model-Optimizer` | `354a73ab65dd415b7b6bd96f7bb7e8c3b6414f57` | `main`; `numeric_utils.py`, `nvfp4_tensor.py`, `mxfp4_tensor.py`, `cast_mxfp4_to_nvfp4.py`, `nvfp4_act_headroom.py`, `nvfp4_gemm.py` |

---

## 1. Executive Operator Atlas (Stage A → Stage B)

| Pillar | Upstream Pinned Target | Stage-A Code Mechanism | Stage-B Coordinate-Free Operator | Novelty | Unlock Horizon |
| :--- | :--- | :--- | :--- | :---: | :---: |
| **P1** | `NVlabs/GatedDeltaNet-2` (`de8476de0fec`) | Channel-wise erase `b_t ⊙ k_t` + `_gdn2_beta_guard_fwd_kernel` (`chunk_gdn2.py:104-225`) | Non-normal rank-1 update $A = (I - k(b \odot k)^T)\mathrm{Diag}(\alpha)$: Sylvester–Schur contractivity law, 2-step spectral blowup $\rho(M_2 M_1) > 1$, guard false-alarm & OOB bypass | **`N2`** | `U-4` |
| **P2** | `nvidia-nemo/Emerging-Optimizers` (`298c02b5d7c0`) | `newton_schulz("aol")` (`muon_utils.py:72,96,225`), `Muon(num_ns_steps=8)` (`muon.py:93`), `procrustes_step` (`procrustes_step.py:67-82`), `stiefel.py:83-108`, `sinkhorn_utils.py:24-89` | Polynomial sign-inversion & cyclic global gradient ascent on $I_4$ (`aol` default `steps=8`), unique $\gamma=\frac{1}{8}$ 5th-order skew-expansive identity $P^T P = I + \frac{1}{64}(X^T X)^3$, Sinkhorn block-support RMS invariant | **`N2`** | `U-4` |
| **P3** | `nvidia-bionemo/avgflow` (`5cca12f6bcc2`) | Matrix-Fisher `factor()` / `_logcf_bwd()` (`minimal_avg_flow.py:237-293`), `flow_matcher.py:143-159` | Closed-form Matrix-Fisher expectation $g_1(c) = \frac{1}{3} - \frac{I_1(2c)}{3c(I_0(2c)+I_1(2c))}$ on $F=\mathrm{diag}(c,c,-c)$; uniform-trapezoid $\mathrm{conv}(SO(3))$ chirality breach $\to O^-(3)$; exact $x=u^2$ fix + PRNG key reuse | **`N2`** | `U-4` |
| **P4** | `NVIDIA/Model-Optimizer` (`354a73ab65dd`) | `mxfp4_to_nvfp4_global_amax` (`numeric_utils.py:39-85,181-184`), `nvfp4_tensor.py:24-50`, `cast_mxfp4_to_nvfp4.py:18-32,190`, `nvfp4_act_headroom.py:85-171` | Exact 17-octave E4M3FN power-of-2 lattice $k\in[-9,8]$, octave-18 $6/8$ E2M1 closure, `four_over_six` $\frac{4}{7}\cdot 2^d$ non-representability, exact $1/5$ vs $1/17$ ($17/5\times$) block-max error separation, $2^{5/64}$ bin-center overshoot | **`N2`** | `U-3` |
| **P5** | `NVlabs/FastGen` (`21ac80c78c6c`) | `MeanFlow._reduce_mf_loss` (`mean_flow.py:389-415,475-479`), `AYF.normalize` (`ayf.py:106-113`), FD JVP (`mean_flow.py:254-286`, `common_loss.py:345-372`), `transition_score_weight` (`common_loss.py:120-169`) | Non-L2 adaptive-weight continuity-equation mode-collapse ($p=\frac{1}{2}$ exact bias $1/3$; $p=1$ redescending Lorentzian bistability), $151\times$ FD JVP strip degradation + corner zeroing, exact $1/v$ transition variance cancellation | **`N2`** | `U-3` |

---

## 2. Pillar-by-Pillar Deep Excavation (`SOP-27` Why-Peeling + T1–T4 Sieve)

### Pillar 1 — `NVlabs/GatedDeltaNet-2` (`de8476de0fec`): Non-Normal Channel-Contrast Contractivity Law & Beta-Guard Defects

- **Stage A (Author's Terms):** `lit_gpt/gdn2.py:84-118,340` replaces GatedDeltaNet-1's scalar erase rate $\beta_t \in \mathbb{R}$ with a channel-wise vector $b_t \in [0, 1]^{d_k}$ (or $[0, 2]^{d_k}$ when `allow_neg_eigval=True`), yielding state transition $S_t = A_t S_{t-1} + k_t (w_t \odot v_t)^T$ with $A_t = (I - k_t(b_t \odot k_t)^T)\mathrm{Diag}(\alpha_t)$ and $\alpha_{t,i} = \exp(g_{t,i}) \in (0, 1]$. To stabilize training, `chunk_gdn2.py:104-225` introduces `_gdn2_beta_guard_fwd_kernel`, computing `g_max = tl.max(b_g, axis=1)` (L181), `c2 = tl.exp(-2.0 * g_max)` (L193), `r2_crit = max((c2 - 1) * (1 - (1 - a)^2 / c2), 0)` (L194-197), and shrinking variance `r2 = n * nu - a^2` toward scalar mean `mu = a / n` whenever `r2 > r2_crit` (L200-208).
- **Stage B (Coordinate-Free Operator & Exact Theorems — `N2`):**
  1. **Universal Non-Normal Destabilization at $\alpha = 1$:** For any unit key $k \in S^{d-1}$ and any non-constant $b \in [0, 1]^d$ on $\mathrm{supp}(k)$, the transition $M = I - k(b \odot k)^T$ has eigenvalues in $[0, 1]$ ($\rho(M) \le 1$) yet is strictly **non-contractive**: on $\mathrm{span}\{k, b \odot k\}$,
     $$\det(I - M M^T) = -\mathrm{Var}_{k^2}(b) < 0 \implies \|M\|_2 > 1.$$
     The exact single-step spectral ceiling is $\sigma_{\max} = \phi / \sqrt{2} = \frac{1+\sqrt{5}}{2\sqrt{2}}$ for $b \in [0, 1]^d$ and $\sqrt{2}$ for $b \in [0, 2]^d$.
  2. **2-Step Alternating Exponential Blowup ($\rho(M_2 M_1) > 1$):** Even though EVERY individual matrix has $\rho(M_t) \le 1$, alternating two keys with $b \in [0, 1]^2$ achieves **strict spectral radius $> 1$**: for $k_1 = (c_1, s_1), b_1 = (0, 1)$ and $k_2 = (c_2, s_2), b_2 = (1, 0)$,
     $$1 - \mathrm{tr}(M_2 M_1) + \det(M_2 M_1) = c_2 s_1 (c_2 s_1 - c_1 s_2).$$
     At Pythagorean witness $k_1 = (4/5, 3/5), k_2 = (3/5, 4/5)$: charpoly$(1) = -63/625 < 0$ and $\rho(M_2 M_1) > 109/100$. With `allow_neg_eigval=True` ($b \in [0, 2]^2$), witness $k_1 = (15/17, 8/17), k_2 = (8/17, 15/17)$ gives $\rho(M_2 M_1) > 161/100$ (bounded above by $\|M\|_2^2 \le 2$).
  3. **Exact Necessary & Sufficient Heterogeneous-Decay Contractivity Law:** For arbitrary $k \in \mathbb{R}^d$, $b \in \mathbb{R}^d$, and heterogeneous decay $\alpha \in [0, 1)^d$, Sylvester–Schur complement elimination on $I - A A^T \succeq 0$ gives the exact single-pass $O(d_k)$ criterion:
     $$\|(I - k(b \odot k)^T)\mathrm{Diag}(\alpha)\|_2 \le 1 \iff \left(\sum_{i=1}^d \frac{k_i^2}{1 - \alpha_i^2}\right)\left(\sum_{i=1}^d \frac{\alpha_i^2 b_i^2 k_i^2}{1 - \alpha_i^2}\right) \le \left(1 + \sum_{i=1}^d \frac{\alpha_i^2 b_i k_i^2}{1 - \alpha_i^2}\right)^2.$$
     Verified with **69/69 exact matches** against rational $LDL^T$ PSD testing in `probe_nvidia_nvlabs_bionemo_nemo.py`.
  4. **Two Concrete Defects in `_gdn2_beta_guard_fwd_kernel` (`chunk_gdn2.py:181-208`):**
     - **Defect 1A (False-Alarm Contrast Collapse):** Line 181 computes `g_max = max(b_g)` over ALL $K$ channels, including channels where $k_j = 0$. Witness $k = (3/5, 4/5, 0), b = (0, 1, 0), \alpha = (1/2, 1/2, 9999/10000)$ is **strictly contractive** (`I - A A^T >= 0` exact), yet `chunk_gdn2.py` inflates $r^2 / r^2_{\text{crit}} > 1000\times$ and crushes channel contrast by $\eta^2 < 1/1000$ ($>96.8\%$ collapse). Our exact decay-weighted criterion passes it with zero false alarm.
     - **Defect 1B (Out-of-Band Residual Bypass):** Line 197 clamps `r2_crit = max(r2_crit, 0.0)`, and line 200 triggers only on `r2 > r2_crit`. Whenever $a > 1 + c$ (e.g., unnormalized $k = (1, 1), b = (2, 2), \alpha = (4/5, 4/5)$ where $a = 4 > 1 + 5/4$), `r2 = 0` is NOT `> r2_crit = 0`, so `unsafe = False` and an exploding update ($\|A\|_2 = 12/5 = 2.4$) passes completely unguarded!
- **T1–T4 Sieve & Honest Caveat:** During excavation we first tested whether `chunk_gdn2.py:194` missed a factor of $n = \|k\|^2$ for uniform decay; exact algebra proved $\sqrt{n}$ cancels identically in $k y^T$, so `r2_crit` IS exact for uniform $\alpha_i \equiv 1/c$ inside $|1 - a| \le c$. The genuine defects are heterogeneous decay (`g_max` decoupling) and the out-of-band $|1 - a| > c$ clamp bypass.

---

### Pillar 2 — `nvidia-nemo/Emerging-Optimizers` (`298c02b5d7c0`): Global Sign-Inversion in Default `Muon("aol")`, 5th-Order Skew-Expansive Procrustes, & Sinkhorn Support Obstruction

- **Stage A (Author's Terms):** `muon.py:71-93,130-137` exposes `Muon(..., coefficient_type="aol")` with default `num_ns_steps: int = 8`, routing to `muon_utils.newton_schulz` (`muon_utils.py:225-249`), which divides $x$ by Frobenius norm `fnorm(x)` and runs quintic polynomials from `_COEFFICIENT_SETS` (`muon_utils.py:31-94`). Separately, `psgd/procrustes_step.py:29-82` updates $Q$ by `Q += s*(RQ + 0.5*s*(RRQ + 0.25*s*RRRQ))` for `order=3`, while `riemannian_optimizers/retractions/stiefel.py:83-108` implements Cayley retraction and `sinkhorn_utils.py:24-89` implements masked Sinkhorn balancing.
- **Stage B (Coordinate-Free Operators & Exact Theorems — `N2`):**
  1. **Catastrophic `"aol"` Sign-Inversion & Default `Muon(coefficient_type="aol")` Global Gradient Ascent (`muon_utils.py:72,96,225` + `muon.py:93`):**
     - Step 0 of `"aol"` is $(a_0, b_0, c_0) = (4.0098, -7.0585, 2.4635)$, giving $p_0(1) = -1463/2500 = -0.5852 < 0$ with exact root $\sigma_{\text{crit}} \in (8836/10000, 8837/10000)$ ($\sigma_1^2 / \|G\|_F^2 > 78.09\%$). Because all four polynomials are odd, the sign flip never recovers at `steps=4`: $P_{\text{aol},4}(1) < -0.96$, and on full-rank $G = \mathrm{diag}(12, 5)$ ($\|G\|_F = 13$), $\langle G/\|G\|_F, \mathrm{NS}_{\text{aol},4}(G)\rangle < -1/2$ (literal gradient ascent).
     - **Far Worse at Default `num_ns_steps = 8`:** `_COEFFICIENT_ITER_MODES` (`muon_utils.py:96`) omits `"aol"` (unlike `"cubic5"`, which raises `ValueError` when `steps != 5` at L243), defaulting to `mode="cycle"`. Consequently, on **any well-conditioned full-rank gradient** with normalized singular values in $[0.05, 0.80]$ — **including the identity matrix $G = I_4$** ($\sigma_i = 1/2$!) — Steps 1–4 converge every singular value to $+1.0 > \sigma_{\text{crit}}$, Step 5 cycles back to $p_0$ and **flips the sign of the entire spectrum**, and Steps 6–8 converge to **$-1.0$**! Oracle certifies `NS_aol_8(I_4) ≈ -I_4` (`<I_4/||I_4||_F, NS_aol_8(I_4)> < -1.96`), all 7 tested singular values $\{0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.8\}$ flip to $< -0.98$, and Pythagorean $G = \mathrm{diag}(396, 203)$ (`||G||_F = 445`) gives `<G/||G||_F, NS_aol_8(G)> < -1.3`. Simply instantiating `Muon(params, coefficient_type="aol")` with default arguments turns Muon into **100% full-spectrum gradient ascent**!
  2. **`polar_express` Truncation & Exact Fixed-Point Orders (`muon_utils.py:45-60,116-148`):** Indices 6 and 7 are duplicate `(1.8564, -1.2132, 0.3568)`, and `repeat_penultimate` truncates `base[:steps]`: at `steps=5`, it skips the unguarded final cubic-convergence tuple $(15/8, -5/4, 3/8)$ ($p(1)=1, p'(1)=0, p''(1)=0$), causing a $>2.7\%$ overshoot at $\sigma=1$ (`pe5(1) > 1.027`), whereas `steps=8` hits $(15/8, -5/4, 3/8)$ (`|pe8(1) - 1| < 10^{-5}`). By contrast, `deepseekv4`'s tail $(2, -3/2, 1/2)$ is exact 2nd-order ($p(1)=1, p'(1)=0$).
  3. **Exact 5th-Order Skew-Expansive Identity of `procrustes_step` (`procrustes_step.py:67-82`):** For any skew-symmetric $X = aR$ ($X^T = -X$) and cubic polynomial $P_\gamma(X) = I + X + \frac{1}{2}X^2 + \gamma X^3$,
     $$P_\gamma(X)^T P_\gamma(X) = I + \left(\tfrac{1}{4} - 2\gamma\right)(X^T X)^2 + \gamma^2 (X^T X)^3.$$
     - Order-2 ($\gamma = 0$): $P_0^T P_0 = I + \frac{1}{4}(X^T X)^2 \succeq I$ (3rd-order orthogonal, strictly norm-inflating).
     - Taylor Order-3 ($\gamma = 1/6$): $P_{1/6}^T P_{1/6} = I - \frac{1}{12}(X^T X)^2 + \frac{1}{36}(X^T X)^3$ (indefinite: contractive for $\|X\|_2^2 < 3$, expansive above).
     - **`procrustes_step.py:81` ($\gamma = 0.5 \times 0.25 = \frac{1}{8}$):** Uniquely **annihilates the 4th-order defect**, yielding exact 5th-order orthogonality with **universal strict norm inflation** $P_{1/8}(X)^T P_{1/8}(X) = I + \frac{1}{64}(X^T X)^3 \succeq I$, and preserves orientation ($\det > 0$, permanently trapping $\det(Q) < 0$ in $O^-(n)$). Contrasted with exact all-orders orthogonality of `cayley_retraction` (`stiefel.py:83-108`), where $(I+B)^T(I+B) = (I-B)^T(I-B)$ identically for skew $B$. *(Honest caveat: $\gamma = 1/8$ is NOT a typo for $1/6$ — it is Xi-Lin Li's deliberate 4th-order cancellation, though the docstring at L46 inaccurately calls it a "Taylor expansion" and hides its monotonic singular-value drift.)*
  4. **Sinkhorn Block-Diagonal Support Obstruction (`sinkhorn_utils.py:34-89`):** On any block-diagonal support $\mathrm{diag}(A_1, A_2)$ with block sizes $(m_1, n_1)$ and $(m_2, n_2)$, row-RMS normalization permanently locks the column-$\mathrm{RMS}^2$ ratio at $\frac{m_1/n_1}{m_2/n_2}$ (witness $(3,1)+(1,2)$ gives exact permanent $6\times$ imbalance), while masking $m - m'$ rows forces mean column-$\mathrm{RMS}^2 = m'/m$.

---

### Pillar 3 — `nvidia-bionemo/avgflow` (`5cca12f6bcc2`): Exact Matrix-Fisher Closed Form, $\mathrm{conv}(SO(3))$ Chirality Breach $\to O^-(3)$, $x = u^2$ Fix, & JAX PRNG Bug

- **Stage A (Author's Terms):** `minimal_avg_flow.py:229-293` computes the $SO(3)$ Matrix-Fisher expectation $\mathbb{E}_{F}[R] = U\,\mathrm{diag}(g_1, g_2, g_3)\,V^T$ via VJP `_logcf_bwd` (L237-246) of `factor()` (L252-270), branching on `a = 2 * (s3 + s1)` (L259): when `a <= 1.0`, it evaluates a 512-point uniform trapezoid `r2` on $x \in [0, 1]$ (L267-270). `flow_matcher.py:143-159` samples time $t$ and initial noise $x_0$ for biomolecular 3D flow matching.
- **Stage B (Coordinate-Free Operator & Exact Theorems — `N2`):**
  1. **Exact Closed-Form Matrix-Fisher Expectation on Reflected Conformers $F = \mathrm{diag}(c, c, -c)$:** Here $s_1 = s_2 = c, s_3 = -c$, so $a = 2(s_3 + s_1) = 0 \le 1.0$ unconditionally selects the uniform-trapezoid `r2` branch. Two exact Bessel antiderivatives (verified identically through degree 13 in our oracle),
     $$\frac{d}{du}\!\left[u e^{-u}\big(I_0(u) + I_1(u)\big)\right] = e^{-u} I_0(u), \qquad \frac{d}{du}\!\left[\frac{u e^{-u}}{3}\big(u I_0(u) + (u+1)I_1(u)\big)\right] = u e^{-u} I_0(u),$$
     collapse the exact expectation for EVERY $c > 0$ to:
     $$g_1^{\text{exact}}(c) = g_2^{\text{exact}}(c) = -g_3^{\text{exact}}(c) = \frac{1}{3} - \frac{I_1(2c)}{3c\big(I_0(2c) + I_1(2c)\big)} < \frac{1}{3}.$$
     Geometrically, $\mathrm{tr}(F^T R) = c(R_{11} + R_{22} - R_{33}) = c(1 - 4 q_3^2)$ concentrates on the 2D maximizer submanifold $\{q_3 = 0\} \cong \mathbb{RP}^2 \subset SO(3)$, whose uniform average is the centroid $\mathrm{diag}(1/3, 1/3, -1/3)$ of the $\mathrm{conv}(SO(3))$ tetrahedron facet $g_1 + g_2 - g_3 \le 1$. Thus for EVERY $c > 0$,
     $$g_1^{\text{exact}}(c) + g_2^{\text{exact}}(c) - g_3^{\text{exact}}(c) = 1 - \frac{I_1(2c)}{c\big(I_0(2c) + I_1(2c)\big)} \in (0, 1).$$
  2. **Catastrophic Chirality Breach ($\mathrm{conv}(SO(3)) \to O^-(3)$ Mirror Reflection):** Because $e^{-2cx} I_0(2cx) \sim (4\pi c x)^{-1/2}$ has an integrable $x^{-1/2}$ spike at $x = 0$ whose true integral is $O(c^{-1/2})$, the 512-point uniform trapezoid assigns a constant endpoint weight $w_0 = 1/1022$ to $f(0) = 1$, which swamps the true integral once $\sqrt{c} \gtrsim N$. Exact dyadic-interval oracle certification of `minimal_avg_flow.py`'s exact `bessel0` + 512-point `r2`:
     - At $c = 5{,}000$ (routine at $t \approx 0.92$): $g_1 \ge 0.388$, **$g_1 + g_2 - g_3 \ge 1.166 > 1$** (already escapes $\mathrm{conv}(SO(3))$!).
     - At $c = 50{,}000$: $g_1 \ge 0.508$, **$g_1 + g_2 - g_3 \ge 1.524 > 1$**.
     - At $c = 500{,}000$: $g_1 \ge 0.696$, **$g_1 + g_2 - g_3 \ge 2.088 > 1$**.
     - At $c = 5{,}000{,}000$ (routine at $t \in [0.99, 0.999]$): $g_1 \ge 0.862$, **$g_1 + g_2 - g_3 \ge 2.587 \to +3$**, converging asymptotically to the **improper mirror reflection $\mathrm{diag}(+1, +1, -1) \in O^-(3)$ ($\det = -1$)** — breaking chiral $SO(3)$ equivariance on biomolecules!
  3. **Constructive 8×-Cheaper Fix:** The quadratic substitution $x = u^2$ ($dx = 2u\,du$) annihilates the $x^{-1/2}$ singularity (`2u = 0` at $u = 0$, $2u e^{-2cu^2} I_0(2cu^2) \sim (\pi c)^{-1/2}$ smooth on $(0, 1]$). Even with **64 nodes (8× fewer evaluations)**, our oracle certifies `facet <= 0.986 <= 1` across every $c \in [5\times 10^3, 5\times 10^6]$, strictly preserving $\mathrm{conv}(SO(3))$.
  4. **Secondary Concrete Bug (`flow_matcher.py:143-159`):** Line 143 splits `rng` once, then reuses the **same unsplit key `rng`** across `jax.random.uniform(rng)` (L148), `jax.random.beta(rng)` (L150), and `jax.random.normal(rng)` (L159), deterministically correlating flow time $t$ with initial Gaussian coordinates $x_0$.

---

### Pillar 4 — `NVIDIA/Model-Optimizer` (`354a73ab65dd`): Exact MXFP4$\to$NVFP4 Lattice, `four_over_six` 4/7 Binary Break, & Discrete Error Separation

- **Stage A (Author's Terms):** `utils/numeric_utils.py:39-85,181-184` and `utils/cast_mxfp4_to_nvfp4.py:18-32,190` cast MXFP4 (E8M0 per-32-block power-of-2 scales + E2M1 nibbles) to NVFP4 (two-level E4M3FN per-16-block scales + per-tensor `global_amax = 6 * 448 * 2^{k_max - 8}`), while `qtensor/nvfp4_tensor.py:24-50` supports `four_over_six` (`fp8_max_for_normalization = 256.0`) and `calib/nvfp4_act_headroom.py:85-171` calibrates global scale on a 512-bin $\log_2 \in [-40, 40]$ histogram.
- **Stage B (Coordinate-Free Lattice Theorems — `N2`):**
  1. **Exact 17-Octave Lossless Span & Octave-18 `6/8` Closure:** Exhaustive exact rational enumeration of E4M3FN (`min = 2^{-9}`, `max = 448`, normal range `28672`) proves its exact powers of 2 are precisely $k \in [-9, 8]$ (a **17-octave** lossless MXFP4$\to$NVFP4 span). At octave 18 ($k_{\max} - k_j = 18$), scale clamping halves the nibble, preserving **exactly $6/8$** of the E2M1 grid $\{0, 1, 2, 3, 4, 6\}$ losslessly while rounding only $\{1/2, 3/2\}$.
  2. **`four_over_six` 4/7 Binary Non-Representability Break (`numeric_utils.py:62,182` × `nvfp4_tensor.py:36-46`):** Setting `global_amax = 6 * 448 * 2^m` (hardcoded `E4M3_MAX = 448`) while normalizing with `fp8_max_for_normalization = 256` (`four_over_six=True`) yields `scale_2 = (7/4) * 2^m`, forcing per-block scales $\frac{4}{7} \cdot 2^{k_j - m}$. Because $7 \nmid 2^r$, **none** of the 18 octaves $d \in [-9, 8]$ is representable in E4M3FN — breaking lossless casting completely unless `global_amax` also uses `256` instead of `448`.
  3. **Exact Discrete Block-Max Error Separation:** Worst-case block-maximum relative quantization error is exactly **$1/5$ ($20\%$)** for MXFP4 (midpoint $5 \in [4, 6]$) versus **$1/17$ ($\approx 5.88\%$)** for NVFP4 normal scales (midpoint $17/16 \in [1, 9/8]$) — an exact **$17/5 = 3.4\times$** discrete worst-case improvement.
  4. **Exact Headroom Bin-Center Overshoot (`nvfp4_act_headroom.py:85-87,168-171`):** Half-bin width is $\frac{80}{2 \cdot 512} = \frac{5}{64}$ octaves, yielding exact irreducible quantization overshoot $2^{5/64} \in (1055/1000, 1056/1000)$ (`~5.56%`).

---

### Pillar 5 — `NVlabs/FastGen` (`21ac80c78c6c`): Adaptive-Weighted MeanFlow Mode-Collapse Bias, FD JVP Strip/Corner Annihilation, & Transition Weight Variance Law

- **Stage A (Author's Terms):** `trajectory_matching/mean_flow.py:389-415,475-479` multiplies flow-map losses by adaptive weights `1 / (loss + c)^p` (`poly_p`) and `rebalance_to_flow_matching` (`mean(fm_loss) / (mf_loss + 1e-5)`). `trajectory_matching/ayf.py:106-113` normalizes target residuals by `clamp(RMS(x), min=c)`. `mean_flow.py:254-286` + `common_loss.py:345-372` estimate JVPs by finite differences (`finite_difference_points`). `common_loss.py:120-169` implements `transition_score_weight` (`x0` vs `variance_matched`).
- **Stage B (Coordinate-Free Operators & Exact Theorems — `N2`):**
  1. **Continuity-Equation Mode-Collapse & Bistability under Adaptive Loss Weighting:** Flow matching requires the exact conditional expectation $u_{\text{true}}(x_t, t) = \mathbb{E}[v_t \mid x_t]$ (uniquely minimized by unweighted $L_2$). On an asymmetric bimodal conditional velocity $v_t \in \{v_1=1, v_2=0\}$ with posterior $(p_1, p_2) = (3/5, 2/5)$ ($u_{\text{true}} = 3/5$):
     - **Hard-clamped RMS normalization ($p = 1/2$, `ayf.py:106-113` on stochastic targets):** Unique exact stationary point is $u^* = v_1 - \frac{p_2}{p_1} c = 14/15$ (at $c = 1/10$), collapsing onto the majority mode with exact bias $+1/3$. *(Honest caveat: deterministic `AYFModel` teachers have zero conditional variance, so `AYF` is unbiased when the teacher is deterministic; bias activates whenever `v_t` is stochastic, e.g. `MeanFlowModel` with `use_cd=False` or stochastic teachers.)*
     - **Lorentzian $p = 1$ weighting (`poly_1.0` AND `rebalance_to_flow_matching`, `mean_flow.py:414,479`, $c = 10^{-5}$):** The stationary cubic $F(u) = p_1(u - 1)(u^2 + c) + p_2 u((u - 1)^2 + c) = 0$ is a **redescending M-estimator** with strictly nonzero gradient $F(u_{\text{true}}) = -6/125 \neq 0$ at the true velocity AND **two distinct stable local minima** trapped within $10^{-3}$ of **BOTH** modes: $u_-^* \in (0, 1/1000)$ (minority mode!) and $u_+^* \in (999/1000, 1)$ (majority mode!).
  2. **Finite-Difference JVP Strip Degradation & Silent Corner Zeroing (`mean_flow.py:271-276`, `common_loss.py:362-372`):** On the boundary strip $0 < t - r \le \varepsilon$, `is_bwd_step_valid = (t - eps > r)` fails and FD degrades from $O(\varepsilon^2)$ central to $O(\varepsilon)$ forward — exact **$151\times$ error inflation** on $u(t) = t^3$ at $t = 1/2, \varepsilon = 10^{-2}$. Worse, on the high-noise corner $t > \max\_t - \varepsilon$ and $t - r \le \varepsilon$ (witness $t = 0.995, r = 0.990, \varepsilon = 0.01$), BOTH `forward_valid` and `backward_valid` are `False`, so `span = 0` and **`factor = 0.0` silently annihilates the entire JVP** (`common_loss.py:371`).
  3. **Exact Transition Score Variance Law (`common_loss.py:120-169`):** Stochastic gradient variance scales as $W^2 v / \sigma^2$. Exact rational verification proves `x0` weighting ($W = \sigma^4 / (\alpha^2 v)$) blows up gradient variance exactly as $\sigma^6 / (\alpha^4 v) \propto 1/v$ as transition variance $v \to 0$, whereas `variance_matched` cancels $1/v$ identically to $\sigma^4 \cdot \mathrm{sig\_frac} / \alpha^4$.

---

## 3. Cross-Repo Collision Map & Phase-2 Pure-`Init` Lean `4.37.1` Blueprint

| Pillar | Internal Repo Collision | Exact Mathematical Connection | Proposed Phase-2 Pure-`Init` Lean `4.37.1` Study Target |
| :--- | :--- | :--- | :--- |
| **P1 (`GatedDeltaNet-2`)** | `Moissanite-Labs/weft-loom#105` & `Foundation-0/math0#666` | Direct non-normal + heterogeneous-decay generalization of scalar GDN contractivity (`weft-loom#105` scalar gate → channel-wise Sylvester–Schur theorem + 2-step $\rho > 1$ blowup) | `Moissanite-Labs/weft-loom` (new study `studies/gdn2-nonnormal-hetero-contractivity/`) |
| **P2 (`Emerging-Optimizers`)** | `Foundation-0/math0#666,#677` & `Moissanite-Labs/kernels#133` | Exact polynomial fixed-point & sign-inversion algebra (`aol` $p_0(1)<0$ & cyclic flip), unique $\gamma=1/8$ skew-expansive matrix ring identity over commutative rings, exact Cayley orthogonality | `Foundation-0/math0` (`studies/muon-procrustes-skew-cayley/`) or `Moissanite-Labs/kernels` |
| **P3 (`avgflow`)** | `Moissanite-Labs/diffusion#12` & `Foundation-0/math0#673/#675` | Exact quaternion $\mathrm{conv}(SO(3))$ tetrahedron facet ($1 - 4q_3^2 \le 1$), formal power-series Bessel antiderivatives, discrete trapezoid $O(\sqrt{c}/N)$ chirality breach vs $x=u^2$ invariance | `Moissanite-Labs/diffusion` (`verifiers/so3_matrix_fisher_chirality/`) |
| **P4 (`Model-Optimizer`)** | `Moissanite-Labs/kernels#133` | Exact finite-lattice FP4/FP8 divisibility theorems (`7 \nmid 2^r` `four_over_six` break, 17-octave E4M3FN window, `6/8` closure, `1/5` vs `1/17` block-max error) | `Moissanite-Labs/kernels` (`verifiers/nvfp4_mxfp4_lattice/`) |
| **P5 (`FastGen`)** | `Moissanite-Labs/diffusion#12` | Exact non-$L_2$ flow-matching M-estimator bias/bistability (cubic sign-change theorem), FD JVP strip/corner obstruction, exact `1/v` transition variance cancellation | `Moissanite-Labs/diffusion` (paired with P3 or dedicated `verifiers/meanflow_m_estimator_jvp/`) |

---

## 4. Verdict

- **`ESCALATE_TO_PROVER` (Internal Repos ONLY — Phase-2 Pure-`Init` Lean `4.37.1`):** All five `N2` pillars are algebraically clean, finite-ring / formal-power-series / rational-inequality formalizable with zero Mathlib dependencies across `Moissanite-Labs/weft-loom` (P1), `Foundation-0/math0` (P2), `Moissanite-Labs/diffusion` (P3 + P5), and `Moissanite-Labs/kernels` (P4). Top two flagship Phase-2 candidates: **P1 (`GatedDeltaNet-2` exact heterogeneous Sylvester–Schur law + 2-step blowup)** + **P2 (`Muon("aol")` default global sign-inversion + unique $\gamma=1/8$ 5th-order skew-expansive theorem)** + **P3 (`avgflow` closed-form Bessel $g_1(c) < 1/3$ + $\mathrm{conv}(SO(3))$ chirality breach)**.
- **`HOLD_NO_PR` (Strict `SOP-23` Upstream Wall):** `NVlabs/GatedDeltaNet-2`, `NVlabs/FastGen`, `nvidia-nemo/Emerging-Optimizers`, `nvidia-bionemo/avgflow`, `NVIDIA/Model-Optimizer` — **ZERO** external PRs, issues, forks, or writes.
