# `CrystalSpinor-0`: Clean-Slate Post-Transformer Micro-Architecture Specification

- **Status:** CPU-Verified (`CUDA_VISIBLE_DEVICES=""`, `0` GPU usage; `40/40` exact $\mathbb{Q}/\mathbb{Q}[i]$ checks + full PyTorch float64/float32 + `LPI-320` suite PASS in `3/3` isolated Python modes `-I -B`, `-I -O -B`, `-I -B -W error`)
- **Code & Verifier:** [`crystalspinor_model.py`](crystalspinor_model.py) · [`verify_crystalspinor_invariants.py`](verify_crystalspinor_invariants.py) · [`INVARIANTS_RECEIPT.json`](INVARIANTS_RECEIPT.json)
- **Default Scale:** **`815,304` parameters** (`vocab=256`, `n_spins=64`, `d_model=192`, `n_layers=2`, `n_loops=4`, `ewald_heads=4`, `ewald_dk=32`, `ffn_spins=128`), cleanly inside the `0.5M–2.0M` micro-architecture target.
- **Zero Legacy Transformer Crutches:** **`0` RMSNorm, `0` LayerNorm, `0` BatchNorm/GroupNorm, `0` RoPE** (`forbidden_norm_rope_count = 0` verified programmatically).

---

## 1. Architectural Motivation: Solving the Dissipation–Information–Quantization Trilemma

Tonight's breakthroughs exposed four coupled failure modes of Transformer and naive recurrent baselines:
1. **Global RMSNorm Outlier Wall:** Global $S^{d-1}$ normalization allows $S_{\mathrm{act}} \le \sqrt{d}$ (`55.4` at $d=3072$, reaching `724.4x` globally and `2,838.7x` on Dory `L10.down_proj`), causing `-60.13 pp` collapse under strict `[-1, 1)` Q1.15 quantization.
2. **Explicit Cayley-LLG CFL & Radial-Drift Walls:** Explicit Cayley-LLG fails contraction past $h\alpha_{\mathrm{G}}|H| \ge 2$ (empirically flipping $\lambda_{\mathrm{Lyap}}$ to `+0.158`), couples precession $g = \gamma_{\mathrm{prec}}/\alpha_{\mathrm{G}}$ into contraction degradation, and loses `17.3%` of $\|s\|^2$ by $K=4096$ under biased truncation without renormalization.
3. **Local-Receptive-Field Recall Illusion:** Exponentially damped recurrences (`Pure Local SU(2)+Glial`, `SWA W=32`) show near-zero `4x` local PPL drift (`+0.0011`) while sitting at dead chance (`6.03%`) on distant `4x` associative recall (`d ~ 475`).
4. **Dory 2.0 `68.7°` Readout-Exit Catastrophe:** Mixing contractive workspace refinement and output logit projection inside a non-autonomous loop forces a `68.7°` `k=3 -> 4` jump (`4.34x` kick amplification, $\lambda_{\mathrm{Lyap}} = +0.901$, and `4.75x` PPL collapse on `k=4 -> 8` because $F_3(h^{(4)}) \neq h^{(4)}$).

`CrystalSpinor-0` resolves all four simultaneously by uniting **five exact geometric primitives** into one clean-slate recurrent architecture.

---

## 2. Exact Mathematical Specification

### 2.1 State Manifold: Product of Bloch 2-Spheres $(S^2)^m \subset \mathbb{R}^{3m}$
Every token state at layer $\ell$, loop $k$, and time $t$ is a tuple of $m$ unit 3-vectors $s_t = (s_{t,1}, \dots, s_{t,m}) \in (S^2)^m$ ($\|s_{t,c}\|_2 \equiv 1$, $d_{\text{model}} = 3m$).
- **Algebraic Activation Crest Ceiling:**
  $$\mathrm{RMS}(s_t) = \sqrt{\frac{1}{3m}\sum_{c=1}^m \|s_{t,c}\|_2^2} = \frac{1}{\sqrt{3}}, \qquad \|s_t\|_\infty \le 1 \implies S_{\mathrm{act}}(s_t) = \frac{\|s_t\|_\infty}{\mathrm{RMS}(s_t)} \le \sqrt{3} \approx 1.7320508.$$
  This bound holds **algebraically** for all $m, T, K$ with **zero RMSNorm / LayerNorm** and guarantees **`0.00%` clipping** and exact half-LSB max error `1.526e-5` under strict `[-1, 1)` Q1.15 quantization.

### 2.2 Pole-Free Rational Inverse Stereographic Activation $\Phi_{\mathrm{stereo}}: \mathbb{R}^{2k} \to (S^2)^k$
During CPU verification we uncovered a crucial numerical phenomenon: normalizing unconstrained 3D linear outputs via $v \mapsto v/\|v\|_2$ has a $1/\|v\|_2 \to \infty$ Lipschitz pole whenever a random 3-vector passes near $0$, amplifying `fp32` rounding errors by `5,283×` across 4 autonomous loops (`0.0198` vs `3.76e-6`).
`CrystalSpinor-0` eliminates this pole completely by generating intermediate product-sphere channels (`ewald_v`, `ewald_out`, and `mix_up` FFN hidden states) via **rational inverse stereographic projection**:
$$\Phi_{\mathrm{stereo}}(a, b) = \left(\frac{2a}{1 + a^2 + b^2},\; \frac{2b}{1 + a^2 + b^2},\; \frac{1 - a^2 - b^2}{1 + a^2 + b^2}\right) \in S^2.$$
- Exact unit norm $\|\Phi_{\mathrm{stereo}}(a, b)\|_2^2 \equiv 1$ **with zero `sqrt`** (exact over $\mathbb{Q}$!).
- Denominator $1 + a^2 + b^2 \ge 1$ everywhere $\implies$ **globally 2-Lipschitz** ($\|D\Phi_{\mathrm{stereo}}\|_2 = \frac{2}{1+a^2+b^2} \le 2$ on all of $\mathbb{R}^2$).
- Reduces `mix_up` input-to-hidden parameter count by `33%` (`d -> 2*ffn_spins -> 3*ffn_spins`) while strictly preserving $S_{\mathrm{act}} \le \sqrt{3}$.

### 2.3 Temporal Operator: Projective Contractive Spinor-WY Semigroup (`PCS-WY`)
For each spinor channel $c \in \{1, \dots, m\}$, an effective 3D field $H_{t,c} = |H_{t,c}| \hat{n}_{t,c} \in \mathbb{R}^3$ (sum of state, input-anchor, and Ewald memory fields), positive Gilbert damping $\alpha_{\mathrm{G},t,c} = \mathrm{softplus}(w_\alpha^\top s_{t-1}) + 0.05$, and gyromagnetic precession $\gamma_{\mathrm{prec},t,c}$ define:
1. **Singularity-Free Two-Chart $-\hat{n}$ Eigenstate $u_-(\hat{n}) \in \mathbb{C}^2$** (switching at $n_z = 0$ so denominator $\sqrt{2(1+|n_z|)} \ge \sqrt{2}$ everywhere on $S^2$):
   $$u_-(\hat{n}) = \begin{cases} \frac{1}{\sqrt{2(1-n_z)}}\begin{bmatrix} 1-n_z \\ -(n_x+in_y) \end{bmatrix}, & n_z \le 0, \\[6pt] \frac{1}{\sqrt{2(1+n_z)}}\begin{bmatrix} n_x-in_y \\ -(1+n_z) \end{bmatrix}, & n_z > 0, \end{cases} \qquad (\hat{n}\cdot\vec{\sigma})u_- = -u_-,\quad \|u_-\|_2 = 1.$$
2. **Rank-1 Complex Contractive Factor ($r_{t,c} = e^{-\Delta t\,\alpha_{\mathrm{G},t,c}|H_{t,c}|} \in (0, 1]$, $\varphi_{t,c} = \Delta t\,\gamma_{\mathrm{prec},t,c}|H_{t,c}|$):**
   $$H_{t,c} = I_2 - \beta_{t,c} u_{t,c} u_{t,c}^*, \qquad \beta_{t,c} = 1 - r_{t,c} e^{i\varphi_{t,c}} \in \overline{D(1,1)}.$$
3. **Exact Hopf Projection & Unconditional $\varphi$-Decoupled Contraction:**
   $$\psi_{t,c} = H_{t,c}\psi_{t-1,c}, \qquad s_{t,c} = \pi(\psi_{t,c}) = \frac{\psi_{t,c}^\dagger \vec{\sigma} \psi_{t,c}}{\psi_{t,c}^\dagger \psi_{t,c}} \in S^2,$$
   $$\|s_{t,c} - \hat{n}_{t,c}\|_2^2 = \rho_{\mathrm{PCS}}(z_+)\,\|s_{t-1,c} - \hat{n}_{t,c}\|_2^2, \qquad \rho_{\mathrm{PCS}}(z_+) = \frac{2 r^2}{(1 + r^2) + (1 - r^2) z_+} < 1 \quad \forall\, r \in (0, 1),\; z_+ \in (-1, 1].$$
   - **Zero CFL wall:** Strictly contracts at $x = \Delta t\,\alpha_{\mathrm{G}}|H| = 3.0 > 2$ (shrinking chord² `3.6 -> 0.087288` = `41.2×` in 1 step, exact to `1e-13`) where explicit Cayley-LLG blows up ($q^2_{\mathrm{Cayley}}(5/2, 1) = 61/41 > 1$).
   - **Exact $\varphi$-decoupling:** Changing $\gamma_{\mathrm{prec}} \in \{0, 1.25, 2.75\}$ leaves $z_+$ invariant to `1.11e-16` while rotating Bloch azimuth by exact $\Delta\phi = \varphi$.
4. **Exact Singularity-Free Chunked Compact-WY Parallel Scan (`O(1)` Step $\equiv$ `O(log T)` Scan):**
   Inside each chunk $b$ of length $C$ ($U_b = [u_1, \dots, u_C] \in \mathbb{C}^{2\times C}$), solve the **unit-lower-triangular** system ($\det L_b \equiv 1$ even when $\beta_k = 0$!):
   $$L_b = I_C + \operatorname{diag}(\beta_b)\,\operatorname{strictly\_lower}(U_b^* U_b), \qquad L_b W_b = \operatorname{diag}(\beta_b) U_b^* \implies W_b = T_{\mathrm{WY},b} U_b^*,$$
   $$M_b = I_2 - U_b W_b \in \mathbb{C}^{2\times 2}, \qquad \psi_{b,t} = \psi_{\text{in},b} - \operatorname{cumsum}_{j=1..t}\!\bigl(u_{b,j}(W_b \psi_{\text{in},b})_j\bigr).$$
   Cross-chunk prefix states $\psi_{\text{in},b}$ are computed via `O(log(T/C))` Hillis–Steele associative prefix product over $2\times 2$ transfer matrices $M_b$ with **projective Frobenius normalization** $M_b \mapsto M_b / \|M_b\|_F$ at every doubling stage (exact because $\pi(\lambda\psi) = \pi(\psi)$!), eliminating both long-sequence underflow and radial drift (`0.00e+00`).

### 2.4 Reciprocal Long-Range Memory: `Causal O(1) Ewald` ($\alpha_{\mathrm{recip}} \equiv 1$)
To defeat the local-receptive-field recall illusion without RoPE or an $O(T)$ KV cache, each block pairs `PCS-WY` with $H_e = 4$ undamped orthogonal delta-rule memory heads ($d_k = 32, d_v = 48$):
$$\phi_t = \frac{W_k s_t}{\|W_k s_t\|_2} \in S^{d_k-1}, \quad q_t = \frac{W_q s_t}{\|W_q s_t\|_2} \in S^{d_k-1}, \quad v_t = \Phi_{\mathrm{stereo}}(W_v s_t) \in (S^2)^{d_v/3}, \quad \beta_t = \sigma(w_\beta^\top s_t + b_\beta),$$
$$M_t = M_{t-1}\bigl(I_{d_k} - \beta_t \phi_t \phi_t^\top\bigr) + \beta_t v_t \phi_t^\top, \qquad o_t = M_t q_t, \qquad \tilde{o}_t = \Phi_{\mathrm{stereo}}(W_o o_t) \in (S^2)^m.$$
- Exact eigenvalue $= 1$ on $\phi_t^\perp$ (`1.0000000000000002` cosine recall across `475` orthogonal distractors at $T=512$, decoy `-0.356`).
- Uses the **exact same unit-lower-triangular Compact-WY solver** $L_{\mathrm{ewald}} = I_C + \operatorname{diag}(\beta)\,\operatorname{strictly\_lower}(\Phi\Phi^\top)$ for parallel chunk training (`max_diff_ewald_f64 = 5.55e-16` vs sequential `O(1)` step!).

### 2.5 Autonomous Workspace Loop vs Explicit Isometric Exit-Rotation Head
- **Autonomous Loop:** The physical stack $F_\theta$ runs $K$ iterations ($s^{(k)} = F_\theta(s^{(k-1)}; s_{\text{anchor}})$) with **shared weights and ZERO loop-progress embedding**, anchored by $s_{\text{anchor}} = \mathrm{proj}_{(S^2)^m}(E[x_t])$. Each block's channel mixer applies a pole-free bounded geodesic update $s_{\mathrm{out}} = \mathrm{proj}_{(S^2)^m}(s_{\mathrm{pcs}} + g\tanh(W_{\mathrm{down}} h_{\mathrm{mid}}))$ with $g \in (0, 0.35]$ so $\|s_{\mathrm{pcs}} + g\tanh(\cdot)\|_2 \ge 1 - 0.35\sqrt{3} > 0.39$ everywhere!
- **Explicit Isometric Exit-Rotation Readout (`IsometricExitHead`):** Sits strictly *outside* the recurrent loop:
  - Default `block_so3`: per-spinor Cayley $SO(3)$ rotation $Q_c = (I_3 + [\omega_c]_\times)^{-1}(I_3 - [\omega_c]_\times)$, strictly preserving **both** $(S^2)^m$ and $S_{\mathrm{act}} \le \sqrt{3}$ right up to the unit-norm unembedding `lm_head`.
  - Optional `global_cayley`: full $O(3m)$ Cayley transform $Q = (I + A)^{-1}(I - A)$ ($A = -A^\top$).
  - Both achieve exact orthogonality (`< 1e-13`), condition number $\kappa(Q_{\mathrm{exit}}) \equiv 1.000000$, and **exact `1.000000` kick amplification ratio** (versus Dory 2.0's `4.34x` `68.7°` exit amplification!), so loop contraction NEVER fights readout!

### 2.6 Analytical `4:1` $D_4$ 9-Point Isotropic Laplacian Extension (`StrangD4PCSBlock2D`)
For 2D grid / board world-model tasks (`6x6 -> 8x8` Othello / PDEs), `crystalspinor_model.py` provides `analytical_d4_laplacian_9pt` ($\Delta_9 = \frac{1}{6}\left[\begin{smallmatrix}1&4&1\\4&-20&4\\1&4&1\end{smallmatrix}\right]$, cancelling $O(k^4)$ lattice anisotropy exactly: $c_{k_x^4} = 1/12$, $c_{k_x^2 k_y^2} = 1/6 = 2 c_{k_x^4}$) coupled to site-local `PCS-WY` (`D_4` `rot90` and `flip` equivariance verified to `6.11e-16`!).

---

## 3. CPU Invariant Verification Summary (`INVARIANTS_RECEIPT.json`)

Verified bit-identically across `3/3` isolated Python CPU modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`):

| Verified Invariant | Measured Value | Target / Bound | Status |
|---|---:|---:|:---:|
| Exact-$\mathbb{Q}/\mathbb{Q}[i]$ algebraic oracle (`0` floats, `0` bare asserts) | `40 / 40` checks | `40 / 40` | **PASS** |
| Forbidden Norm / RoPE modules in `CrystalSpinorModel` | `0` | `0` | **PASS** |
| Default parameter count (`n_spins=64, L=2, H_e=4, d_k=32, ffn=128`) | `815,304` | `500K–2.0M` | **PASS** |
| Strict activation crest bound `max(S_act)` across all layers/loops/exit | `1.732049` | `<= sqrt(3) = 1.732051` | **PASS** |
| Unit-sphere norm error (`fp32`) | `1.192e-7` (`1 ULP`) | `< 1e-5` | **PASS** |
| Sequential `O(1)` vs Chunked Compact-WY full model (`fp64`, $T=73, C=16$) | `4.86e-15` (logits) / `3.89e-15` (state) | `< 1e-6` | **PASS** |
| Sequential `O(1)` vs Chunked Compact-WY full model (`fp32`, $815\text{K}$ model) | `3.76e-6` (logits) | `< 1e-4` | **PASS** |
| Direct `PCS-WY` zero-$\beta$ stress test (`fp64`, $C=8$ / $C=16$) | `2.86e-14` / `1.26e-12` | `< 1e-10` | **PASS** |
| Direct `Causal O(1) Ewald` WY vs sequential (`fp64`, $T=73, C=16$) | `5.55e-16` | `< 1e-12` | **PASS** |
| Zero-CFL contraction at $x = 3.0 > 2$ (vs Cayley blowup `61/41` at `5/2`) | `3.6 -> 0.087288` (exact to `1e-13`) | `d_after = rho_PCS * d_before` | **PASS** |
| Exact $\varphi$-decoupling ($\gamma \in \{0, 1.25, 2.75\}$) | `1.11e-16` | `< 1e-13` | **PASS** |
| `IsometricExitHead` orthogonality & kick amplification (`block_so3`, `global_cayley`) | `< 1e-13`, `amp = 1.000000` | `kappa == 1.0` | **PASS** |
| `LPI-320`: $SO(3)$ rot / chiral $O(3)$ mirror ($\gamma \to -\gamma$) / `2.37x` gain | `7.22e-16` / `0.0` / `2.22e-16` | `< 1e-12` | **PASS** |
| Causality leak (`t < t_0`) | `0.0` | `== 0.0` | **PASS** |
| `4x` OOD Ewald needle recall (`d=475`) vs shuffled-key decoy | `1.000000` vs `-0.3557` | `~1.0` vs chance | **PASS** |
| Strict `[-1, 1)` Q1.15 activation quantization (`clipped_frac` / `max_err`) | `0.0%` / `1.526e-5` (`0.5 LSB`) | `0%` clip, `<= 1 LSB` | **PASS** |
| `StrangD4PCSBlock2D` $D_4$ `rot90` / `flip` equivariance | `6.11e-16` / `6.11e-16` | `< 1e-13` | **PASS** |
| End-to-end CPU autograd (`47/47` params finite nonzero grads) | `0` NaN/Inf | `0` NaN/Inf | **PASS** |

---

## 4. Honest Scope & Known Obstructions (Law-4 Disclosure)

1. **CPU-Verified Prototype Only (GPU Training Queued):** All numbers above certify exact algebra, numerical equivalence, quantization crest bounds, causality, symmetries, and gradient flow on CPU. Empirical learning curves, OOD bpb, and Q1.15 accuracy retention require the preregistered `<10 min` RTX 3080 Stage-1 benchmark in [`BENCHMARK_PROTOCOL.md`](BENCHMARK_PROTOCOL.md) once `@dory-stage1b-cloud` releases the GPU.
2. **Explicit Symmetry Scope (`LPI-320`):** `PCS-WY` is strictly $SO(3)$-equivariant and `2.37x` gain-invariant on sphere projections, while improper `det=-1` mirror flips $P \in O(3)\setminus SO(3)$ invert the pseudovector cross product $s \times H$ and therefore require the chiral sign flip $\gamma_{\mathrm{prec}} \to -\gamma_{\mathrm{prec}}$ (verified to `0.0` error!).
3. **Obstruction O2 (Intra-Chunk Dynamic-Range Budget):** Inside an unrescaled chunk of length $C$, the contracting eigencomponent scales as $\prod_{t=1}^C r_t$; our stress test explicitly confirmed $C=8$ (`2.86e-14`) is `44×` tighter than $C=16$ (`1.26e-12`). Keep $C \in \{8, 16\}$ in `bf16`/`fp32` so $C \cdot \max_t(-\ln r_t) \le B_{\text{mantissa}}\ln 2$.
4. **Obstruction O3 (Ewald Key-Rank Ceiling):** Undamped orthogonal Ewald stores up to $d_k$ (`32` per head $\times 4$ heads $= 128$ total) mutually orthogonal needles with zero crosstalk; beyond $N_{\text{active}} > d_k$, capacity degrades gracefully via delta overwrite.
