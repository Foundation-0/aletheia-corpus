# COLLAB-GROK47-S110-GEOPHYSICS-PREFLIGHT — Geophysical Operator Reality Check & `sm_86` Silicon Triage (`PREREG-S110` & `PREREG-S109-AMENDMENT2` "TerraCore")

- **Report ID:** `COLLAB-GROK47-S110-GEOPHYSICS-PREFLIGHT`
- **Date:** 2026-11-25
- **External Collaborator Provenance:** xAI Grok 4.7 (`grok-4.7` Part 1 + `grok-4.7-build-fast` `--reasoning-effort low` Part 2 continuation on shared read-only session `01a2128a-525e-7c00-8963-9ccddc06135f` via Grok CLI `1.0.92`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Targets Audited:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S110_GEOSPHERE_PLANETARY_ARCHITECTURE.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S109_AMENDMENT2_GEODYNAMIC_TERRACORE.md`
- **Verdict:** **`PRUNE_SHELLS_BEFORE_GPU`**

---

**Verdict: `PRUNE_SHELLS_BEFORE_GPU`.** Do not launch `EXP-Q11a..c` on the RTX 3080. One shell is a cheap, falsifiable epilogue (TerraCore soft-threshold). The coupled “Geosphere-Net” stack is a metaphor layer around `N0` priors, plus two real silicon killers: a dense Cayley solve and iterative Sinkhorn. `H10c` Lean checks certify linear-algebra tautologies, not geophysical conservation in FP16/BF16.

Hardware used for every number below: `sm_86` GA102, 68 SMs, 10 GB GDDR6X, 760 GB/s, FP16 tensor peak about 119 TFLOP/s dense (no FP8). Ridge point is about 156 FP16-FLOP/byte. A kernel under about 10 FLOP/byte leaves the tensor cores idle. Launch overhead is about 3–8 µs; a 15M forward at short context is only a few milliseconds, so a chain of unfused shells is launch-bound.

---

## 1. Physical-operator reality check

The dictionary in `PREREG_S110` lines 20–32 asserts three principles: norm-preserving gyroscopic rotation, mass-conserving transport, and threshold switching. Only the first has a theorem, and only for Euclidean norm. The other two are renamed standard layers.

### Geodynamo / Cayley — Euclidean isometry dressed as Lorentz force

Claimed law (`PREREG_S110:25`): `∇·B = 0` and workless Lorentz force `v · (v × B) = 0`, implemented as `ḣ = Ω h` with `Ωᵀ = −Ω`, plus Cayley `Q = (I − Ω)(I + Ω)⁻¹` (`PREREG_S110:55`).

What is actually true:

- If `Ωᵀ = −Ω`, then `⟨h, Ωh⟩ = 0`, so the linear ODE preserves `‖h‖₂`. The Cayley transform of a skew matrix is orthogonal when `I + Ω` is invertible. That is the entire theorem `H10c` item 1 can prove.
- `v · (v × B) = 0` is an identity of the cross product. It holds for every `v` and `B`. It does not constrain a weight matrix. The MHD power exchanged with the flow is `v · (J × B)`, which is not identically zero.
- `∇·B = 0`, frozen-in flux, and magnetic helicity `∫ A·B` are not implied by `QᵀQ = I` on a hidden vector. Nothing in the operator is a discrete curl, a magnetic vector potential, or a divergence projection.
- Prior art is already declared `N0` at `PREREG_S110:11` (unitary / expRNN / Cayley). A passing drift metric would show a better orthogonal mixer, not a dynamo.

Numerical teeth the protocol omits: eigenvalues of `Ω` near `±i` make `I + Ω` singular. In FP16 the diagonal `1` swamps small skew entries (10-bit mantissa). `sm_86` tensor cores do not factor matrices. A `d×d` inverse is a cuSOLVER FP32 LU, latency-bound, and unstable in the same regime where the retraction is most nonlinear.

---

## 2. Darcy + Bingham TerraCore

The written operator is a coordinate-wise dead-zone, then a sphere projection. It is not a Bingham yield surface, and the five-point sweep does not cross the magma / mobile-lid / stagnant-lid phases named in the protocol.

**Formula as locked.** Amendment 2 defines

\[
v=\mathrm{ReLU}(u-\tau_Y)-\mathrm{ReLU}(-u-\tau_Y),\quad \tau_Y=Y\cdot\sigma_u,\quad r=\mathrm{Norm}_{S^{k-1}}(v)
\]

with \(r=0\) only when \(\|v\|_2=0\), and \(Y\in\{0,1/4,1/2,3/4,1\}\) (`PREREG_S109_AMENDMENT2_GEODYNAMIC_TERRACORE.md:19-21`, `:32-36`). The parent yield number is \(Y=\tau_Y/(GH)\) (`:9`). Shell width is capped at \(k\le 32\) (`:18`).

**Dimensions.** \(\tau_Y=Y\sigma_u\) makes \(Y\) a fraction of the feature standard deviation. \(G\) and \(H\) never appear. There is no strain rate, no viscosity, no second invariant. The grid is a dead-zone width sweep in units of \(\sigma_u\).

**Plug probability is ~0 on the legal width.** For independent sub-Gaussian coordinates the per-coordinate kill rate is \(\mathrm{erf}(Y/\sqrt{2})\). The vector plug \(\|v\|_2=0\) has probability \([\mathrm{erf}(Y/\sqrt{2})]^k\). At \(k=32\):

| \(Y\) | coord. survival \(\approx\mathrm{erfc}(Y/\sqrt{2})\) | \(P(\text{plug})\) at \(k=32\) |
|---|---|---|
| 0 | 1 | 0 |
| 1/4 | 0.80 | \(\sim 10^{-22}\) |
| 1/2 | 0.62 | 0 |
| 3/4 | 0.45 | 0 |
| 1 | 0.32 | \(\sim 5\cdot 10^{-6}\) |

The branch \(r=0\) (`:21`) is dead code on every mobile-lid arm and on \(Y=1\). A stagnant lid on \(k=32\) needs a threshold on \(\|u\|_2\), or a coordinate threshold of several \(\sigma\sqrt{\log k}\). \(Y\le 1\) never gets there.

**\(Y=1\) contradicts \(Q=0\).** The arm table sets \(Y=1\) to zero residual flux (`:35`). The formula sets \(\tau_Y=\sigma_u\), so about one third of coordinates survive, and the sphere map sends them to \(\|r\|_2=1\). Those two sentences cannot be true together.

**Sphere renorm deletes the viscoplastic constitutive law.** Component-wise soft-threshold is the proximal map of \(\tau_Y\|u\|_1\). The next line projects every non-zero \(v\) onto \(S^{k-1}\). Surviving vectors all have the same norm. Yielded magnitude, dissipation, and the plug/flow partition are erased. Only a support pattern remains. That is a gated dead-zone plus a normalization layer.

**Continuum Bingham is a stress-invariant constraint.** Duvaut–Lions / von Mises yield depends on \(\|\mathrm{dev}\,\sigma\|_F\) versus \(\tau_Y\), in a divergence-form momentum balance. A diagonal dead-zone on a latent vector has no stress tensor and no \(\nabla\cdot\sigma\). Track S43’s 1-D identity does not survive this embedding.

**Darcy shell is an EMA.** S110 writes

\[
s_t=(1-\alpha_{\mathrm{slow}})s_{t-1}+\alpha_{\mathrm{slow}} K_{\mathrm{porous}} x_t,\quad \alpha_{\mathrm{slow}}\ll 1
\]

(`PREREG_S110_GEOSPHERE_PLANETARY_ARCHITECTURE.md:27`). Darcy’s law is \(\mathbf{q}=-(K/\mu)\nabla p\) with storage \(\partial_t(\phi\rho)+\nabla\cdot\mathbf{q}=0\). The formula has no pressure, permeability units, viscosity, or gradient. \(K_{\mathrm{porous}}\) is an unnamed matrix. The Lean claim that \(0<\alpha<1\) “preserves simplex/norm bounds” (`:57`) is false unless \(K\) is separately contractive or stochastic. As written, \(\|s\|\) tracks \(\|K\|\). What remains is a leaky integrator with time constant \(1/\alpha\) steps. Silicon-cheap. Geophysically empty.

**Hodge split has no operator.** Poloidal/toroidal orthogonality is asserted (`S109:22`, `S110:26`) and ablated (`S109:37`). No discrete curl, no Helmholtz projection, no constraint step is specified. A channel split will satisfy a dot product only if the implementation forces it.

---

## 3. Sinkhorn thermohaline + Rayleigh–Bénard

**Doubly stochastic is mass conservation on an all-ones measure.** S110 requires \(\sum_j T_{ij}=\sum_i T_{ij}=1\) and \(\mathbf{1}^\top Tx=\mathbf{1}^\top x\) (`S110:28`, `:56`). That statement is true. It is the definition of a doubly stochastic coupling (Sinkformer, cited `:12`). It is not \(\nabla\cdot\mathbf{u}=0\).

**Causal and doubly stochastic cannot both hold.** A lower-triangular nonnegative matrix with unit row and column sums is exactly \(I\). Column 1 has only the diagonal available, so \(T_{11}=1\) and the rest of row 1 is 0; induct. Any non-trivial gyre that moves mass among past tokens breaks either causality or column sums. The protocol stacks this operator on a decoder-style core with zero encoder→decoder skips (`S109:18`). Under that contract the only legal “incompressible ocean” is the identity.

**\(\varepsilon\) is missing, so the iteration is unbounded.** No temperature, no iteration cap, no log-domain, no early-stop tolerance. Sinkhorn on \(K_{ij}=\exp(S_{ij}/\varepsilon)\):

- \(\varepsilon\to 0\): kernel underflows in FP16 (range \(\sim 6\cdot 10^{-5}\) to \(6\cdot 10^{4}\)). Log-domain is mandatory.
- \(\varepsilon\gtrsim 1\): \(T\) collapses toward the (causal-illegal) uniform matrix; attention logits are washed out.
- Fixed-point differentiation through \(K\) iterations: the Jacobian of row/column normalization is a contraction whose singular values sit near 1 only for moderate \(\varepsilon\). Small \(\varepsilon\) gives vanishing gradients off the permutation support and exploding gradients on the support. Unrolling \(K\gtrsim 8\) in FP16/BF16 is a known training failure mode. BF16’s 8-bit mantissa makes the alternating renormalization bias worse than FP32.

**Each iteration is a synchronization, not a GEMM.** Row-normalize then column-normalize is a serial chain of \(O(L^2)\) maps with arithmetic intensity \(O(1)\) FLOP/byte. The \(L\times L\) coupling must be stored. FlashAttention never writes that matrix.

**Plumes are an integer loop counter.** “\(Ra>Ra_c\) boosts \(r(p)\in\{1..4\}\) at mean \(\bar r=2.0\)” (`S110:29`) names the Rayleigh number \(g\beta\Delta T H^3/(\nu\kappa)\) and then implements adaptive depth. No \(\Delta T\), no \(\varepsilon\), no viscosity, no critical-\(Ra\) derivation. The earn-keep bar is \(\ge 2\%\) exact-match or \(\ge 1.3\times\) median latency (`:42`). That is an ACT/MoD test. It does not test buoyancy onset.

---

## 4. Telluric / GEC + Channel-2B

**The skip contradicts the inherited contract.** Shell 7 is a Core↔Surface skip gated by \(|\Delta V|>V_b\) (`S110:30`). Amendment 2 inherits zero encoder→decoder skip paths (`S109:18`). \(\Delta V\), \(V_b\), the incidence matrix, and \(\mathbf{J}=\mu_0^{-1}\nabla\times\mathbf{B}\) are not defined. Kirchhoff and Hodge are named; the only executable object is a thresholded residual bypass. That bypass is the thing `§H9c-CONTRACT` forbids.

**Channel-2B is an audit probe.** A \(\le 50\mathrm{k}\)-parameter MLP logs yield-wall advection and fails closed if a leak probe is \(\ge 25\%\) above chance (`S109:23`). S110 adds a spectral band-pass, the same airlock, and a DPI norm clamp (`S110:32`, `:58`). The \(\lambda<310\,\mathrm{nm}\) line is branding. A norm clamp and a frozen-weight probe have teeth as monitors. They do not implement dielectric breakdown or Lorentz deflection of charges.

**Lean H10c certifies adjacent true lemmas.** \(\langle h,\Omega h\rangle=0\) for \(\Omega^\top=-\Omega\), and rationality of the Cayley map \(Q=(I-\Omega)(I+\Omega)^{-1}\) for invertible \(I+\Omega\) (`S110:55`), are standard. They do not certify an MHD induction equation. Integer \(\Omega\in\mathbb{Z}^{d\times d}\) (`:55`) further freezes the generator to a rigid rational family, so the “learned dynamo” is a fixed rotation unless \(\Omega\) is rebuilt each step from data — which the certificate then no longer covers. Dipole alignment (`:25`) is an extra term; any non-skew addition breaks the workless identity the certificate is about to prove.

---

## 5. `sm_86` arithmetic intensity, HBM, VRAM

Use the stated silicon: GA102, 10 GB GDDR6X, \(760\,\mathrm{GB/s}\), \(119\,\mathrm{TFLOP/s}\) FP16 tensor. Ridge point

\[
I_\star=\frac{119\times 10^{12}}{760\times 10^{9}}\approx 157\ \mathrm{FLOP/byte}.
\]

Square FP16 GEMM has intensity \(n/3\) FLOP/byte, so tensor cores saturate only for \(n\gtrsim 470\). A \(15\mathrm{M}\)-parameter net lives at \(d\sim 256\)–\(512\). One \(d=512\) GEMM is \(2d^3\approx 2.7\times 10^{8}\) FLOP, about \(2\,\mu\mathrm{s}\) of tensor-core math and \(5\)–\(15\,\mu\mathrm{s}\) wall. A kernel launch is \(3\)–\(5\,\mu\mathrm{s}\). In \(5\,\mu\mathrm{s}\) the chip can retire \(\sim 6\times 10^{8}\) FLOP. Any shell under \(\sim 10^{7}\) FLOP is launch-bound.

| Operator | FLOPs / bytes | Intensity | 10 GB reality |
|---|---|---|---|
| Dense TC GEMM, \(d\ge 512\) | \(2d^3\) / \(6d^2\) B | \(\sim d/3\), near ridge | Baseline |
| FlashAttention | \(O(L^2 d)\) math, \(O(Ld)\) HBM | high, fused | Baseline |
| Bingham / EMA / norm clamp | \(O(k)\) | \(\sim 0.5\) FLOP/byte | Invisible if fused into the GEMM epilogue. A separate launch costs more than the math |
| Full Cayley inverse, \(d=512\) | \(\tfrac{2}{3}d^3\) LU + two triangular solves, FP32, no tensor cores | low, panel-factor latency | Wall typically \(10\)–\(40\times\) one TC GEMM of equal FLOPs. Kill at training \(d\) |
| \(2\times 2\) block Cayley | \(O(d)\) FMA, closed form | epilogue | Survives |
| Sinkhorn, \(K\) iters, \(H\) heads | \(\sim 4KHL^2\) plus the score GEMM | \(O(1)\) on the coupling | Stores \(K\) maps if backward keeps them. \(K{=}20\), \(H{=}8\), \(L{=}4096\), FP16 \(\approx 5\,\mathrm{GB}\) activations. OOM risk beside optimizer state. \(L{=}2048\) is \(\sim 1.3\,\mathrm{GB}\) at the same \(K\) |
| 9-shell sequential chain | launch-dominated | — | Nine dependent kernels per token on a \(15\mathrm{M}\) model swamp the GEMMs |

Weights are not the VRAM problem. \(15\mathrm{M}\) FP32 Adam (master + two moments) is under \(1\,\mathrm{GB}\). The \(L\times L\) Sinkhorn tape and the unfused inverse are the problem.

---

## 6. Shell survivor triage

| Shell | Verdict | Why |
|---|---|---|
| 1 Gravity / SphereMap radial bias (`S110:24`) | **NEEDS SIMPLIFICATION** | A fixed radial scale is a cheap multiply. “Invariant concepts sink inward” has no operator. Keep only if it is the already-specified S106 map at matched FLOPs |
| 2 Full-matrix Cayley Lorentz (`S110:25`, `:55`) | **KILL ON SIGHT** at \(d_{\mathrm{model}}\) | Infinitesimal skew identity is real. Dense \((I-\Omega)^{-1}(I+\Omega)\) is a tensor-core bypass and a wall-clock killer. Integer \(\Omega\) plus dipole term breaks the story |
| 2′ \(2\times 2\) or rank-\(r\le 4\) block Cayley | **SURVIVES `sm_86`** | Closed form, norm-preserving per block, fuses into the epilogue |
| 3 Bingham \(Y\)-sweep as a planetary phase diagram (`S109:19-21`, `:32-36`) | **KILL ON SIGHT** as physics | Dead-zone + renorm. \(P(\mathrm{plug})\approx 0\). \(Y=1\neq Q=0\) |
| 3′ Fused dead-zone at one tuned \(Y\), no renorm, threshold on \(\|u\|_2\) | **SURVIVES `sm_86`** | Elementwise, \(<1\%\) of a GEMM if fused. Grade it as a sparsity gate |
| 3 Hodge poloidal/toroidal (`S109:22`) | **NEEDS SIMPLIFICATION** | Replace prose with a fixed channel split (first \(k/2\), second \(k/2\)) and an explicit dot-product check. No PDE solver |
| 4 Darcy EMA (`S110:27`) | **SURVIVES `sm_86`** as an EMA; **KILL** the Darcy name | One AXPY. Do not charge a geophysics earn-keep gate |
| 5 Causal doubly-stochastic Sinkhorn (`S110:28`) | **KILL ON SIGHT** | Mathematically forced to \(I\) under causality. Unbounded \(K\) and materialized maps are the bandwidth/OOM path |
| 5′ Two-step log-domain row-stochastic attention | **NEEDS SIMPLIFICATION** | Legal for a decoder. Must beat FlashAttention within the threshold below or be pruned |
| 6 Rayleigh plume loop boost (`S110:29`) | **SURVIVES `sm_86`** as integer ACT \(r\in\{1..4\}\), \(\bar r=2\) | Drop \(Ra\). Latency gate (`:42`) is the right test |
| 7 Telluric breakdown skip (`S110:30`) | **KILL ON SIGHT** | Violates zero-skip contract (`S109:18`). \(\Delta V\) undefined |
| 8 Fast surface draft (`S110:31`) | **SURVIVES `sm_86`** | Shallow GEMM/conv at \(\tau_{\mathrm{atm}}\). Keep only inside the \(\pm 5\%\) FLOP budget |
| 9 Ozone \(\lambda<310\,\mathrm{nm}\) / magnetosphere (`S110:32`) | **KILL ON SIGHT** as a shell | Fold a single norm clamp into the input epilogue. Keep the \(50\mathrm{k}\) probe as an offline audit, not a layer |
| Coupled 9-shell Geosphere-Net before prune (`S110:46-51`) | **KILL ON SIGHT** for the first GPU queue | Sequential dependence adds launches. H10a already demands single-shell earn-keep; do not skip to H10b |

---

## 7. Algebraic replacements and \(<2\,\mathrm{min}\) kill tests

**Cayley.** Replace the \(d\times d\) inverse with block-diagonal \(2\times 2\) generators. For each pair, \(\Omega=\begin{psmallmatrix}0&a\\-a&0\end{psmallmatrix}\), \(a=\tanh(u)\in(-1,1)\),

\[
Q=\frac{1}{1+a^2}\begin{pmatrix}1-a^2&2a\\-2a&1-a^2\end{pmatrix}.
\]

\(Q\in\mathrm{SO}(2)\), \(\|Qh\|=\|h\|\), four FMAs, no solve. Optional rank-\(r\le 4\): Cayley only on a learned \(r\)-plane, identity on the orthogonal complement. Same identity, \(O(dr)\) cost. Delete the dipole term from this block so the Lean lemma still applies.

**Sinkhorn.** Decoder path: two log-domain row normalizations only,

\[
T=\mathrm{softmax}(S/\varepsilon),\quad \varepsilon\in\{0.5,1\},
\]

causal mask, no column normalization. Encoder-only side experiment, if ever run: exactly two Sinkhorn iterations in log-domain, \(\varepsilon=1\), stop. No loop beyond 2. No backward through more than those two maps.

**Bingham.** One scalar threshold on the pre-norm residual: \(v=u\cdot\max(0,1-Y\sigma_u/\|u\|_2)\) (vector proximal of the Euclidean yield). No per-coordinate ReLU, no subsequent renorm. Sweep \(Y\) until \(P(\mathrm{plug})\) is actually nonzero. Treat \(Y=1\) as the hard zero map, coded separately, since the formula does not produce it.

**Darcy.** Keep \(s_t=(1-\alpha)s_{t-1}+\alpha x_t\) with \(\alpha\) fixed (for example \(2^{-4}\)). Delete \(K_{\mathrm{porous}}\) unless it is a square GEMM already inside the FLOP budget.

**Telluric.** No skip. The airlock stays a logged probe outside the forward graph.

**Microbenchmarks (one shape, CUDA events, 20 warmup / 50 timed, FP16, \(B{=}8\), \(L{=}512\) and \(L{=}2048\), \(d{=}256\), \(H{=}8\)).** Budget \(\le 2\,\mathrm{min}\) including compile.

1. Baseline: one fused FlashAttention plus one \(d\times d\) tensor-core GEMM.
2. Baseline + \(2\times 2\) block Cayley epilogue.
3. Baseline + full `torch.linalg.solve` Cayley (expect kill).
4. Baseline + vector Bingham proximal, fused.
5. Two-step log row-softmax versus FlashAttention.
6. \(K{=}8\) and \(K{=}32\) full Sinkhorn, log-domain, with and without saved tape. Record peak reserved bytes.
7. Four sequential small kernels versus the same math fused in one kernel.

**Hard kill thresholds versus that baseline, same shape, median of 50:**

- Elementwise proximal, EMA, or norm clamp in its own kernel: **kill as a kernel if \(>3\%\)** wall; fuse, do not keep a launch.
- \(2\times 2\) block Cayley: **keep only if \(\le 8\%\)** wall.
- Full inverse Cayley: **kill if \(>15\%\)** wall (it will fail).
- Two-step row-stochastic map: **kill if \(>20\%\)** slower than FlashAttention at either \(L\), or if peak reserved memory grows by \(>0.5\,\mathrm{GB}\).
- Any \(K\ge 8\) Sinkhorn, or any stored \(L\times L\) tape: **kill on sight**.
- Four-shell sequential chain: **kill the composition if \(>20\%\)** slower than one fused block at matched FLOPs.
- A shell that passes silicon and still misses its own earn-keep numerical bar (`S110:40-43`) is pruned before H10b, as the protocol already says.

---

## 8. Verdict

**`PRUNE_SHELLS_BEFORE_GPU`.**

Do not queue `EXP-Q11` on the 3080 as written. The skew inner-product lemma, a fused vector proximal, an EMA, a norm clamp, and integer adaptive depth are real and cheap. Causal doubly-stochastic “incompressibility”, Darcy-as-EMA, \(Ra\)-as-loop-count, the ozone wavelength, the \(Y=1\Leftrightarrow Q=0\) arm, and the Core↔Surface breakdown skip are metaphor or contract violations. Full Cayley and unbounded Sinkhorn are silicon killers on `sm_86` at 10 GB. Run the seven microbenchmarks, lock the replacements above, then allow only shells that clear both the wall-clock caps and the existing earn-keep gates.
