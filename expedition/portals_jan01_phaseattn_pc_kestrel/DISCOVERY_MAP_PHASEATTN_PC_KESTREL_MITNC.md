# Phase-1 Discovery Map: Phase-Attention, Scaling Predictive Coding, Kestrel, Neural-Geometry (`MITNC-1.1`), and Kimi-K2.5 (`#9446`)

- **Ring Protocol:** `SOP-28` Tangential Phase-1 Discovery Ring (`LPI-479` strict wall: zero Lean code, zero Mathlib, zero PR staging, zero `git push`/`gh`, zero Grok/Astra calls, `WEIGHTS=0`, strictly CPU-only exact `int`/`Fraction` oracle, strict `SOP-23` hold on all third-party repositories).
- **License Quarantine:** `InvariantDynamics/neural-geometry-mitnc` (`MITNC-1.1`) is handled under strict bare-math quarantine: zero source code, zero prose, and zero test fixtures copied; only public mathematical definitions, counterexamples, and bare-operator obstructions are analyzed.
- **Exact CPU Oracle:** `probe_phaseattn_pc_kestrel_mitnc.py` (pure Python 3 stdlib `int`/`Fraction`, `AST_ASSERTS = 0`, zero GPU allocation, zero `__pycache__`):
  - Script SHA-256: `3ef8b5c921c191f47d9e6bf2eb289257fd85ffb423d24297570b2ca7bafd070e`
  - R4 3-mode byte-identical stdout SHA-256 (`-I -B`, `-I -O -B`, `-I -B -W error`): `4dcd117d53e353eb0bb3816566af61990d4b048e7ba8f87ce72e2e9d488cf6f4`
  - Canonical payload `REPORT_SHA256`: `5cd7a5b7ea953d49cf5ff19247bfd4b2d102e42fb36457f5ad937708a1f0761b`

---

## 1. Executive Summary & Per-Portal Dispositions

| Portal | Target (T0 Snapshot) | Net-New Core Finding (Beyond `lpi506`/`lpi507`) | Peak Novelty | Verdict | Phase-2 Target (if escalated) |
|---|---|---|---|---|---|
| **P1** | `jacksonjp0311-gif/phase-attn` (`41` stars, `MIT`, pushed `2027-01-01T13:43:31Z`; `PhaseGemma4-26B-A4B` metadata only, `WEIGHTS=0`) | (1) Exact maximal $H_{64} \subset E_8$ parity subgroup: left $S H_{64}$ preserves `512/512` even 8-chunks iff $S \in (\mathbb{Z}_2^7)^8$ (`|G| = 2^{56}`, index `256`), whereas right $H_{64} S$ preserves `512/512` for ALL $2^{64}$ signs (1-line fix). (2) Law X (`multipole.py`) exact $D\times$ anisotropic 2nd-cumulant collapse (`64x..512x`), `+1/2` orthogonal phantom boost, zero-signal softmax hijacking (`v_bar = 0`), plus silent `free_energy_2m` far-field bug (`multipole.py:158`). (3) Production WGSL shader (`phase_attn_kv.wgsl:98,226,280`) hardcodes `head_dim = 128`, indexes RoPE by buffer index `f32(tok)`, and loses `20/24` FP32 mantissa bits at `tok = 10^6` (`ULP = 1/16 rad`). | `N2` | **`ESCALATE_TO_PROVER`** | `Moissanite-Labs/kernels` (or `Foundation-0/math0`) |
| **P2** | `arXiv:2612.49276` & `rel-int.ai/ScalingPCtoLLMs/` (`Scaling Predictive Coding to LLMs`, `engine.js` `267L`) | **Solves BOTH open problems left by `lpi507`:** (1) Universal Conditioning-Dynamic-Range Conservation Law $\sqrt{\kappa(\tilde{H})} \cdot (\sigma_L/\sigma_1) \ge \|\partial x_L/\partial x_1\|_2$ for ANY diagonal precision gauge on ANY DAG (3-line exact proof -> `TanPC`/`DeltaPC` is a T4 mathematical necessity). (2) Universal Positive Equilibrated Skip-DAG Lower Bound $\kappa(\tilde{H}) \ge L$ for ALL DAG topologies (**refutes `lpi507`'s $O(\log L)$ heavy-ball conjecture**, proving $T_{\text{HB}} \ge \Omega(\sqrt{L})$). (3) **Exact Cesaro/`AttnRes` Closed-Form Inverse** $(D^{-1})_{ii}=1, (D^{-1})_{i,0}=1, (D^{-1})_{ij}=1/(j+1)$ collapsing $\kappa$ from $\Theta(L^2)$ to $\Theta(L)$ via Hardy's inequality ($\lambda_{\max} < 9$) + Basel's series ($\|D^{-1}\|_F^2 < (1+\pi^2/6)L$), cutting heavy-ball steps from $\Theta(L)$ to $\Theta(\sqrt{L})$! (4) Exact Remark 3 golden-ratio phase transition $\rho^* = \phi^{-1} = (\sqrt{5}-1)/2$. | `N2` | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` or `Moissanite-Labs/kernels` |
| **P3** | `CosmicScholar/Kestrel` (`2` stars, `AGPL-3.0`, `Skeletondraft.html` `3,007L`) | (1) `compileMap3` (`lines 2210-2231`) drops `pmi <= 0` then mean-centers `topTargets` when `len > 1`, flipping positive-PMI bigrams negative (`+7/20 -> -1/4`, discontinuous `-3/5` penalty below random vocab tokens at `0`). (2) `simHash64` (`line 784`) zero-tie bias `acc[b] >= 0` maps empty/tied inputs to `0xffffffffffffffff` (`popcount = 64`). (3) `repulseIds` (`line 2056`) bans only `ids[0]` (first BPE subword collateral damage); `bm25ScoreDocs` (`line 832`) drops `<3`-char tokens and does not deduplicate query terms. Honest `N0` steelman: `rkHash` (`line 761`) cleanly uses `BigInt` mod $M_{61} = 2^{61}-1$. | `N1` | **`HOLD_NO_PR`** | None (AGPL heuristic app; no deep theorem value) |
| **P4** | `InvariantDynamics/neural-geometry-mitnc` (`0` stars, `MITNC-1.1` **STRICT QUARANTINE**, `formal_metrics.py` `1,119L`) | **Bare-math analysis only (0 code copied):** (1) Split-equivalence-class $10^{12}\times$ cliff (`lines 248-254, 342-363, 366-399, 572-586`): keeping `d_M = 0` pairs with `eps = 1e-12 * median(d_M > 0)` means a single `10^-9` float jitter on `1/1,000` pairs (`999/1,000` exact) yields `PSE_v1 = 1 -> PS_v1 = 0 -> stability = 0 -> SO_v1 = 0` (even if base frame is perfect and only one perturbation frame jitters!). (2) `L2`-calibration vs `L1`-relative mismatch (`lines 225-245` vs `274-303`): `alpha_L2 = 251/260` yields `PSE_v1 = 20259/2600 > 7.79` (`PS_v1 = 0`) while `alpha_rel = 1/10` yields `PSE_v1 = 9/100` (`PS_v1 = 91/100`). (3) `LGDisc_v1` (`lines 402-423`) has $K$-orthogonal floor `(K-1)/K` (incomparable across $K$) and saturates identically at `1` for both 1-D antipodal (`cos = -1`) and regular tetrahedron (`cos = -1/3`). | `N2` | **`ESCALATE_TO_PROVER`** (clean-room bare-math metric stability theorems ONLY) | `Foundation-0/math0` (strictly clean-room, zero `MITNC` text/code) |
| **P5** | `MoonshotAI/Kimi-K2.5` commit `e09fa8bb2e0ec8e806202897a4789c823387cfe5` | Verified T0 commit JSON (`parent = c119f68d1a9a`, msg `"fix false interpolation"`, single modified file `tech_report.pdf`, `0` code lines changed). Confirms `lpi506`: PDF-only Page 4 Fig. 2 figure fix, zero kernel/math code delta. | `N0` | **`HOLD_NO_PR`** | None |

---

## 2. Step-0 Anti-Duplication & RAG Ledger

Prior sweeps inspected before probing:
- `lpi507` (`DISCOVERY_MAP_N6_SHTUKA_PC_PHASEATTN.md`): already covered `PhaseGemma4-26B-A4B` zero weight delta / `K=V` fusion (`245.31 MiB`), the empirical fact that `make_randomized_hadamard` breaks `25%` of `H64` even-parity 8-chunks, pooled-$\chi_8$ Stein shrinkage `alpha = 0.6808`, REM negative-cone heuristic Law VI; and on `arXiv:2612.49276`, the basic `H = D^T Pi D` Hessian, `kappa <= (1+sqrt(c))^2 L^2` Prop. 2 bound, FP32 mantissa erasure leading to `TanPC`/`DeltaPC`, `34.2x`/`59.2x` FLOPs, and `spec_cap=8.0` (`+2.28` PPL). Crucially, `lpi507` explicitly left **two unsolved open problems** (the conditioning-dynamic-range conservation law + $O(\log L)$ skip-DAG conjecture, and the exact maximal $H_{64} \subset E_8$ parity subgroup).
- `lpi506` (`DISCOVERY_MAP_N4_INFER_SYSTEMS.md`, `DISCOVERY_MAP_N5_INFER_GEOM_SKI.md`): already covered `Kestrel`'s `cantorPair` `2^53-1` overflow at `x+y >= 134,217,727` and `-10000` 3-gram blocker; `neural-geometry-mitnc`'s `MITNC-1.1` quarantine, `PSE_v1` $O(d)$ chiral blindness (`-X`), and M1/M5 `5.77e-15` replay drift; and `Kimi-K2.5` commit `e09fa8bb` = Page 4 Fig. 2 PDF-only fix (`0` code delta).
- `epistemic_rag.sqlite` + `lpi514`: confirmed zero prior proofs or audits of (a) the exact `PC` conservation law, universal $\kappa \ge L$ skip-DAG barrier, exact Cesaro/`AttnRes` inverse $\Theta(L)$ collapse, or Remark 3 golden-ratio cliff; (b) the exact $(\mathbb{Z}_2^7)^8$ maximal subgroup / right-sign fix for $H_{64} \subset E_8$, Law X `multipole.py` anisotropic $D\times$ collapse & `line 158` bug, or `phase_attn_kv.wgsl` binary32 RoPE range-reduction drift; (c) `Kestrel` `compileMap3` sign-flip & `simHash64` zero-tie bias; or (d) the three exact `formal_metrics.py` operator obstructions (`10^12x` cliff, `L2`-vs-`L1` calibration mismatch, `LGDisc_v1` degeneracy).

Every claim below is strictly net-new relative to `lpi506`/`lpi507`.

---

## 3. Stage A -> Stage B Bare-Operator Unification & Cross-Cluster Collisions

### Stage A (Author-Native Domain Problems)
1. **P1 (`phase-attn`):** Compressing KV caches via pre-RoPE gauge unwinding + randomized Sylvester Hadamard $H_{64}$ -> $E_8$ lattice VQ + Law X 2-moment multipole far-field attention (`multipole.py`) + WebGPU WGSL decode kernel (`phase_attn_kv.wgsl`).
2. **P2 (`ScalingPCtoLLMs`):** Scaling predictive-coding equilibrium inference (`min_x E(x) = 1/2 ||Pi^{1/2} D x||^2`) to deep transformers without exponential conditioning blowup or floating-point mantissa erasure.
3. **P3 (`Kestrel`):** Browser-local memory & logit-steering runtime (`Skeletondraft.html`) using BM25, 64-bit SimHash, and PMI-derived Map3 bigram logit biases.
4. **P4 (`neural-geometry-mitnc`):** Defining scale-invariant structural fidelity metrics (`PSE_v1`, `PS_v1`, `SO_v1`, `LGD_v1`, `LGDisc_v1`) comparing intrinsic manifold distances $d_M$ against observer-frame distances $d_F$ and guidance vectors.

### Stage B (Coordinate-Free Bare Operator)
Stripping domain vocabulary exposes ONE shared structural axis across Portals 1, 2, 3, and 4: **Gauge-Preserving Compression vs. Spectral/Geometric Capacity Conservation**.

1. **Diagonal Gauge Equivalence vs. Invariant Operator Capacity (P1 + P2 + P4):**
   - In **P2**, diagonal precision rescaling $\Pi = \operatorname{diag}(\sigma_1^{-2}, \dots, \sigma_L^{-2})$ conjugates $D \mapsto \tilde{D} = \Sigma^{-1} D \Sigma$ (`engine.js:83-84`). Because diagonal similarity preserves the end-to-end product of edge gains $(\tilde{D}^{-1})_{L,1} \cdot (\sigma_L/\sigma_1) = G$ and leaves the terminal leaf column norm $\|\tilde{D} e_L\|_2 = 1$ invariant, **no diagonal gauge can simultaneously keep $\kappa(\tilde{H})$ and $\sigma_L/\sigma_1$ sub-exponential in $G$**. To break the barrier, one must either (i) split the state representation (`TanPC`/`DeltaPC`, breaking single-register dynamic-range coupling) or (ii) change the *graph incidence operator* $D$ from a path (`serial_chain`, $\kappa = \Theta(L^2)$) to a lower-triangular Cesaro/skip operator (`complete_AttnRes`, $\kappa = \Theta(L)$, saturating the universal $\kappa \ge L$ barrier up to a universal constant $< 23.81$).
   - In **P1**, randomized sign diagonalization $S$ acts differently on the left vs. right of $H_{64}$: left action $S H_{64}$ conjugates row-block parity (breaking `E_8` even-parity 8-chunks whenever any 8-block of $S$ has odd weight, shrinking the preserving group by index `256` to $(\mathbb{Z}_2^7)^8$), whereas right action $H_{64} S$ scales whole columns by $\pm 1$ (preserving every 8-chunk parity globally across all $2^{64}$ sign vectors).
   - In **P4**, fitting a scalar frame gauge $\alpha_F$ by Euclidean `L2` least squares (`formal_calibration_scale`) while scoring distortion under weighted `L1` relative error (`PSE_v1`) misaligns the gauge optimizer with the evaluation norm, letting a single high-scale outlier drive $\alpha_{L2}$ off by `10x` and collapse `PS_v1` from `0.91` to `0`.
2. **Isotropic / Mean-Summary Collapse of Anisotropic & Signed Operators (P1 + P3 + P4):**
   - **P1 Law X** compresses a rank-1 anisotropic key covariance $\Sigma_B = u u^\top$ into its isotropic trace $\operatorname{Tr}(\Sigma_B)/D$, losing a factor of $D$ (`64x..512x`) on aligned queries and injecting a `+1/2` phantom log-weight boost on orthogonal queries while ignoring the first-order key-value covariance $\operatorname{Cov}_B(v, k) q$.
   - **P4 `LGDisc_v1`** compresses a $K$-vector angular configuration into the single scalar $1 - \|\bar{u}\|_2^2$, confounding $K$-dependence (orthogonal floor $(K-1)/K$) and identifying every zero-mean configuration (1-D antipodal pair vs. 3-D regular tetrahedron) at `1`.
   - **P3 `compileMap3`** subtracts the sample mean across `topTargets` of strictly positive PMI scores, turning valid positive associations into negative logit penalties below unconditioned background tokens (`0`).

### High-Value Cross-Cluster Collisions with Existing Jan 1 Work
- **Collision 1 (`Foundation-0/math0#676`, RoPE Q-Filter DC-Blindness <-> P1 Law X & WGSL):** In `math0#676`, orthogonal RoPE frequency channels experience zero/spurious cross-coupling; here in P1, an orthogonal query $q_\perp \perp u$ has exact 2nd cumulant `0` yet receives Law X's `+1/2` isotropic phantom boost, while `phase_attn_kv.wgsl:98,226,280` corrupts RoPE phase angles directly via `f32(tok)` (`ULP = 1/16 rad` at `1M` tokens).
- **Collision 2 (`Moissanite-Labs/diffusion#13`, `GatedDeltaNet-2` Non-Normal Transient Growth <-> P2 `arXiv:2612.49276` Remark 3 & `spec_cap`):** In `#9447` (`diffusion#13`), we proved non-normal contractive operators can exhibit transient 2-step growth $\rho > 1.09, 1.61$ while having spectral radius $< 1$. In P2 (`arXiv:2612.49276` Remark 3 & `engine.js:83`), scaling diagonal precision $\sigma_i$ by layer operator norm $\|J_i\|_2$ on non-normal contractive residual blocks over-estimates path amplification, pushing blocks past the exact golden-ratio cliff $\rho^* = \phi^{-1} \approx 0.618034$ and prematurely saturating `max_ladder = 62`!
- **Collision 3 (`Moissanite-Labs/kernels#133/#134`, IEEE-754 Exactness & Matrix Conditioning <-> P1 `phase_attn_kv.wgsl` + P2 `Cesaro/AttnRes`):** Both P1's `f32(tok)` RoPE range reduction and P2's exact rational lower-triangular inverses `D D^{-1} = I` formalize directly in pure-`Init` Lean `4.37.1` with zero Mathlib dependencies.

---

## 4. Detailed Portal-by-Portal Findings & Exact Oracle Proofs

### Portal 1: `jacksonjp0311-gif/phase-attn` (`ESCALATE_TO_PROVER`, `N2`)
T0 sources audited: `t0_sources/p1_lattices.py`, `p1_multipole.py`, `p1_kv.wgsl`, `p1_gauge.py`, `p1_cache.py`, `p1_paper.md`. (`PhaseGemma4-26B-A4B`: metadata only, `WEIGHTS=0`.)

1. **Exact Maximal Parity-Preserving Subgroup for $H_{64} \subset E_8$ (`N2`, Solves `lpi507` Open Problem #2):**
   - T0 code (`python/phase_attn/lattices.py:42-43, 75-77`): `make_randomized_hadamard` computes `signs[:, None] * H` (left multiplication $S H_{64}$), while the $E_8$ half-integer shell requires every 8-coordinate chunk to have even sign parity ($\prod_{t=0}^7 x_{8b+t} = +1$).
   - **Exact Theorem:** Every column of Sylvester $H_{64} = H_8 \otimes H_8$ decomposes into 8 contiguous 8-chunks, each equal to $\pm r$ for a row $r$ of $H_8$. Every row of $H_8$ has even negative count (`0` or `4`), so plain $H_{64}$ has **`512/512`** even 8-chunks.
     - Under **left multiplication** $S H_{64}$, chunk $(b, c)$ has parity $(\prod_{t=0}^7 s_{8b+t}) \cdot (+1)$. Thus $S H_{64}$ preserves `512/512` even 8-chunks **if and only if** every 8-block of $S$ has even parity: $S \in (\mathbb{Z}_2^7)^8$, exact order **$2^{56}$** (index **`256`** in $\{\pm 1\}^{64}$). Flipping any single sign in block $b$ breaks **all `64` columns** in block $b$ (`512 -> 448`).
     - Under **right multiplication** $H_{64} S$, column $c$ is multiplied uniformly by $s_c \in \{\pm 1\}$, so every 8-chunk's product multiplies by $s_c^8 = +1$. Thus $H_{64} S$ preserves **`512/512` even 8-chunks for ALL $2^{64}$ sign vectors**!
   - **1-Line Structural Fix:** `return H * signs[None, :]` (or equivalently apply `signs` on the right before/after inverse FWHT). Verified in `probe_phaseattn_pc_kestrel_mitnc.py` Suite 1A across all 16 random trials and all 8 single-block odd flips (`[64, 64, 64, 64, 64, 64, 64, 64]`).

2. **Law X Anisotropic $D\times$ Variance Collapse, Zero-Signal Softmax Hijacking, & Code Bug (`N2`):**
   - **T1 Silent Code Bug (`python/phase_attn/multipole.py:119-125, 158-161`):** In top-$k$ block routing (`line 119`), `"free_energy_2m"` adds the 2-moment term `+ 0.5 * scale^2 * ||q||^2 * var_k`, whereas `"thermodynamic_2m"` uses the Cauchy-Schwarz radius bound (`line 124`). Yet in far-field coarse multipole aggregation (`line 158`), the branch reads `if routing_mode == "thermodynamic_2m":`: excluding `"free_energy_2m"` and silently dropping its far-field free energy back to `naive_1m` (`ln_cnt + mean_dots`)!
   - **T2/T4 Exact Structural Obstruction (`multipole.py:89, 159, 244, 281`):** Law X replaces the exact Gaussian 2nd cumulant $\frac{1}{2} s^2 q^\top \Sigma_B q$ with the isotropic trace surrogate $\frac{1}{2} s^2 \|q\|_2^2 \frac{\operatorname{Tr}(\Sigma_B)}{D}$ (`var_k = mean(sum(diff^2, -1)) / D`, `line 244`) and replaces the block value summary with the unweighted mean $\bar{v}_B$, omitting the first-order covariance shift $+s \operatorname{Cov}_B(v, k) q$.
   - **Exact Antipodal Witness** ($B = \{(+u, +w), (-u, -w)\} \subset \mathbb{R}^D$, $\|u\|_2^2 = D$, $s^2 = 1/D$, so $\bar{k}_B = 0, \bar{v}_B = 0, \operatorname{Tr}(\Sigma_B)/D = 1$):
     - **Aligned query $q = u$:** Exact 2nd cumulant is $\frac{1}{2} s^2 (u^\top u)^2 = D/2$, while Law X gives $1/2$: exact **$D\times$ underestimation** (`64x`, `128x`, `256x`, `512x` for $D = 64, 128, 256, 512$!). Exact softmax output on $B$ is $\tanh(\sqrt{D})\,w \ne 0$, whereas Law X returns **`v_bar = 0`** (100% signal erasure!).
     - **Orthogonal query $q_\perp \perp u$, $\|q_\perp\|_2^2 = D$:** Exact 2nd cumulant is **`0`**, yet Law X injects a **`+1/2` phantom log-weight boost** ($\exp(+1/2) \approx 1.6487\times$), diluting exact near-field attention with a zero-value block!

3. **Production WGSL Shader Defects (`shaders/wgsl/phase_attn_kv.wgsl:14, 68, 98, 105, 185, 226, 240, 280, 294`, `N1/N2`):**
   - `params.head_dim` is declared (`line 14`) but ignored everywhere: `128` (`workgroup_size(128)`, `sh_vec[128]`, `m = tid & 63u`, `head * 128u`) and `1/\sqrt{128} = 0.0883883476` (`lines 68, 185, 240, 294`) are hardcoded, breaking Gemma 4 (`D = 256, 512`) and Partial-RoPE models.
   - All three RoPE sites (`lines 98, 226, 280`) compute `let ang = f32(tok) * inv_freq[m];` using buffer slot index `tok = wg.x` instead of an explicit `positions[tok]` array, silently corrupting paged, evicted, or cartridge-consolidated caches.
   - **Exact Binary32 Phase-Drift Bound:** At `tok = 1,000,000` ($2^{19} \le 10^6 < 2^{20}$), `f32(tok)` consumes **`20` of `24`** IEEE-754 binary32 significand bits, leaving only **`4` fractional bits** for high-frequency channel `inv_freq[0] = 1.0` -> **`ULP = 1/16 rad = 0.0625 rad`** phase quantization error before `cos`/`sin`!

---

### Portal 2: `arXiv:2612.49276` & `rel-int.ai/ScalingPCtoLLMs/` (`ESCALATE_TO_PROVER`, `N2` Crown Jewel)
T0 sources audited: `t0_sources/p2_arxiv_2612_49276.txt` (`2,972L`, §§1-3 & Appendix I Props. 1-3, Remark 3, I.6), `t0_sources/p2_relint_engine.js` (`267L`).

1. **Theorem 2A: Universal Conditioning-Dynamic-Range Conservation Law (`N2`, Solves `lpi507` Open Problem #1a):**
   - Let $D = I - J$ be the unit lower-triangular incidence/Jacobian matrix of ANY layered DAG of depth $L$ with childless output vertex $L$ and end-to-end gain $G = \|(D^{-1})_{L,1}\|_2 = \|\partial x_L / \partial x_1\|_2$. Let $\Pi = \operatorname{diag}(\sigma_1^{-2}, \dots, \sigma_L^{-2})$ be ANY positive diagonal precision gauge, giving whitened operator $\tilde{D} = \Sigma^{-1} D \Sigma$ and whitened Hessian $\tilde{H} = \tilde{D}^\top \tilde{D}$.
   - **Exact 3-Line Proof:**
     1. Since vertex $L$ has no outgoing edges, column $L$ of $\tilde{D}$ is $e_L$, so $(\tilde{H})_{L,L} = \|\tilde{D} e_L\|_2^2 = 1 \implies \lambda_{\max}(\tilde{H}) \ge 1$.
     2. By similarity $\tilde{D}^{-1} = \Sigma^{-1} D^{-1} \Sigma$, the $(L, 1)$ block satisfies $(\tilde{D}^{-1})_{L,1} = (\sigma_1/\sigma_L)(D^{-1})_{L,1}$, so $\lambda_{\min}(\tilde{H})^{-1/2} = \|\tilde{D}^{-1}\|_2 \ge (\sigma_1/\sigma_L)\,G$.
     3. Multiplying yields the **exact universal conservation law**:
        $$\sqrt{\kappa(\tilde{H})} \cdot \frac{\sigma_L}{\sigma_1} \;\ge\; G = \left\|\frac{\partial x_L}{\partial x_1}\right\|_2.$$
   - **Consequence (T4 Obstruction):** No diagonal precision schedule can simultaneously eliminate exponential conditioning ($\kappa = \mathrm{poly}(L)$) and exponential scale separation ($\sigma_L/\sigma_1 = \mathrm{poly}(L)$) when $G = g^{L-1}$ grows exponentially. Thus `TanPC` / `DeltaPC` (splitting the dynamic-range carrier $\sigma_i$ out of the optimization iterate register) is a **mathematical necessity**, not an implementation heuristic. Verified in exact `Fraction` across `9` `(L, g, gauge)` configurations (`uniform`, `half_power`, `full_equilibrated`) in Suite 2A.
   - **Exact Bonus Observation (`engine.js:83`):** `s[i] = s[i - 1] * Math.max(g[i], 1);` intentionally clamps contractive layers (`g < 1`) at `1` so contractive chains remain $O(1)$-conditioned instead of artificially inflating to $\Theta(L^2)$.

2. **Theorem 2B: Universal Positive Equilibrated Skip-DAG Lower Bound $\kappa(\tilde{H}) \ge L$ (`N2`, REFUTES `lpi507`'s $O(\log L)$ Heavy-Ball Conjecture):**
   - For ANY positive unit-row-sum equilibrated DAG of depth $L$ (meaning row $0$ of $D$ is $e_0^\top$ and for every $i \ge 1$, $D_{ii} = 1$ and $\sum_{j < i} D_{ij} = -1$ with $D_{ij} \le 0$: covering serial chains, residual 2-skips, dyadic skip-graphs, and diameter-`1` complete `AttnRes` $K_L$!):
   - **Exact 2-Line Proof:** $D \mathbf{1} = e_0$, so by Rayleigh quotient $\lambda_{\min}(H) \le \|D\mathbf{1}\|_2^2 / \|\mathbf{1}\|_2^2 = 1/L$. Meanwhile $(H)_{L-1,L-1} = 1 \implies \lambda_{\max}(H) \ge 1$ (and $(H)_{0,0} \ge 1$). Therefore **universally**:
     $$\kappa(H) \;\ge\; H_{0,0} \cdot L \;\ge\; L \quad\Longrightarrow\quad T_{\text{heavy-ball}} = \Omega(\sqrt{\kappa}) = \Omega(\sqrt{L}).$$
   - **Refutation:** `lpi507` conjectured that adding $O(\log L)$ skip edges could lower heavy-ball iteration complexity to $O(\log L)$. Theorem 2B proves unconditionally that **NO positive equilibrated DAG of ANY topology can beat $\kappa = \Omega(L)$ or $T_{\text{heavy-ball}} = \Omega(\sqrt{L})$**. Verified identically in exact `Fraction` across all 5 topologies (`serial_chain`, `residual_2skip`, `dyadic_2parent`, `dyadic_logL`, `complete_AttnRes`) for $L \in \{4, 8, 16\}$ in Suite 2B.

3. **Theorem 2C: Exact Cesaro / `AttnRes` Closed-Form Inverse & $\Theta(L^2) \to \Theta(L)$ Conditioning Collapse (`N2` Crown Jewel!):**
   - On the complete equilibrated `AttnRes` (discrete Cesaro) DAG $D_{ij} = \delta_{ij} - \frac{1}{i}\mathbf{1}_{j < i}$ ($0 \le j \le i < L$):
   - **Exact Closed-Form Inverse:**
     $$(D^{-1})_{i,i} = 1, \qquad (D^{-1})_{i,0} = 1 \;\;(i \ge 1), \qquad (D^{-1})_{i,j} = \frac{1}{j+1} \;\;(1 \le j < i).$$
     *(Proof: for $i > j \ge 1$, $(D D^{-1})_{ij} = \frac{1}{j+1} - \frac{1}{i}\big(1 + \frac{i-1-j}{j+1}\big) = \frac{1}{j+1} - \frac{1}{i}\cdot\frac{i}{j+1} = 0$; for $j = 0$, $1 - \frac{i}{i} = 0$. Verified $D D^{-1} = I$ identically in exact `Fraction` for $L = 2, 4, 8, 16, 32$ in Suite 2C!)*
   - **Exact Spectral Upper & Lower Bounds (Closing the Asymptotic Gap!):**
     - **Upper bound on $\lambda_{\max}(H)$ via Hardy's Discrete Inequality:** Writing $D = I - C$ where $(C x)_i = \frac{1}{i}\sum_{j=0}^{i-1} x_j$ is the discrete Cesaro operator, Hardy's inequality gives $\|C\|_2 < 2$ uniformly in $L$, so $\|D\|_2 < 3 \implies \lambda_{\max}(H) < 9$: **exponentially tighter than `2612.49276` Prop. 2's $(1+\sqrt{L})^2$ bound**!
     - **Upper bound on $\lambda_{\min}(H)^{-1}$ via Basel's Series:**
       $$\|D^{-1}\|_2^2 \;\le\; \|D^{-1}\|_F^2 \;=\; 2L - 1 + \sum_{j=1}^{L-2} \frac{L - 1 - j}{(j+1)^2} \;<\; \left(1 + \frac{\pi^2}{6}\right) L \;\approx\; 2.64493\,L$$
       (verified `< (265/100) L` identically for all $L \le 32$, vs. serial chain's exact $\|D_{\text{chain}}^{-1}\|_F^2 = L(L+1)/2$, already a **`6.634x`** Frobenius-squared drop at `L=32`!).
     - **Combined Tight Sandwich:**
       $$L \;\le\; \kappa_{\text{Cesaro}}(L) \;<\; 9\left(1 + \frac{\pi^2}{6}\right) L \;<\; 23.81\,L \quad\text{vs.}\quad \kappa_{\text{chain}}(L) = \Theta(L^2).$$
     - On the serial chain, exact linear-ramp Rayleigh test $v_i = i + 1$ proves $\lambda_{\min}(H_{\text{chain}}) \le \frac{6}{(L+1)(2L+1)}$ (`2/15, 2/51, 2/187, 2/715` for $L = 4, 8, 16, 32$, Suite 2D), forcing $\kappa_{\text{chain}} = \Theta(L^2)$ and $T_{\text{HB}} = \Theta(L)$. Complete `AttnRes` collapses $\kappa$ from $\Theta(L^2)$ to optimal **$\Theta(L)$**, cutting heavy-ball inference iterations from $\Theta(L)$ down to the universal floor **$\Theta(\sqrt{L})$**!

4. **Theorem 2D: Exact Remark 3 Golden-Ratio Phase Transition (`N2`):**
   - On 2-path transformer residual blocks (path weight $\rho$ on attention + $\rho^2$ on attention-then-MLP), total multiplicative path amplification stays contractive iff $\rho + \rho^2 < 1 \iff \rho < \phi^{-1} = (\sqrt{5}-1)/2 \approx 0.618034$.
   - Exact rational witness (Suite 2E): $\rho = 3/5 \implies g_{\text{blk}} = 24/25 < 1$ (exponentially damped), whereas $\rho = 31/50 = 0.62 \implies g_{\text{blk}} = 2511/2500 > 1$ (exponentially unstable); at $\rho = 1$ over 28 blocks (when `max_ladder = 62` binds), unattenuated path sum reaches $2^{28} = 268,435,456$.

---

### Portal 3: `CosmicScholar/Kestrel` (`HOLD_NO_PR`, `N1`)
T0 source audited: `t0_sources/p3_skeletondraft.html` (`3,007L`).
- **`compileMap3` Mean-Centering Sign-Flip Bug (`lines 2210-2231`, `N1`):** Drops all `pmi <= 0` bigrams (`line 2210`), caps positive biases at `0.85` (`line 2215`), then when `topTargets.length > 1` (`line 2226`) subtracts the sample mean of `topTargets`. Exact witness (Suite 3A): solo positive bigram `C` (`pmi = 1.0`) gets `+7/20 = +0.35`; adding a stronger bigram `B` (`pmi >= 3.0`, raw `+17/20 = +0.85`) flips `C` to **`-1/4 = -0.25`** (a discontinuous **`-3/5`** jump), actively penalizing a verified positive-PMI token *below* all unrelated vocabulary tokens at `0`!
- **`simHash64` Zero-Tie Bias (`line 784`, `N1`):** `if (acc[b] >= 0) out |= (1n << BigInt(b));` forces every empty or tie-bit accumulator to `1`, mapping empty strings to `0xffffffffffffffff` (`popcount = 64`, Suite 3B) and biasing Hamming distances on short even-length texts.
- **Additional Code Bugs (`N1`):** `repulseIds` (`line 2056`) adds only `ids[0]` of each tokenized keyword (banning common leading BPE subwords across unrelated words); `bm25ScoreDocs` (`lines 832, 844`) drops all `<3`-character terms (including `"AI"`, `"C"`, `"PC"`, `"2D"`) and loops over raw `qTerms` without deduplication.
- **Honest `N0` Steelman:** `rkHash` (`lines 761-769`) correctly uses JS `BigInt` modulo Mersenne prime $M_{61} = 2^{61}-1 = 2,305,843,009,213,693,951$, avoiding JS `Number` 53-bit overflow (unlike `cantorPair`, already caught in `lpi506`).
- **Verdict:** **`HOLD_NO_PR`** (AGPL-3.0 single-HTML browser app; all defects are local heuristic/JS bugs with no deep theorem yield).

---

### Portal 4: `InvariantDynamics/neural-geometry-mitnc` (`ESCALATE_TO_PROVER` Bare-Math Only, `N2`)
**STRICT `MITNC-1.1` LICENSE QUARANTINE:** Zero code, prose, or fixtures copied. Analyzed purely as mathematical definitions verified in `t0_sources/p4_formal_metrics.py` (`1,119L`).

1. **Obstruction 4A: Split-Equivalence-Class $10^{12}\times$ Sensitivity Cliff (`lines 248-254, 342-363, 366-399, 572-586`, `N2`):**
   - `PSE_v1` averages $|d_M - \alpha_F d_F| / (d_M + \varepsilon_F)$ over *all* evaluation pairs including zero-distance intrinsic equivalence pairs $d_M = 0$, with $\varepsilon_F = \max(10^{-12} \operatorname{median}(d_M > 0), \operatorname{ulp})$. Because `SO_v1` sets `stability = min(PS_v1(base), PS_v1(perturbation_1), ...)` (`lines 572-585`) and multiplies `SO_v1 = metric_fidelity * coverage * stability * topology`, a SINGLE `10^-9` numerical jitter on ONE $d_M = 0$ pair out of `1,000` (`999/1,000` exact, $\operatorname{median} = 1$) gives $(10^{-9}/10^{-12})/1000 = 1 \implies \mathrm{PSE}_{v1} = 1 \implies \mathrm{PS}_{v1} = 0 \implies \mathrm{SO}_{v1} = 0$! Even if the base frame is exact (`PS_v1 = 1`, Spearman `1.0`), a `10^-9` jitter on one `d_M = 0` pair in *any* perturbation frame collapses `SO_v1` to `0` (Suite 4A).
2. **Obstruction 4B: `L2`-Calibration vs. `L1`-Relative Objective Mismatch (`lines 225-245` vs. `274-303`, `N2`):**
   - `formal_calibration_scale` fits $\alpha_{L2} = \frac{\sum d_M d_F}{\sum d_F^2}$ (unweighted `L2` least squares), while `PSE_v1` evaluates unweighted mean *relative* error $\frac{1}{n}\sum |d_M - \alpha d_F| / (d_M + \varepsilon_F)$. On `C_F = [(100,100), 4*(1,10)]` evaluated on `[(100,100), 9*(1,10)]`, `alpha_L2 = 251/260` yields `PSE_v1 = 20259/2600 > 7.79` (`PS_v1 = 0, SO_v1 = 0`), whereas the scale-matched choice `alpha_rel = 1/10` achieves `PSE_v1 = 9/100` (`PS_v1 = 91/100`, Suite 4B): an arbitrary worst-case distortion induced purely by norm mismatch.
3. **Obstruction 4C: `LGDisc_v1` $K$-Orthogonal Floor & Zero-Mean Simplex Degeneracy (`lines 402-423`, `N2`):**
   - `LGDisc_v1` $= 1 - \|\frac{1}{K}\sum_{k=1}^K \hat{g}_k\|_2^2$. For $K$ mutually orthogonal unit vectors in $\mathbb{R}^K$, `LGDisc_v1 = (K-1)/K` (`1/2, 2/3, 3/4, 7/8` for $K = 2, 3, 4, 8$), so scores are non-comparable across differing $K$. Worse, EVERY zero-mean configuration saturates identically at `LGDisc_v1 = 1`: both a 1-D antipodal conflict (`pairwise cos = -1`) and a 3-D regular tetrahedron (`pairwise cos = -1/3`, `u in {(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)}/sqrt(3)`) yield exact `LGDisc_v1 = 1` (Suite 4C).
- **Verdict:** **`ESCALATE_TO_PROVER`** strictly as clean-room bare-math theorems on relative-distance metric stability and spherical resultant degeneracy (`Foundation-0/math0`), with ZERO `MITNC-1.1` code, naming, or text.

---

### Portal 5: `MoonshotAI/Kimi-K2.5` commit `e09fa8bb2e0ec8e806202897a4789c823387cfe5` (`HOLD_NO_PR`, `N0`)
- Verified T0 JSON (`t0_sources/p5_kimi_commit.json`): parent `c119f68d1a9a13f88f6a59b8e5e0840983b22689`, message `"fix false interpolation"`, modified files `["tech_report.pdf"]` only (`0` code lines). Confirms `lpi506`: Page 4 Fig. 2 PDF visual correction only. Verdict: **`HOLD_NO_PR`**.

---

## 5. Mandatory `SOP-27` T1–T4 Why-Peel

| Tier | Classification | Verified Findings Across Portals 1–5 | Removable Without Changing Math? |
|---|---|---|---|
| **T1** | Implementation / Wiring Bugs | `multipole.py:158` (`free_energy_2m` omitted from far-field branch); `phase_attn_kv.wgsl:14,98,226,280` (hardcoded `head_dim=128`, `f32(tok)` ignoring `positions`); `Kestrel` `compileMap3` mean-centering sign-flip (`lines 2210-2231`), `simHash64` `>= 0` tie bias (`line 784`), `repulseIds` `ids[0]` (`line 2056`), `bm25` `<3`-char/dupe terms (`line 832`). | **Yes** (direct 1-to-5 line code fixes). |
| **T2** | Representation / Estimator / Calibration Choices | `lattices.py:43` left vs. right sign multiplication (`S H_{64}` vs. `H_{64} S`); Law X isotropic trace surrogate `Tr(Sigma_B)/D` & omitted `Cov_B(v,k) q` (`multipole.py:244`); `formal_metrics.py:225-245` `L2` calibration for `L1`-relative error, inclusion of `d_M = 0` pairs inside relative denominator, `1 - ||mean(u)||^2` scalar discordance; `ScalingPC` scaling $\sigma_i$ by operator norm $\|J_i\|_2$ on non-normal blocks. | **Yes, by changing estimator/gauge** (right-multiply $S$; low-rank/diagonal covariance + `Cov(v,k)`; weighted `L1` median-ratio calibration + separate $d_M=0$ tolerance + pairwise cosine quantiles). |
| **T3** | Finite-Precision / Budget Rooflines | IEEE-754 binary32 RoPE range-reduction bit budget (`20/24` bits lost at `tok = 10^6 -> ULP = 1/16 rad`, fixable via FP64/double-float or modulo-$2\pi$ range reduction); `ScalingPC` FP32 `max_ladder = 62` exponent saturation once $\rho > \phi^{-1}$. | **Only by raising precision or altering range reduction / precision splitting**. |
| **T4** | Unconditional Mathematical Conservation Laws & Impossibilities | (1) **PC Conditioning-Dynamic-Range Conservation Law** $\sqrt{\kappa(\tilde{H})} (\sigma_L/\sigma_1) \ge G$; (2) **Universal Positive Equilibrated Skip-DAG Lower Bound** $\kappa(\tilde{H}) \ge L$ ($T_{\text{HB}} \ge \Omega(\sqrt{L})$ across ALL DAG topologies, refuting $O(\log L)$); (3) **Exact Cesaro/`AttnRes` Closed-Form Inverse** achieving $L \le \kappa < 9(1+\pi^2/6)L$; (4) **Exact Maximal Subgroup** $(\mathbb{Z}_2^7)^8$ (index `256`) for left $S H_{64} \subset E_8$; (5) **Exact Remark 3 Golden-Ratio Cliff** $\rho^* = \phi^{-1}$. | **No: exact invariants of the underlying operators.** |

---

## 6. Strict `N0 / N1 / N2` Novelty Ledger

- **`N2` (Exact Proved Theorems / Closed-Form Identities / Refutations: Ready for Pure-`Init` Lean `4.37.1`):**
  1. Universal PC Conditioning-Dynamic-Range Conservation Law $\sqrt{\kappa(\tilde{H})} (\sigma_L/\sigma_1) \ge \|\partial x_L/\partial x_1\|_2$ (P2, solves `lpi507` Open Problem #1a).
  2. Universal Positive Equilibrated Skip-DAG Lower Bound $\kappa(\tilde{H}) \ge L$ ($T_{\text{HB}} \ge \Omega(\sqrt{L})$), refuting `lpi507`'s $O(\log L)$ conjecture (P2, solves `lpi507` Open Problem #1b).
  3. Exact Cesaro/`AttnRes` Closed-Form Inverse $(D^{-1})_{ii}=1, (D^{-1})_{i,0}=1, (D^{-1})_{ij}=1/(j+1)$ + Hardy/Basel $\Theta(L^2) \to \Theta(L)$ conditioning collapse $L \le \kappa < 9(1+\pi^2/6)L$ + exact serial-chain linear-ramp bound $\lambda_{\min} \le \frac{6}{(L+1)(2L+1)}$ (P2).
  4. Exact Remark 3 Golden-Ratio Phase Transition $\rho^* = \phi^{-1} = (\sqrt{5}-1)/2$ on 2-path transformer blocks (P2).
  5. Exact Maximal Parity-Preserving Subgroup $(\mathbb{Z}_2^7)^8$ (`2^{56}`, index `256`) for left $S H_{64} \subset E_8$ vs. full $2^{64}$ invariance for right $H_{64} S$ (P1, solves `lpi507` Open Problem #2).
  6. Exact Law X $D\times$ anisotropic 2nd-cumulant collapse, `+1/2` orthogonal phantom boost, and antipodal zero-signal softmax hijacking (P1).
  7. Clean-room relative-metric $10^{12}\times$ zero-distance cliff, `L2`-vs-`L1` calibration divergence (`20259/2600` vs. `9/100`), and spherical resultant `1 - ||mean||^2` $(K-1)/K$ floor & simplex saturation (P4, bare-math quarantine).
- **`N1` (Verified Code & Numerical Engineering Bugs):**
  - `multipole.py:158` (`free_energy_2m` far-field exclusion), `phase_attn_kv.wgsl:14,98,226,280` (hardcoded `head_dim=128`, `f32(tok)` ignoring `positions`, `ULP=1/16 rad` at `1M` tokens), `Kestrel` `compileMap3` sign-flip (`-3/5` jump), `simHash64` zero-tie all-1s (`popcount=64`), `repulseIds` `ids[0]`, `bm25ScoreDocs` `<3`-char/dupe query terms.
- **`N0` (Honest Steelmans & Confirmed Non-Findings):**
  - `Kestrel` `rkHash` (`Skeletondraft.html:761-769`) properly uses `BigInt` mod $M_{61} = 2^{61}-1$ (no JS 53-bit overflow).
  - `ScalingPC` `engine.js:83` `Math.max(g[i], 1)` cleanly prevents contractive chains from inflating to $\Theta(L^2)$.
  - `Kimi-K2.5` commit `e09fa8bb` is confirmed PDF-only Page 4 Fig. 2 fix (`0` code delta, `HOLD_NO_PR`).

---

## 7. `SOP-22` `U-1..U-5` Unlock Horizon

- **`U-1` (Immediate Pure-`Init` Lean `4.37.1` Proof Bundle: `Moissanite-Labs/kernels` or `Foundation-0/math0`):** Formalize the 4 exact algebraic operator theorems from P2 (Conservation Law, Universal $\kappa \ge L$ Skip-DAG Barrier, Exact Cesaro/`AttnRes` Closed-Form Inverse & Basel/Ramp Bounds, Golden-Ratio Cliff) + P1 ($H_{64} \subset E_8$ Maximal Subgroup $(\mathbb{Z}_2^7)^8$ vs. Right $H_{64} S$, Law X $D\times$ Anisotropic Collapse & Antipodal Hijacking, FP32 RoPE `1/16 rad` Bound) + clean-room P4 metric-stability theorems (`~45-65` pure-`Init` zero-Mathlib theorems, zero `MITNC` text/code).
- **`U-2` (Architectural Transfer to Predictive-Coding & Equilibrium Inference):** Replace serial/2-skip predictive coding topologies with sparse dyadic or Cesaro/`AttnRes` equilibrated skip graphs to achieve provably optimal $\kappa = \Theta(L)$ and $\Theta(\sqrt{L})$ heavy-ball convergence without exponential dynamic-range blowup.
- **`U-3` (Zero-Cost Drop-In Kernel Fixes: Offline Draft Only Under `SOP-23`):** For `phase-attn` (if PI later lifts `SOP-23`): (a) flip `signs[:, None] * H` -> `H * signs[None, :]` (restores `100%` $E_8$ parity); (b) include `"free_energy_2m"` at `multipole.py:158` and add rank-1/diagonal key variance + first-order `Cov(v,k)` correction; (c) pass explicit `positions[tok]` + range-reduced `f32` angle + parameterized `head_dim` in `phase_attn_kv.wgsl`.
- **`U-4` (Non-Normal Spectral Guard Unification):** Connect P2's Remark 3 golden-ratio cliff ($\rho^* = \phi^{-1}$) with `diffusion#13` (`GatedDeltaNet-2` non-normal transient growth) to design an exact Lyapunov/Schur precision gauge that avoids `max_ladder` saturation on contractive non-normal blocks.
- **`U-5` (Clean-Room Metric Design Standard):** Replace `L2`-calibrated zero-inclusive relative distance metrics with (i) disjoint $d_M = 0$ equivalence-split audit + strictly positive `L1`-median-ratio calibration and (ii) pairwise cosine-quantile dispersion independent of vector count $K$.
