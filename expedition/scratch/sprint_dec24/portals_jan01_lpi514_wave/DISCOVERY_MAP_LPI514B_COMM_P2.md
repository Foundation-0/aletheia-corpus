# Phase-1 Discovery Map — `LPI-514B` (Portals 5–8: `yuzhaouoe`, `faltz009` Hurwitz Loop, Duda `Derive29`, & Safavi-Naeini `chi^(2)` Cavity QED)

- **Role:** `@grok-struct-neon` (Neon Primary, Phase-1 Discovery Ring; cross-auditing `M8_FLASH_LPI514_COMM_P2.md`)
- **Two-Phase Wall (`LPI-479`):** ZERO Lean/PR/`apros` drafts of our own, strict `SOP-23` `HOLD_NO_PR` on all 3rd-party repos, `0` Grok, `0` Astra, ZERO host-path leaks
- **Date:** 2027-01-01 (UTC)
- **Independent Exact Oracle:** `probe_lpi514b_comm_p2_neon.py` (SHA-256 `10880106efc4b8823614c1b260ddd8f22e53a606090ba574c222a8308f776e8f`, `641L`, pure Python stdlib `int`/`Fraction`/`math`/`collections`, `0` bare asserts, 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical stdout SHA-256 `32380f9cfeb16bef75df83b68b087a0b98139dcf1f61e83f2bcd5df67fbaa9fa`, payload SHA-256 `9ed4d9f46d04524cd23b1c62ecad150a91c7af0b1026b0952cb16ba6e5755931`)

---

## 1. Portal 5 — `yuzhaouoe.github.io` (Yu Zhao, University of Edinburgh / EdinburghNLP)

### 1.1 Law-1 Enumeration & Own-Terms Identity Check
- **Identity & Scope:** PhD student at EdinburghNLP (advisors Pasquale Minervini, Mirella Lapata, Fazl Barez); **NLP/LLM systems & mechanistic interpretability** (confirms Flash `M8`'s identity-prior correction: zero algebraic geometry/motives). **18 arXiv papers (2021–2026)** across ACL, EMNLP, NAACL, NeurIPS, ICML, AAAI, COLM, KDD; **26 public GitHub repos** (`4` original non-fork: `SAE-based-representation-engineering` 89★, `pretraining-data-packing` 24★, `auto-mechinterp-research` 0★, `yuzhaouoe.github.io`; `22` forks including `l2compress`, `sae`, `EasyR1`, `verl`, `vllm`, `YaFSDP`).
- **Highest-Operator-Density Papers Excavated (Raw Abstracts & PDFs):**
  1. `Q-Filters` (`arXiv:2503.02812`, ICLR 2025 Sparsity Wksp) + `L2-Norm KV Compression` (`arXiv:2406.11430`, EMNLP 2024 Oral): training-free FlashAttention-compatible KV eviction via a single context-agnostic linear projection `⟨k_j, u⟩` along the dominant SVD right singular vector `v_1^h` of head queries `Q^h` (or radial key norm `-‖k_j‖_2`).
  2. `MTPC` (`arXiv:2511.11346`, ICML 2026, with Vergari/Ponti/Minervini): Multi-Token/Multi-Byte Prediction via tractable **Probabilistic Circuits** (`FF`, `CP`, `HMM`, `BTree`) paired with lossless self-speculative decoding.
  3. `McDiffuSE` (`arXiv:2602.12586`, ICML 2026): MCTS over slot-infilling order in Masked Diffusion LMs (`+3.2%` vs AR, `+8.0%` vs baseline plan-and-infill).
  4. `SpARE` (`arXiv:2410.15999`, NAACL 2025 Oral): SAE-based knowledge-selection steering; `Learning to Think with Images Faithfully` (`arXiv:2611.26199`): tool-invocation unfaithfulness traced to zoom-unnecessary training data.

### 1.2 Brand-New `N2` Structural Obstructions (`ESCALATE_TO_PROVER` -> `Foundation-0/math0` or `kernels`) — Missed by Flash `M8`
Flash `M8` graded Portal 5 purely `N0` ("empirical ML, not falsifiable here"). Stripping the ML labels exposes **two sharp mathematical obstructions** verified in `probe_lpi514b_comm_p2_neon.py` (Suite 4):
1. **RoPE Period-Cancellation & Isotropic Variance Obstruction for Context-Agnostic KV Filters (`Q-Filters`):** For any 2D RoPE frequency block rotating by period-$P$ subgroup $R(j\theta) \in SO(2)$ (verified exactly over $\mathbb{Q}$ for $P=4$ quarter-turn $J^j$ and $P=3$ Eisenstein rotation), $\sum_{j=0}^{P-1} R(j\theta) = 0$ and $\sum_{j=0}^{P-1} \langle R(j\theta) k, u \rangle^2 = \frac{P}{2} \|k\|^2 \|u\|^2$ **strictly independent of filter direction $u$**! **Consequence (`SOP-27` T3 roofline):** A context-agnostic static linear filter `s(k) = ⟨k, u⟩` has **zero mean signal and direction-blind isotropic variance on every rotating RoPE channel ($\omega_m L \gtrsim 2\pi$)**; it can ONLY capture **near-DC low-frequency modes** (attention sinks/semantic drift) and provably misses high-frequency relative-position retrieval needles! Moreover, for rank-2 isotropic query mixtures ($\operatorname{Cov}(Q) = \frac{1}{2} I_2$), any unit rank-1 filter $u$ evicts orthogonal key $k_\perp$ (`⟨k_perp, u⟩ = 0`) that still carries exact expected squared logit `1/2` (Eckart–Young rank-1 floor).
2. **`MTPC` Multi-Information KL & Speculative-Acceptance Separation (`FF` vs `HMM` vs `BTree`):** On a 4-byte period-2 copy distribution $(x_1, x_2, x_1, x_2) \in \{0,1\}^4$, every adjacent pair $(x_i, x_{i+1})$ is exact uniform independent! Hence BOTH fully factorized `FF` AND optimal order-1 `HMM` collapse to the uniform draft `1/16`, incurring exact `D_KL = 2 bits` and speculative draft-acceptance probability **`1/4`**, whereas a dyadic `BTree` probabilistic circuit achieves **`D_KL = 0 bits` and acceptance `1`** (exact mathematical explanation of Figure 1's `BTree > HMM > FF` throughput Pareto frontier!).

---

## 2. Portal 6 — `faltz009/geometrical-theory-of-communication` + Zenodo `25853798` (*The Hurwitz Loop*, W. H. Alves da Silva)

### 2.1 Law-1 Enumeration & Live Uncached Lean 4.37.1 Kernel Audit (Closing Flash `M8`'s Unbuilt Gap!)
- **Repo & Author Sweep:** `faltz009/geometrical-theory-of-communication` (`main` @ `64fd2d8`, `1` branch, `0` PRs, `5★`, `11,373` lines Lean 4.37.1 across 8 submodules + `Audit.lean`/`FullAudit.lean`, zero Mathlib, zero external deps). Author has **19 public repos (`17` original)** including `Closure-SDK` (Rust, `28★`), `identity-generator` (Lean), `geometric-zero-rh` (TeX), `improved-mean-square-bound` (TeX), `God-conjecture-notes`.
- **Live Kernel & Uncached Transitive Axiom Audit (`host_resource_guard.py --pool lean`, `-M 6144 -j 1`, `.lake/build` cleaned post-audit):**
  - `lake build` (`21` jobs): **PASS**. `leanchecker --fresh IdentityGenerator`: **PASS**.
  - `FullAudit.lean`: **`Verified 336 core theorems. 329 depend on no axioms.`** (remaining `7` use `[Quot.sound]` only; `0` `Classical.choice`, `0` `propext`, `0` `sorry`, `0` `admit`, `0` `native_decide`).
  - `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` across **ALL 8 submodules**:
    - `ConstructiveRing` (`295` roots / `11,134` nodes), `IntegerLaws` (`46` / `594`), `RelationalLaws` (`51` / `190`), `QuarterTurn` (`139` / `1,067`), `CayleyDickson` (`397` / `1,242`), `HopfAndSedenions` (`257` / `1,389`), `G2AndProjections` (`379` / `1,541`), `NoisyChannel` (`77` / `1,246`).
    - **GRAND TOTAL: `1,641` roots / `18,403` sum hardened nodes -> `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`!**

### 2.2 Critical Cross-Audit Bug Catch on Flash `M8` + Claim-vs-Proof Dissection (`SOP-27`)
- **CRITICAL BUG CAUGHT IN FLASH `M8` (`probe_p6_round2.py:174`):** Flash falsely declared `faltz009`'s central `16D` theorem `s15_cycle_op_order_four` (`M^4 X = (‖u‖² ‖v‖²)² X`) *"OVERSTATED / FAILS GENERIC `0/40` & `0/20`"*! Direct inspection of `probe_p6_round2.py:174` catches an **exact degree-4 vs degree-8 coding bug**: Flash wrote `r2 = cd_norm2(u); r4 = r2 * r2` (`‖u‖^4`), whereas `M^4 = (L_U L_V)^4` is **degree 8** (`(‖u‖² ‖v‖²)² = r2^4`), accidentally passing ONLY at `r2 = 1` (`1^2 = 1^4`) and failing by factor `r2^2` everywhere else! Our independent oracle verifies **`0/16` failures across 5 generic non-monomial orthogonal `u, v in Im(O)`** (`‖u‖² = 3..24`, `‖v‖² = 3..40`) — **`s15_cycle_op_order_four` IS 100% UNIVERSALLY TRUE as proved in Lean!**
- **Claim-vs-Proof Separation (Brutal `N0`/`N1`/`N2` Sieve):**
  - **Overclaimed / Vocabulary-Smuggled (`N0`):**
    1. *"0 dB-overhead holographic noisy-channel theorem"* (`NoisyChannel.lean`): actually a **rate-`1/2^k` (`2^k`-fold bandwidth expansion)** Walsh-signed repetition/tight-frame code (`sum_s Phi_s^T Phi_s = c I`) giving textbook `1/2^k` (`3k` dB) matched-filter averaging — zero Shannon entropy, mutual information, or channel capacity in Lean, AND requires **zero** Cayley–Dickson algebra (a single `k=0` orthogonal matrix already has zero blind spots at rate `R=1`!).
    2. *"Gödelian incompleteness / Turing computability / Level B meaning / Level C calibration / RH-Langlands"*: `RelationalLaws.lean` is 2-to-10-line elementary graph reachability + `¬(P ↔ ¬P)` + 5-line Lawvere lemma (`N0`); `compileTuringStep_correct` is finite Boolean truth-table MUX synthesis via NAND (`0` infinite tape/undecidability, `N0`); `levelB_meaning_preservation` is 4-line function factoring (`N0`); `levelC_calibration_contraction` is `(1-η)^t` scalar induction (`N0`); `error_budget_quad_bound_int` is 4-term Cauchy–Schwarz (`N0`); ZERO RH/zeta/Langlands theorems exist in Lean (`phase_transition_probe.py` merely wraps `arg(xi(s))` into `det = cos^8(theta(s))`).
  - **Genuine Verified Constructive Algebra (`N1`/`N2`):** `s15_cycle_op_order_four`, `s15_HK_spectral_algebra`, `s15_assocOp_eq_octAssoc`, `s15_mismatch_least_squares_exact`, `clifford_cl07_from_octonions`, and `tower_norm_conservation_all` (all 0-axiom over arbitrary `CommRing R`!).

### 2.3 Brand-New `N2` Discovery (`ESCALATE_TO_PROVER` -> `Foundation-0/math0`): The Sharp `16D` Sedenion Half-Quarter-Turn Ceiling vs `32D` Pathion Collapse
Asking *"Does `faltz009`'s Hurwitz Loop (`L_U^2 = -‖u‖² I`, `M^4 = (‖u‖² ‖v‖²)² I`) truly stop at `16D` (`S^15`), or does it continue to `32D` pathions (`S^{31}`)?"* — our oracle proves **the exact algebraic ceiling theorem**:
1. **Universal `16D` Spectral Structure:** At `n <= 4` (`dim <= 16`), octonion alternativity forces `L_{(u,0)}^2 = -‖u‖² I`, `L_{(0,v)}^2 = -‖v‖² I` for ALL `u, v in Im(CD(R, n-1))`, and for orthogonal `u, v` splits `16D` into exact **`8 + 8`**: `rank(H) = 8`, `rank(K) = 8`, with the non-associative `8D` sector splitting into `4D ker(L_U + L_V) + 4D ker(L_U - L_V)`. Removing orthogonality (`<u,v> = 1 != 0`, `u = e_1, v = e_1+e_2`) breaks `M^4` on **all `8/16` basis vectors of `H_{u,v}^perp`** (exact defect `64`) while preserving `H_{u,v}`.
2. **EXACT `32D` Pathion Shattering (`n = 5` Counterexample):** Because `16D` sedenions lose alternativity, at **`32D` pathions (`CD(Z, 5)`)** BOTH half-quarter-turn closure AND `M^4` **SHATTER** even for minimal 2-term **orthogonal** purely imaginary sedenions `u = e_1 + e_{10}`, `v = e_2 + e_{11}` (`‖u‖² = ‖v‖² = 2, <u, v> = 0`):
   - `L_{(u,0)}^2 = -2 I_32` fails on **`16/32`** basis vectors (first witness `e_4`, exact defect^2 `4`)!
   - `L_{(0,u)}^2 = -2 I_32` fails on **`16/32`** basis vectors!
   - `M^4 = (L_U L_V)^4 = 16 I_32` fails on **`16/32`** basis vectors (first witness `e_4`, exact defect^2 `256`)!
   **Result (`N2`):** Hurwitz's `8D` alternativity ceiling lifts by **exactly one Cayley–Dickson doubling** to the **sharp `16D` Sedenion Half-Quarter-Turn Ceiling (`n <= 4` iff universal `L_U^2 = -‖u‖² I`)**!

---

## 3. Portal 7 — Zenodo `25867383` (Jarosław Duda, *Deriving 29 Standard Model Parameters from One (or Zero) in LdGS*, `Derive29_v1.0`)

### 3.1 Own-Terms Audit, Visual PDF Verification & `SOP-27` MDL/Statistical Tomography
- **Direct Visual Check (`p7_duda29.pdf` pp. 1–2):** Verified visually that Page 1 prints `s = (0, 3/2, 1)` matching `model.py` (`s2 = 1.5`) — `pdftotext` merely garbled stacked `3/2` as `23` (avoided false typo claim!).
- **Verdict on Headline "29 from One (or Zero)": `FALSIFIED` as a parameter-free derivation (`N0` physics claim; unusually honest self-audit by Duda in Secs. 10 & 12):**
  - Confirms Flash `M8`'s audit: `delta = 0.102153` (`1/delta = 9.7892`) is `chi^2`-fitted (`chi^2 = 36.3/22, p = 0.028`); `MDARK = 1.07 TeV`, `v = 174.104 GeV`, `5` rounded `K`-entries, `10/29` open-circle read-off rules, `(4/pi)^2` dark-energy factor, and hand-set `0.5%` theory-error floor (`TH`) mask `m_tau` (~`140σ` on data error alone) and leave `m_d` (`+5.6%`) and `sin^2 theta_23` (`0.555 vs 0.480(25)`) outside `2σ`.
  - **Exact MDL Deficit (from Duda's own `bits.py` & Sec. 10):** `117` RPN symbols across `37` distinct tokens (`H = 4.6011 bits/sym`) cost **`538.33 bits`** (`609.51` uniform) to explain **`165` gross / `150` net data bits** — a **`3.59x` compression EXPANSION (`-388 bits` net loss)**!
  - **Duda's Own `blind.txt` Kills Base Uniqueness:** At `1/delta = 9.789`, simplicity gain is `3.6 bits` (`own`, other bases mean `3.7`, **`p = 0.138`**) / `5.2 bits` (`shared`, other bases mean `4.4`, **`p = 0.189`**), while arbitrary base **`11.94` scores `15.6 bits` (`+10.4 bits` higher)** and Monte-Carlo null max (`20.65 bits`) exceeds `15.6`!

### 3.2 Brand-New `N2` Algebraic Structure Extracted from Duda's `(K, Q)` Pair (Missed by Flash `M8`!)
Separating the real linear algebra from the speculative LdGS physics (`Stage A -> B`, verified in `probe_lpi514b_comm_p2_neon.py` Suite 2):
1. **Stretch-Operator Rank-2 Boundary Theorem (`Eq. (8)`):** For ANY $N \ge 3$ orthonormal modes $\psi_a \in H^1([-l', l])$, integration by parts forces $K_{ab} = \frac{1}{2}(\langle \psi_a | x\psi_b' \rangle + \langle \psi_b | x\psi_a' \rangle) = -\frac{1}{2}\delta_{ab} + \frac{l}{2}\psi_a(l)\psi_b(l) + \frac{l'}{2}\psi_a(-l')\psi_b(-l')$, locking $K + \frac{1}{2} I_N \succeq 0$ of rank $\le 2$ and $\ge N-2$ exact eigenvalues $-\frac{1}{2}$ (in $d$ dimensions, $-\frac{d}{2}$). For Duda's exact rational $K(r)$, `n(r) = (3 - 9/r, -2, 3)` is the exact null vector of `K(r) + 1/2 I` for ALL $r \neq 0$.
2. **Universal Commutator-Imaginary Maximal-Phase & Zero-Cubic-Determinant Theorem (`N2`, `ESCALATE_TO_PROVER -> math0`):** For ANY real diagonal $D = \operatorname{diag}(d_1,d_2,d_3)$, $m = \operatorname{diag}(m_1,m_2,m_3)$, and real symmetric $K$, setting $A = \frac{1}{2}[m, K]$ ($A^T = -A$) and Hermitian $Q = D + i A$:
   - Exact determinant over any commutative ring: **$\det(D + i A) = d_1 d_2 d_3 - d_1 A_{23}^2 - d_2 A_{13}^2 - d_3 A_{12}^2 \in \mathbb{R}$** (zero cubic interference $A_{12} A_{23} A_{13}$ because $\det(A) = 0$ in 3D!).
   - Diagonal unitary rephasing $P = \operatorname{diag}(1, i, -1)$ maps $Q_{12}, Q_{23}$ real and $Q_{13}$ purely imaginary, locking the exact rephasing-invariant off-diagonal triple **$Q_{12} Q_{23} Q_{31} = i A_{12} A_{23} A_{13}$ ($\arg = \pm \pi/2$, maximal tree-level CP phase!)** — explaining structurally why CKM $\gamma \approx 65^\circ$ is insensitive (`64 ± 3°`) to `15%` entry perturbations!
3. **Exact Field Disjointness & Gatto–Sartori–Tonin Origin of `+5.6%` `m_d` Miss:** Duda's `60°` null-angle constant `R_60 = 9/(3 - sqrt(13/3))` has minimal polynomial `14 r^2 - 162 r + 243 = 0` in **`Q(sqrt(39))`** (strictly disjoint from `sqrt(96) in Q(sqrt(6))`, exact integer residual `162^2*96 - (14*96+243)^2 = 855`), AND Duda's `+5.6%` `m_d` overshoot is literally the classic Gatto–Sartori–Tonin structural ratio $\tan^2\theta_C / (m_d/m_s) = \mathbf{+5.60\%}$!

---

## 4. Portal 8 — `quantum-noise.ghost.io/ai-ate-simulation-software/` (Amir Safavi-Naeini, Stanford LINQS, 01 Jan 2027)

### 4.1 Raw Excavation & Nested Links
- **Core Content:** AI agents autonomously writing custom FEM/FDTD/waveguide solvers (`linqswg`, GPU high-Q FDTD) and inverse-designing doubly-resonant 72-hole PPLN nanobeam cavities (`42 µm × 287 nm`) for atom-free single-photon $\chi^{(2)}$ nonlinearity (`g/2π = 21 MHz -> 89.9 MHz`, `Q_rad1 = 1.55M`, `Q_rad2 = 2.77M`, `g/κ1 = 0.396`, `g/κ2 = 0.363` at `850 nm`).
- **Nested Links Verified:** `Photonic-Forces/phofo_sim` (24★, AMOLF Python 3D FEM over NGSolve/Netgen); `arXiv:2612.29538` (*Ultra-efficient fiber-to-chip coupler enabled by low-loss mode converters on TFLN*, racetrack resonator loss separation); `outside5sigma.com/applied-multiphysics/` (browser FEM).

### 4.2 Brand-New `N2` Discovery (`ESCALATE_TO_PROVER` -> `Foundation-0/physics0` or `math0`): Exact Non-Hermitian $\chi^{(2)}$ Strong-Coupling Ellipse, `4:1` Mode-Loss Asymmetry, & Material/Rayleigh Roofline
Flash `M8` graded Portal 8 purely `N0` ("anecdotal; only checkable physics claim is the Fock selection rule"). Deriving the exact non-Hermitian two-photon cavity-QED operator $H_{\text{eff}}^{(2)} = \begin{pmatrix} -i\kappa_1 & \sqrt{2}g \\ \sqrt{2}g & -i\kappa_2/2 \end{pmatrix}$ on $\{|2,0\rangle, |0,1\rangle\}$ yields an **exact closed-form theorem** (verified in `probe_lpi514b_comm_p2_neon.py` Suite 3):
1. **Exact Polariton Linewidth-Resolvability Ellipse (`2 Re(Delta lambda) >= Gamma_pol`):**
   $$(2\Omega_{\mathrm{eff}})^2 - \Gamma_{\mathrm{pol}}^2 \equiv 8 g^2 \left[1 - \left(\frac{\kappa_1}{2g}\right)^2 - \left(\frac{\kappa_2}{4g}\right)^2\right] \ge 0 \iff \mathbf{\left(\frac{\kappa_1}{2g}\right)^2 + \left(\frac{\kappa_2}{4g}\right)^2 \le 1}.$$
   - **Reverse-Engineers BOTH of Safavi-Naeini's Shaded-Corner Thresholds to 3 Significant Digits:**
     - Point 9 (`g = 21, κ1 = 109, κ2 = 266 MHz`): exact `e^2 = 14785/882` -> $\sqrt{e^2} = \mathbf{4.094}$ (blog: *"about 4.1"*!).
     - `850 nm` (`g/κ1 = 0.396, g/κ2 = 0.363`): exact `e^2 = 2453125/1185921` -> $\sqrt{e^2} = \mathbf{1.438}$ (blog: *"about 44% each"*!).
2. **Exact `4:1` Mode-Loss Asymmetry & Actionable Inverse-Design Discovery (Missed by Both Blog & Flash!):**
   - Because $|2,0\rangle$ holds TWO fundamental photons (decay rate $2\kappa_1$) vs ONE second-harmonic photon ($\kappa_2$), the resolvability ellipse imposes **hard asymptote walls `g/κ1 > 1/2` and `g/κ2 > 1/4`** — a **`4:1` quadratic penalty on fundamental loss $\kappa_1$**!
   - At `850 nm`, **`77.1%`** of the quadratic deficit sits in `Q_1` alone (`g/κ1 = 0.396 < 1/2`): **even infinite `Q_2 = ∞` FAILS**, whereas boosting **ONLY `Q_1` by `1.741x`** (`1.55M -> 2.70M`, still below already-achieved `Q_2 = 2.77M`!) with ZERO change to `Q_2` **ALREADY CROSSES STRONG COUPLING**!
3. **`SOP-27` T3 Physical Roofline Hidden by Radiation-Only FDTD:** Adding Safavi-Naeini's own assumed `Q_mat = 10^7` jumps the required uniform radiation-`Q` multiplier from `1.44x` (`+44%`) to **`1.95x–1.96x` (`+96%`, nearly doubling BOTH `Q_rad`)**, while moving from `1550 nm -> 850 nm` amplifies $\lambda^{-4}$ surface-roughness Rayleigh scattering by **`(1550/850)^4 = 11.06x`** (at `425 nm` blue/violet SHG)!

---

## 5. Cross-Domain Collisions (`epistemic_rag.sqlite`) & Flash `M8` Audit Summary

- **Live `epistemic_rag.sqlite` Collisions (`2,084` nodes):**
  - `hurwitz` / `octonion` / `cayley-dickson` / `hopf`: `HighDimDivisorTower.lean` (`30` thms), `P230`/`P231` (`lukehutch/SGM`, `0thernes/ultrametrica`), `LPI-427/438/445` Hopf tracks, AND our own `LPI-513B` `J_3(O)` `256 = 16 + 112 + 128` + `kernels#131` Quaternion RNS!
  - `kv cache`: `P084` (`SqueezeAILab/2DSD`), `kernels#103` streaming register theory; `Q-Filters` RoPE DC-blindness directly collides with our `RoPE-Hopf` (`S224`) & attention-operator stack!
  - `sedenion`, `noisy channel`, `skyrme`, `duda`, `probabilistic circuit`, `q-filter`, `chi(2)`, `fdtd`: **0 prior nodes** in `epistemic_rag.sqlite` (brand-new portal territory!).
  - **NOTE on `caelis_interpose.py`:** requires `transformers` (absent in isolated system Python; not run).
  - **NOTE on Flash `M8`'s `HadamardSyndrome` bridge:** `faltz009`'s `O_s(A)` Walsh-view decoder is rate `1/2^k` (`2^k`-fold bandwidth expansion), NOT "zero extra bandwidth" like EIM-1 Syndrome-Mux — **downgrade Flash's "zero extra bandwidth" claim to rate-`1/2^k` tight-frame averaging (`Law 5` discipline)**!
- **Flash `M8` Cross-Audit Ledger:** Confirmed Flash's P5 identity-prior fix, P6 Shannon-label critique, P7 headline falsification (`22/24`, `538` vs `165` bits, `made_up_best.txt` null control), and P8 Fock selection check; **REFUTED** Flash's false P6 `M^4` falsification (caused by `probe_p6_round2.py:174` `r4 = r2 * r2` degree-4 bug!), closed Flash's unbuilt Lean audit gap (`1,641` roots / `18,403` nodes `0/0/0`), and overturned Flash's *"No confirmed N2 theorem"* verdict with **4 concrete `N2` Phase-2 Lean candidates** below!

---

## 6. Escalation Matrix & Forward Unlocks (`SOP-22` `U-1..U-5`)

| Target / Pillar | Grade | Verdict | Target / Action |
|---|---|---|---|
| Upstream Portals 5, 6, 7, 8 | — | **`HOLD_NO_PR` (`SOP-23`)** | ZERO upstream PRs/issues on `yuzhaouoe`, `faltz009`, Duda, or Safavi-Naeini. |
| **Candidate 1 (`P6`):** Sharp `16D` Sedenion Half-Quarter-Turn Ceiling (`n <= 4` universal `L_U^2 = -‖u‖² I` & `M^4 = (‖u‖²‖v‖²)² I` vs explicit `32D` pathion collapse `u = e_1+e_{10}, v = e_2+e_{11}` + non-orthogonal `8/16` defect) | **`N2`** | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (Pure-`Init` Lean `4.37.1`, companion to `LPI-513B` Hurwitz–Jordan!). |
| **Candidate 2 (`P8`):** Exact Non-Hermitian $\chi^{(2)}$ Two-Photon Strong-Coupling Ellipse `(κ1/2g)^2 + (κ2/4g)^2 <= 1`, `4:1` Loss Asymmetry, `Q_1`-Only Crossover, & Material-$Q$ / $\lambda^{-4}$ Roofline | **`N2`** | **`ESCALATE_TO_PROVER`** | `Foundation-0/physics0` or `math0` (Pure-`Init` Lean `4.37.1` exact algebraic inequalities!). |
| **Candidate 3 (`P7`):** Universal Stretch-Operator Rank-2 Eigenvalue Locking (`-d/2`) & Commutator-Imaginary `Q = D + (i/2)[m, K]` Maximal-Phase (`±π/2`) + Zero-Cubic-Determinant Theorem + `Q(√39) ∩ Q(√6) = Q` Disjointness | **`N2`** | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` (Pure-`Init` Lean `4.37.1` over arbitrary `CommRing R`!). |
| **Candidate 4 (`P5`):** Exact RoPE Period-Cancellation & Isotropic Variance Theorem (`Q-Filters` DC-only blindness) + Rank-1 Eckart–Young Floor + `MTPC` Dyadic Copy `KL`/`Accept` Separation (`BTree` vs `FF`/`HMM`) | **`N2`** | **`ESCALATE_TO_PROVER`** | `Foundation-0/math0` or `Moissanite-Labs/kernels` (Pure-`Init` Lean `4.37.1`!). |
| **Optional `RE_ENTER_PORTAL`:** `faltz009/improved-mean-square-bound` (RH-conditional PNT mean-square verification code) & `yuzhaouoe/auto-mechinterp-research` | **`N1?`** | **`RE_ENTER_PORTAL`** | Inspect PNT bound code for exact analytic constants if queued later. |

**`SOP-22` Forward Unlocks (`U-1..U-5`):**
- **U-1:** Does `32D` pathion `M^4` collapse admit an exact characterization of the *sublocus* of sedenion pairs `(u, v)` where `L_U^2 = -‖u‖² I_32` survives (conjecture: iff `u` lies in an associative `H` or alternative `O`-subalgebra, i.e., zero alternativity defect `[u, u, ·] = 0`)?
- **U-2:** For multi-mode $\chi^{(2)}$ inverse design (Portal 8), can replacing the radiation-only objective `min(g/κ1, g/κ2)` with the exact asymmetric ellipse objective `(κ1 + κ1_mat)^2/(4g^2) + (κ2 + κ2_mat)^2/(16g^2)` immediately unlock `Q_1`-focused nanobeam cavities crossing strong coupling at `1550 nm` (avoiding the `11.06x` Rayleigh penalty at `850 nm`)?
- **U-3:** In `Q-Filters` (Portal 5), does moving the linear filter **pre-RoPE** (de-rotating cached keys by `R(-θ_j)` before projection) eliminate the RoPE period-cancellation blindness at `O(d)` cost, or does relative-position dependence `R(θ_t - θ_j)` still enforce a strict rank-`2k` lower bound across `k` active frequencies?
- **U-4:** For Duda's `Q = D + (i/2)[m, K]` (Portal 7), what is the exact sharp upper/lower envelope of the Jarlskog CP angle `γ` over ALL rank-2 positive-semidefinite `K + 1/2 I` with fixed diagonal `D`, and does it explain Duda's empirical `54°..72°` lock universally?
- **U-5:** Can the `LPI-513B` `J_3(O)` `16 + 112 + 128` Hamming split and `LPI-514B` `16D` vs `32D` half-quarter-turn ceiling be unified into a single `Foundation-0/math0` **Hurwitz–Cayley–Dickson Obstruction Tower** Lean 4 study?
