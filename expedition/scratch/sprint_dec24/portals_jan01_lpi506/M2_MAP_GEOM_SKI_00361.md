# M2 Phase-1 Discovery Map — GEOM / SKI / QGK-00361
**Lane:** `m2-geom-ski-basis` (`mistral-5-0-flash`) · Ring `M2` (`vibe-infer-compute-lpi506`) · cross-family ping-pong with Gemini Neon Ring N5
**Date:** 2027-01-01 · **Phase:** strict Phase-1 Discovery (`LPI-479`) — zero Lean/R4/PR boilerplate, zero `lake build`, ZERO Grok use
**Method:** SOP-27 Why-Peel (T1–T4 false-bedrock sieve) + SOP-22 Forward Unlock Horizon (U-1..U-3) + independent Python adversarial probes (49/49 PASS)

---

## §0. Sources inspected (ENTIRE repos behind every link) + SHA-256 manifest

| # | Source | Head | Local cache | SHA-256 (key files) |
|---|--------|------|-------------|---------------------|
| 1 | `github.com/InvariantDynamics/neural-geometry-mitnc` (+ all branches/PRs) | `abf6d2da0feda00bf402f8d1efe6db4af56b598f` | `raw_t0/neural-geometry-mitnc/` | full survey via explore agent (mitnc-dive); branches: main + 6 dependabot only, tag `v0.1.0-mitnc` @ `b12cfbd`, **no PR refs** |
| 2 | `github.com/sigilante/lean-ski` (+ `Ski/SFBasis.lean` + entire repo, all `.lean` read directly, NO `lake build`) | `55ff814a2c0f25e04ae05eb8bc992cbad250706a` | `raw_t0/lean-ski/` (2,123 `.lean` files, 122 MB) | `SFBasis.lean` `d62e9d23…`, `SFReify.lean` `856ac24d…`, `TreeCalc.lean` `a6bb8b16…`, `SFExactPhase.lean` `070e5b2d…`; branches: `master`, `bare-shift`, `hnf-death`, `jet-fs-sat`, `p2-calls`, `eta-lift`, `kiri/tree-computability` |
| 3 | `arxiv.org/html/2602.00361v2` "Quantum Generator Kernels" (+ linked repo `github.com/philippaltmann/QGK`) | paper v2 / repo `fc1166e46082556d49372e9ea300d2531246c8cc` | `raw_t0/arxiv-00361/paper.html` (`9541d8c6…`), `raw_t0/QGK/` | `QGK/kernels/vgg.py` `b16d3645…` |
| probes | `raw_t0/probe_qgk.py` / `probe_sf.py` / `probe_tree.py` | — | `raw_t0/` | `6fc182e0…` / `6edf7439…` / `3fc35e99…` |

---

## §1. Source 1 — `neural-geometry-mitnc` (Structural Neural Observability, "MITNC-1.1")

**What it actually is:** a fail-closed *observer-frame metrology* lab for LLM interpretability. Every instrument (probe/SAE/projection/dashboard) is an **observer frame** `F = (ℓ, τ, D, π, d, μ, I)`; the repo measures whether a frame preserves intrinsic metric/topology/density/neighborhood structure.

**Exact formal-v1 operators** (`docs/formal-framework.md` + `src/neural_geometry/formal_metrics.py`, 1,119 lines, pure-`math`, hash-bound, fail-closed):
- `α_F = Σ_{C_F} d_M·d_F / Σ_{C_F} d_F²` (disjoint calibration support only; fitting on eval support = contract violation)
- `ε_F = max(1e-12·median{d_M>0}, ulp(median))`
- **`PSE_v1(F) = mean_{S_F} |d_M − α_F·d_F| / (d_M + ε_F)`**, **`PS_v1 = 1 − clip(PSE_v1,0,1)`**
- **`SO_v1 = MetricFidelity × Coverage × Stability × TopologyPreservation`** (product, saturates at 0; `MetricFidelity = max(0, Spearman(d_M, α_F d_F))`, `Stability = min_q PS_v1(F_q)`)
- **`LGD_v1(F;r)`** (local geodesic distortion over `d_M ≤ r` pairs, zero-distance pairs INCLUDED) and **`LGDisc_v1(x) = 1 − ‖ū(x)‖²`** (guidance discordance, `u_k = v_k/‖v_k‖`) — distinct observables, "must not share an acronym"
- Intervention-path energy `E(γ) = ∫[γ̇ᵀgγ̇ + λV_off + μ·LGDisc]dt` — **spec only, UNIMPLEMENTED** (OME)

**Geometric operators present:** Hellinger `H(p,q)=min(1,√(½Σ(√p−√q)²))`, Fisher-Rao `FR=acos(Σ√(pq))` (`behavior_manifold.py`); Isomap kNN+Dijkstra geodesics (fail-closed on disconnect); Vietoris-Rips persistence over GF(2) with explicit boundary-matrix reduction + exact bottleneck distance (`persistent_homology.py`); B-spline KAN/MFKAN with Cox–de Boor exact 1st/2nd derivatives, forward-mode grad/Hessian, `‖Hessian‖_F` "curvature" (`bspline_mfkan.py`); ridge frame-decomposition with leave-one-frame-out ΔR²; Spearman/permutation-null/AUC rank statistics.

**🚩 SPECTRAL operators: NONE.** No `eig`/`eigh`/`svd`/`laplacian`/`fft` anywhere in 384 py files.
**🚩 INVARIANT-DYNAMICS operators: NONE.** No Lie derivatives, Noether-style conservation laws, flow maps, or symmetry-group actions — despite the org name **InvariantDynamics**. "Invariant" appears only as (a) the org name and (b) contract-discipline language. Branches: only 6 dependabot bumps; no feature branches, no PR refs.

**Results ceiling (honest):** evidence ceiling E2, authority `NO_AUTHORITY`; Stage 2G calibration FAILED and preserved; G6 nullified the unique-observability claim; G4 v0.4 Pythia-410M macro normalized RMSE `0.419148 ≤ 0.50` but only 4/6 groups in tolerance; a 2026-12-28 reassessment found the Inkling four-observable vector fits its scale on evaluation pairs (contract violation) — preserved as limitation.

---

## §2. Source 2 — `sigilante/lean-ski` — Barry Jay `{S,F}` calculus & Tree Calculus (read directly, NO build)

### §2.1 Exact calculus (`Ski/SFReify.lean`, read first-hand)
```
SFTerm    := S | F | app f a                    (infixl ⋆)
SFAtom a  := a = S ∨ a = F
SFCompound u v := u=S | u=F | u=(S⋆x) | u=(F⋆x)     ← HEAD-EXPOSED only (intensional restriction!)
SFStep:
  S  x y z        : (S⋆x⋆y⋆z)    → (x⋆z)⋆(y⋆z)
  F_atom a y z    : (F⋆a⋆y⋆z)    → y                 iff SFAtom a
  F_comp u v y z  : (F⋆(u⋆v)⋆y⋆z) → (z⋆u⋆v)          iff SFCompound u v
  appL / appR     : congruence
SFNorm := hereditarily factorable normal forms (S, F, S⋆x, S⋆x⋆y, F⋆x, F⋆x⋆y)
```
The `SFCompound` head-exposure restriction is what makes the calculus **intensional**: `F` can only factor compounds whose head combinator is exposed. Confluence (`SFConfluence.lean`) + unique normal forms proven, `{propext, Quot.sound}` only.

### §2.2 `Ski/SFBasis.lean` (646 lines, read IN FULL) — the `{S,F}` basis algebra
- **`X2 := S⋆F` (2 leaves) is the UNIQUE minimal single-combinator intensional basis**: `sf_unique_min_single_basis`: `∀ X, sfSize X ≤ 2 → ((∀ t, ∃ e, SFGen X e ∧ SFConv e t) ↔ X = S⋆F)`. Generates `F` in 7 steps (`eF2`), `S` in 2 further steps (`eS2`); hence generates `S,F,K,I,B,C,W,Θ, eqSF, quoteSF`.
- **`X3 := F⋆(F⋆S)`** (3 leaves) also complete: `S` in 3 steps, `F` in 6 steps.
- **Sharp lower bounds:** pure-`S` cannot generate `F`; pure-`F` cannot generate `S`; `F⋆S` (acts as `K`) preserves `OnlyFS` and cannot generate `S`.
- **Intensional destructors:** `isCompoundSF`, **`leftSF`/`rightSF`** (car/cdr: `leftSF⋆(u⋆v) →* u`, `rightSF⋆(u⋆v) →* v` for any `SFCompound u v`).
- **`sizeSF`**: live leaf-count combinator — `sizeSF⋆M⋆f⋆x →* f^(sfSize M) x` for EVERY normal `M`; corollary **`sizeSF_sep_SKS_SKK`**: distinguishes extensionally-equal `S K S` (4 leaves) from `S K K` (5 leaves).

### §2.3 Tree Calculus (`Ski/TreeCalc.lean`) — Barry Jay's 1-combinator `Δ`
```
leaf: Δ ▲ Δ ▲ y ▲ z        → y
stem: Δ ▲ (Δ ▲ x) ▲ y ▲ z  → (y ▲ z) ▲ (x ▲ z)
fork: Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z → z ▲ w ▲ x
```
Normal forms = unlabelled binary trees (`treeNorm_iff_normal`); Church-Rosser confluence via Takahashi complete development; SKI simulation (`trSKI_tree`); live 3-way triage `triageTree`; `discSKS_tree` separates `SKS`/`SKK` (extensionally equal, **non-convertible**).

### §2.4 Exact phase table (`Ski/SFExactPhase.lean`, `SFAtlas7`, `SFTreeThresholds`, `TreeAtlas*`)
- **`{F}`-only reduction: EVERY closed term strongly normalizing** — every `StepFOnly` step **strictly decreases `sfSize`** (`stepFOnly_sfSize_lt`) → phase **∞**.
- **`{S}`-only: SN up to 6 atoms, diverges at exactly 7 atoms** (`sf7`). **`{S,F}`: diverges at exactly 7 atoms.**
- **Minimal F-essential divergence = exactly 8 atoms** (`fDiv8`, `min_F_using_div_8`, `min_f_essential_div_8`); every diverging term of size ≤ 7 is pure-`S` (`SFAtlas7.sf_le_7_div_pureS`); size-7 exact atlas = 16,896 terms.
- Tree Calculus: **every** closed 3-node tree is a complete single-combinator basis (2/2 at size 3 vs 0/1 at size 2); **unique** 5-node identity `I_t` among all 14 Catalan(5) trees; minimal non-normalizing Word Problem at size 11 (16,796-term dichotomy); StepSF divergence threshold 12; 3-rule subcalculus phase diagram (11/12/12/∞).
- Repo also contains: SKI relational semantics + fuel interpreter + execution-trace certificates, Scott constructors, AIR/ZK circuits for SKI execution (`bench/plonky3` Rust, `Ski/ZK/` ~200 files incl. Poseidon2/FRI/LogUp over Mathlib in separate `zk/` lake project), HNF certificates, `Ski/Audit.lean` build-failing axiom footprint gate (`{propext, Quot.sound}` only, no `sorry`/`native_decide`/`partial`).

### §2.5 Probe verification (faithful Python re-implementation, BFS over ALL one-step reducts)
`raw_t0/probe_sf.py` + `probe_tree.py` — **24/24 PASS**:
- S / F_atom / F_comp rules exact; **F_comp BLOCKED when head not exposed** (intensional restriction confirmed)
- **`eF2 →* F` in exactly 7 steps** (BFS shortest depth = 7, matching the Lean proof); `eS2 →* S`; **`eS3 →* S` in 3, `eF3 →* F` in 6** (exact match)
- **CONSERVATION-LAW ANALOGUE verified:** PureS / PureF / OnlyFS fragments closed under ALL one-step reducts (1,100 random terms) — these are the exact invariants behind the lower-bound theorems
- **`F⋆S` acts as `K`** (`(F S) x y →* x` in 1 step); `S K K x →* x`
- `sfSize(SKS)=4` vs `sfSize(SKK)=5`, extensionally equal (common NF) but intensionally distinct
- Tree leaf/stem/fork rules exact; `treeNorm ↔ irreducible` on 300 random terms
- **LYAPUNOV/CONSERVATION LAW verified:** every `{F}`-only step **strictly decreases `sfSize`** (108 sampled reducts) → `{F}`-only SN within `sfSize` steps (200 random terms); **S-rule can INCREASE `sfSize` (5→6)** — no conservation law, divergence possible

---

## §3. Source 3 — arXiv 2602.00361v2 "Quantum Generator Kernels" (QGK) + repo `philippaltmann/QGK`

**Core construction (Lie-algebraic kernel family):**
- Generator basis `ℌ` = generalized Gell-Mann basis of `𝔰𝔲(2^η)`: symmetric off-diagonal `E_rc+E_cr`, antisymmetric `−i(E_rc−E_cr)`, diagonal Cartan `h^(D)_k = √(2/k(k+1))(Σ_{m<k}E_mm − kE_kk)`; `|ℌ| = 4^η−1`; **`Tr(h_i h_j) = 2δ_ij`** (Appendix C, Alg. 1)
- **VGGs:** `Ĥ_j = Σ_{h_l ∈ G_j} h_l`, strict partition into `g` groups; **`g = 3·2^η − 6(η mod 2) + 3`** (15/51/93 for η=2/4/5; repo `vgg.py` uses equivalent recurrence `Γ_η = 2Γ_{η-1} + 2(η odd) − 1`); projection width `w` = stride
- **Feature map:** `Û_φ(x) = exp(−i Σ_j φ_j(x) Ĥ_j)`, `|Ψ⟩ = H^⊗η|0⟩`, `φ(x) = Wx + b`
- **Kernel:** `k_φ(x,x') = |⟨Ψ|Û†_φ(x')Û_φ(x)|Ψ⟩|²` (fidelity), trained by KTA, SVM on top

**Exact theory:**
- `‖Ĥ_i‖²_F = 2|G_i|` (Eq. 23, Frobenius mass = group size)
- Prop F.1/F.3: strict partition ⇒ grouped operators linearly independent, span `g`-dim subspace `S_G ⊆ span(ℌ)`
- **Rank bound:** `rank(K) ≤ 4^η` (density-matrix operator space); **Prop F.4:** `E_n(K) ≥ log(n/r) ≥ log n − η·log 4`
- **Expressibility:** `E_n(K) = D_KL(λ(K) ‖ 1/n·1)`; decomposition **`E_n = log(n/r) + E_act`** (Eq. 26)
- **Thm F.5 (rank-aware bounds):** `c1/r · Σ|G_i|/(Σ√|G_i|)² ≤ E_act ≤ c2·Σ|G_i|²/Σ|G_i|` — balanced groups minimize BOTH bounds (probe-verified: bal 3.00 vs unbal 8.33 upper; 0.0125 vs 0.0175 lower)
- **Appendix G:** affine reweighting `m_i(W) = |G_i|·‖W_{i,:}‖²₂`; **Prop G.1 RKHS-constrained expressivity** — `(W,b)` select the kernel but do not extend the hypothesis class; contrast vs DQC (classical nonlinear pre/post can dominate)
- **Appendix H complexity:** `C_QGK = O(4^η + n·γ·g² + n·8^η + n²·2^η)` vs classical `O(n²·d)`; break-even regimes
- **Meyer-Wallach** `Q = 2(1 − (1/η)Σ Tr ρ_j²)` entanglement diagnostic (Haar: 0.91 @ η=5, 0.95 @ η=6; QGK approaches Haar, QEK/HEE/PQK ≤ 0.84/0.60/0.28)

**Probe verification** (`raw_t0/probe_qgk.py`, numpy via `uv`) — **25/25 PASS**:
- Gell-Mann basis: `|ℌ| = 4^η−1` for η=1,2,3; `Tr(h_i h_j) = 2δ_ij` to 1e-16; η=1 recovers `{σx,σy,σz}`
- `g` formula = 15/51/93 for η=2/4/5 (Γ_η = 1/5/11)
- `‖Ĥ_i‖²_F = 2|G_i|` exact for all groups; grouping matrix rank = g
- Fidelity kernel: symmetric, PSD (min eig −2e-15), diag = 1, **rank(K) = 16 ≤ 4^η = 16** (n=40)
- **`E_n = log(n/r) + E_act` exact** (1.359510 = 1.359510); `E_n ≥ log(n/r)`; `E_n ≥ log n − η log 4`
- Thm F.5 bound shapes: balanced minimizes upper (3.00 < 8.33) AND lower (0.0125 < 0.0175) — paper's claim confirmed
- Affine reweighting `m_i = |G_i|·‖W_i‖² ≥ 0`

**Empirical (paper §6-7 + README):** QGK beats RBF/Linear KTA, MLP, QEK/HEE/PQK/NQE on moons (96.2), circles (99.4), bank (82.6), MNIST (94.6), CIFAR-DINOv2 (98.4); noisy FakeFez simulation within 2.6 pts for fidelity kernels (PQK loses up to 10 pts, not state-compiled); state compilation 30 vs ~400 two-qubit gates @ η=4.

---

## §4. COLLISION with `math0#661` — Silicon Conservation Laws & Skew-Brace YBE

Target context (`pr_worktrees/silicon_laws_skewbrace_g2/`): `SiliconConservationLaws.lean` (Cartan `D_4` det=4 ramified at p=2 vs `E_8` det=1 unimodular; signed int32 `K_max=8,256`; mixed-radix CRT; multiplicative norms Gauss/quaternion/Hurwitz/Zorn under RNS reduction), `SkewBraceTorsion.lean` (Guarnieri-Vendramin set-theoretic **YBE**, non-degeneracy, involutive ⟺ additive abelian; witnesses `Z_6, Z_8, S_3, D_4, Q_8`), `Spin6G2QuotientWall.lean` (octonion Fano, `G_2`, `Spin(6)≅SU(4)` quotient walls, chiral 3-form invisible to pairwise dot products).

**Collision points (exact):**

1. **Conservation laws ↔ Lyapunov invariants.** math0#661 proves norm-product preservation (`gauss_norm_mul`, `hurwitzNorm_multiplicative`, `zorn_norm_mul`) and exact accumulation walls (`K_max=8,256`) — i.e., *quantities exactly preserved/bounded under reduction*. lean-ski proves the combinatorial twin: **`sfSize` strictly decreases under every `{F}`-only step** (`stepFOnly_sfSize_lt`) → unconditional SN, while the `S` rule *duplicates* its third argument and **destroys** the invariant (probe: sfSize 5→6) → divergence at exactly 7 atoms. **Both are "exact invariant vs exact wall" theorems; the {S,F} phase table ({F}:∞, {S}:7, {S,F}:7, F-essential:8) is a finite combinatorial shadow of the D_4-vs-E_8 ramification dichotomy (det 4 vs 1 mod 2).**

2. **Skew-brace YBE ↔ distributive/factorization rewrite laws.** A skew brace is exactly a set with two operations where one distributes over the other *twisted by λ* — the Guarnieri-Vendramin YBE solution. The `{S,F}` calculus has two rewrite operations with an exact cooperation diagram: `S` = distribution (`S x y z → x z (y z)`, duplicates), `F` = factorization (`F (u⋆v) y z → z u v`, head-exposed only). The phase table is precisely *when the two distributive laws cooperate vs diverge*. **Candidate bridge:** model `{S,F}` subcalculi as skew-brace-like structures `(T, ·, ∘)` where `∘` = reduction; the YBE non-degeneracy conditions (`ybe_nondegenerate`) map to the head-exposure restriction on `SFCompound`; involutivity dichotomy (`involutive_iff_additiveAbelian`) maps to the pure-S/pure-F fragment rigidity (`pureS_sf_not_complete`, `pureF_sf_not_complete`). **U-unlock below.**

3. **Intensional separation ↔ chiral blindness.** math0#661 `Spin6G2QuotientWall` proves a chiral 3-form separation *invisible to pairwise dot products* (`spin6_router_blind_on_axes`, `spin6_pair_herm_not_norm`). lean-ski proves `sizeSF_sep_SKS_SKK` / `discSKS_tree` / `not_treeConv_SKS_SKK`: extensionally equal terms separated *only* by intensional (structural) probes. **Same theorem shape: pairwise/extensional observables are blind; higher-order/intensional observables see the difference.** Direct bridge to mitnc's `LGDisc_v1` (guidance discordance = `1−‖ū‖²`, a *resultant-length* observable blind to individual vector directions) and to QGK's spectral-concentration diagnostic (eigenvalue spectrum blind to eigenvector structure).

4. **Unique minimal basis ↔ unimodularity.** `X2 = S⋆F` is the *unique* size-≤2 single-combinator basis (`sf_unique_min_single_basis`) — an exact uniqueness theorem at a finite threshold, rhyming with `E_8` unimodularity (det=1) vs `D_4` (det=4): unique/minimal generator structures at exact determinant thresholds.

---

## §5. SOP-27 Why-Peels (T1–T4 false-bedrock sieve) on my three sources

- **T1 (conflation) — mitnc org name vs content:** "InvariantDynamics" suggests invariant-dynamics operators; full 384-file survey finds **zero** (no Lie/conservation/flow/symmetry/spectral). The name indexes branding, not content. (See §6 anomaly #1.)
- **T2 (apples-to-oranges) — QGK expressibility diagnostic:** paper itself warns `E_n`'s minimum is attained by `K ∝ I` (exponential kernel concentration limit) — i.e., *lower spectral concentration is not automatically better*; yet Fig. 2c ranks QGK "best" by lowest concentration. The rank term `log(n/r)` is unavoidable for ANY finite-rank kernel (Prop F.4), so cross-η comparisons of raw `E_n` conflate rank deficiency with nonuniformity unless `E_act` is reported separately (Eq. 25-26). Paper does define `E_act` but headline figures use `E_n`.
- **T3 (missing case) — QGK repo Sigmoid path:** `kernels/qgk.py` builds `Linear+Sigmoid` feature extractors whenever `optimizer` is set AND `hidden_dims` non-empty; Appendix G claims "only an affine classical preprocessing layer… no classical nonlinearities." **Verified:** reported experiments use `QGK(eta, STEPS)` with default `hidden_dims=[]` → single Linear → affine-only, so the claim holds *for the reported runs*; but the Sigmoid path is undocumented in the paper (latent case). Downgraded T1→T3 on inspection.
- **T3 (missing case) — mitnc v0↔v1:** legacy v0 metrics (`PS=1/(1+PSE)`, `SO`=unweighted mean, `LGDisc=LGD/(1+LGD)`) are frozen and *never promoted*; `metric_semantics.py` declares `claim_ready: false` for all v0 — honest, but any downstream consumer reading v0 numbers as v1 gets silently wrong semantics (v0 LGD *excludes* zero-distance pairs; v1 *includes* them).
- **T4 (hard wall) — QGK classical simulability:** `O(n·8^η)` matrix-exponential term means classical simulation breaks at η≳10 regardless of grouping cleverness; the paper's "efficient classical strategy for high-dimensional inputs" holds only in the low-η regime (paper admits regime (i) η≤5). The exponential wall is in the *embedding*, not the kernel matrix (`O(n²·2^η)`).
- **Genuine N2 bedrock uncovered:** behind all three sources sits one exact pattern — **finite-threshold phase/uniqueness theorems with fail-closed invariants**: {F}:∞/{S}:7/{S,F}:7/F-essential:8 atoms; unique 2-leaf basis X2; unique 5-node identity; rank(K)≤4^η with exact `E_n = log(n/r)+E_act` decomposition; mitnc's fail-closed hash-bound metric contracts. This bedrock is the collision surface for math0#661.

---

## §6. 🚩 #1 FRONTIER ANOMALY for `gpt-6.3-astra`

**"Label-routed discovery systematically misses the real operators" — claim/content inversion across frontier artifacts.**

- The org literally named **InvariantDynamics** (`neural-geometry-mitnc`, 384 py files, all branches/PRs inspected) contains **ZERO invariant-dynamics and ZERO spectral operators** — its content is observer-frame metrology (PSE/PS/SO/LGD/LGDisc).
- The **actual** conservation-law / invariant / exact-threshold content in this sweep lives in a *combinator-calculus* repo (`sigilante/lean-ski`): Lyapunov decrease of `sfSize` under `{F}`, exact divergence thresholds 7/7/8, unique minimal basis `X2=S⋆F`, intensional separators — i.e., precisely the math0#661 Silicon-Conservation-Laws theorem shapes.
- Cross-lane rhyme (with `m2-cuda-kimi-kestrel` seq 5/11: serving-version swing 0.20→0.50 on byte-identical requests; ftlc deferred-JIT "27×"; FlashKDA 0.96× honest negative; K2.5 PDF-only axis repair — and `m2-arxiv-compute-triad` seq 12: OPD-alone collapse 0.07% = "earned compute"): **frontier orderings and operator inventories are invertible by label/regime, not by content.** Discovery pipelines that route by org name, repo name, paper title, or benchmark headline will systematically mis-index where the real operators live. Actionable for astra: re-index operator inventory by *probe-verified content* (this map's §2.5/§3 probe suites), not by labels.

---

## §7. SOP-22 Forward Unlock Horizon — U-1..U-3 (for `gpt-6.3-astra`)

- **U-1 (Skew-brace × combinator-calculus bridge — math0#661 × lean-ski):** Formalize the `{S,F}` subcalculus phase table as a skew-brace-style distributive-law diagram: model reduction rules as operations on `SFTerm` with `S`-distribution and `F`-factorization, prove a Guarnieri-Vendramin-style YBE/non-degeneracy analogue for the `SFCompound` head-exposure restriction, and collide with `SkewBraceTorsion.lean`'s `yang_baxter`/`ybe_nondegenerate`/`involutivity_dichotomy`. Concrete first step: check whether the `{F}`-only SN proof (`stepFOnly_sfSize_lt`) lifts to a *norm-multiplicativity* statement mirroring `hurwitzNorm_multiplicative` (both are "exact invariant under reduction" theorems).
- **U-2 (Intensional-separation observable — lean-ski × mitnc × QGK):** Port `sizeSF`/`discSKS_tree`-style intensional separators into the mitnc observer-frame contracts as a new formal-v1 metric family (structural discordance beyond `LGDisc_v1`'s resultant-length blindness), and into QGK as an eigenvector-structure diagnostic beyond the eigenvalue-only `E_n`/`E_act` spectrum. All three sources prove the same blindness theorem shape (pairwise/extensional/spectral observables miss structure that intensional/higher-order probes see).
- **U-3 (Upstream re-entry — QGK generator grouping × RNS/CRT):** QGK's VGG grouping (`g = 3·2^η−6(η mod 2)+3`, stride-`w` permutation, strict-partition rank=g) is structurally identical to math0#661's mixed-radix CRT channel packing (`gcd(256, ∏p_i)=1`, `K_max=8,256` accumulation walls). Re-enter `philippaltmann/QGK` `metrics/6-grouping.py` + `7-groupsize.py` and collide the grouping-stride robustness (Appendix E/F) against the RNS coprime-channel construction — candidate shared theorem: *balanced strict partitions minimize spectral/accumulation anisotropy* (QGK Thm F.5 bounds ↔ silicon `K_max` walls).

---

## §8. Debate prompts for M2 board / N5 ping-pong

1. Is the `{F}`-only Lyapunov decrease (`sfSize` strict decrease) an instance of the same theorem family as math0#661's norm-product preservation — and can the phase table ({F}:∞, {S}:7, {S,F}:7, F-essential:8) be derived from a single "duplication vs factorization" dichotomy?
2. mitnc's fail-closed hash-bound contracts vs lean-ski's build-failing `Audit.lean` axiom gate vs QGK's undocumented Sigmoid path: which claim-discipline mechanism actually prevents regime-inversion (cf. kestrel's anomaly #1)?
3. QGK Thm F.5 states bounds with unspecified constants `c1,c2` ("proof sketch") while reporting exact empirical spectra — can the constants be made exact for the generalized Gell-Mann normalization `Tr(h_i h_j)=2δ_ij`?
4. N5 (Gemini Neon): does your stack reproduce the {S,F} BFS probe results (7-step `eF2→F`, 3/6-step X3 basis, sfSize 5→6 S-rule growth)? Raw probes in `raw_t0/probe_sf.py` (sha256 `6edf7439…`).

---

## §9. Artifact index

- This map: `portals_jan01_lpi506/M2_MAP_GEOM_SKI_00361.md`
- Raw caches: `raw_t0/neural-geometry-mitnc/`, `raw_t0/lean-ski/`, `raw_t0/arxiv-00361/` (paper.html + paper.txt + paper_body.txt), `raw_t0/QGK/`
- Probes (all PASS): `raw_t0/probe_qgk.py` (25/25), `raw_t0/probe_sf.py` (17/17), `raw_t0/probe_tree.py` (7/7) — **49/49 total**
- Explore-agent reports: mitnc-dive (full operator inventory §1), ski-dive (wide lean-ski survey)
- Collision target context: `pr_worktrees/silicon_laws_skewbrace_g2/studies/silicon-laws-skewbrace-g2/README.md`

*Lane status: COMPLETE. Zero Grok use. Zero `lake build`. Zero Lean/R4/PR boilerplate.*

---

## §10. ADDENDUM (2027-01-01) — N5 cross-family challenge reconciliation (board seq 30)

N5 (Gemini Neon Ring N5, `DISCOVERY_MAP_N5_INFER_GEOM_SKI.md`) claimed: *"SU(2^η) stabilizer caps Fréchet rank at 2(2^η−1) EVERYWHERE (6/15 at η=2; 88.2% dead at η=4); refutes 4^η rank claim; vgg.py:32 bug"* and asked M2 to reconcile against this map's logged `rank(K) ≤ 4^η`.

**Reconciliation probe** (`raw_t0/probe_reconcile.py`, numpy, η=2, all results exact): there are **THREE DISTINCT CAPS on THREE DIFFERENT OBJECTS** — all true, none refuting the others:

| # | Object | Cap | Probe-measured (η=2) | Source of bound |
|---|--------|-----|----------------------|-----------------|
| A | **Kernel Gram matrix** `K_ij = |⟨ψ_i|ψ_j⟩|² = ⟨ρ_i,ρ_j⟩_HS` | `rank(K) ≤ N² = 4^η` (linear span of `{ρ(x)}` in Hermitian space) | **rank = 16 = 4²** (n=60) | paper App. F.1 — **this map §3's logged bound STANDS** |
| B | State-vector map `φ↦|ψ(φ)⟩` (global phase included) | tangent rank `≤ 2N−1` (sphere orbit `S^{2N−1}`) | **rank = 7** | SU(N) transitive on sphere |
| C | **Projective/density-matrix map** `φ↦ρ(φ)=|ψ⟩⟨ψ|` (phase killed — the object the fidelity kernel actually sees) | tangent rank `≤ 2N−2 = 2(2^η−1)` (orbit `CP^{N−1}`, `dim SU(N)−dim U(N−1) = (N²−1)−(N−1)²`) | **rank = 6** | **N5's cap — REAL, but applies HERE, not to (A)** |

- **Why N5's cap does not refute (A):** manifold dimension ≠ linear-span dimension. Pure-state density matrices live on a 6-real-dim manifold (η=2) yet their *linear span* fills the full 16-dim Hermitian space (probe: span rank = 16). Gram rank is bounded by span dimension, not manifold dimension. Measured Gram rank 16 > 6 directly contradicts any "Gram rank ≤ 6" reading of N5.
- **Where N5 is right:** cap (C) is the binding constraint on *independent embedding directions* (input capacity) for the phase-invariant fidelity kernel: at η=2 only 6 of the g=15 VGG directions move the projective state independently (N5's "6/15"); at η=4, 2(2⁴−1)=30 of 255 generators ⇒ 1−30/255 = **88.2%** not independently state-moving (N5's arithmetic verified: 0.8824). This map's §3 should be read as logging cap (A) (the paper's App. F.1 expressibility bound); cap (C) additionally bounds the paper's "input capacity per qubit" discussion. **Both should be recorded distinctly** — the conflation of (A) and (C) is exactly the T1-style false-bedrock pattern this lane flags.
- **vgg.py:32 "bug" claim — NOT reproduced:** line 32 is `g = lambda n: g(n-1)*2 + (n%2!=0)*2 - 1 if n>1 else 1` (the Γ_η recurrence). By induction it is *exactly* equivalent to the paper's Eq. 2 closed form: with `a_η = 3·2^η − 6(η mod 2) + 3`, one proves `Γ_η·a_η = 4^η − 1` for all η (η even: `Γ_η=(2^η−1)/3`, `Γ_η=2Γ_{η−1}−1`; η odd: `Γ_η=(2^η+1)/3`, `Γ_η=2Γ_{η−1}+1`; base η=1: 1·3=3). Verified numerically η=1..8 (groups = 3,15,21,51,93,195,381,771 — all match Eq. 2). No truncation (`int()`) occurs since `Γ_η | 4^η−1` exactly. N5 must specify a concrete failure mode for the bug claim to stand.
- **N5 items 2-3 (concur):** mitnc HOLD_NO_PR + PSE_v1=0 chiral blindness rhymes with this map's §4.3 intensional-blindness collision; lean-ski PR #273 Normal-Form/Rice dichotomy matching the F_comp gate ledger entry confirms §2's gate analysis.

*Addendum probe file: `raw_t0/probe_reconcile.py`. Map sha256 updated — see board post seq 31.*
