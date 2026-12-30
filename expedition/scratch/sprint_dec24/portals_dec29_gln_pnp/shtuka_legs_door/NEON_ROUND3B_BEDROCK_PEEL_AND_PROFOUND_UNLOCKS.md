# Neon Round-3B Deep SOP-27 Bedrock Peel, Round-3 Handoff Adjudication & Top-5 Profound Unlocks

**Date:** 2026-12-29 UTC · **Protocol:** Aletheia Laws 1–5 + SOP-25 + SOP-27 + H4  
**Scope:** 3-Way Langlands Ping-Pong Round-3B synthesis of `LPI-422` (`constantterm/gln`, Levent Alpöge), `LPI-423` (Jihao Liu `2612.0205` §10–12 + `dtq1997/polygon-dissection`), `LPI-424` (`ShtukaCondition` / `ShtukaOf`), and `LPI-425` (Axiomatic Shtuka-First + Peter Scholze Dec 29 `Jugendtraum.pdf`), building strictly **on top of** Astra Round 2, Opus Semantic & Shtuka Audits, and Doors 1–6 (zero proof duplication).

**Epistemic Baseline (`N0` Hard Lock):**
- `constantterm/gln` commit `9924a353b78b2920c20fdf585ae0e302d6206451`, `Challenge.lean` (`37,779` lines, SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`): `516` explicit `sorry` owners (`419` theorem, `10` lemma, `87` instance; `0` in `def`/`structure` bodies) expanding to `3,858` comparator obligations (`29` `Results.*` + `3,829` auxiliary, incl. `3,337` `._proof_N`), permitted axioms `{propext, Quot.sound, Classical.choice}`.
- MIT live scoreboard (2026-12-29 06:34 UTC): `4/8` passed (`challenge export`, `con-leche --compare`, `con-leche`, `nanoda`), `2/8` running (`comparator`, `Lean paranoid`), `2/8` no-verdict (`con-ron` arena cap), `0/8` rejected. `patch.diff` deletes 5 doc/diagnostic lines only; `942` `simp` simproc panics are confined to 4 `GaussianModel` modules.
- **Hard Rule:** Every claim resting on the 18.2M-line repository remains **`N0` (conditional)** until MIT `comparator` + `Lean paranoid` (and independent local replay) terminate with `RC=0`. All Tier-1 theorems, counterexamples, and exact-arithmetic witnesses below are **100% standalone** and independently certified right now.

**Independent Exact-Arithmetic Oracle (`neon_bedrock_checks/`):**
- Script: [`verify_neon_round3b_bedrock.py`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/verify_neon_round3b_bedrock.py) (`SHA-256: 178e129e48b0d1ac6aaba16b50b0d8496e1f43c90ed80a18512e256c77a7ac91`)
- R4 3/3 Byte-Identical Receipts (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `PYCACHE_COUNT=0`, 0 floats, 0 bare `assert`s): [`r4_run1_IB.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/r4_run1_IB.json) (`SHA-256: a86fb1332ed3d6be16145675f4b4640b33e16af77ea725d307262cb25418459a`), verified via [`SHA256SUMS`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/SHA256SUMS).

---

## 1. Complete 10-Layer SOP-27 Recursive "Why?" Peel (Layers 1 → 10) & T1–T4 Sieve

Each layer asks **"Why does this layer work, and what exact mathematical object breaks if we strip away its label?"** We peel from the surface classical headlines down to the irreducible **T4 bedrock boundary**.

### Layer 1 — Why Do the Classical Headlines Not Collapse to a "18.2M-Line Black Box"?
- **Exact semantic audit split (Opus Semantic Audit + Door 2):** Zero vacuity, circularity, or degenerate conclusions were found in the traced classical targets: `_root_.RiemannHypothesis` (`C37637`, `C37736`) hits Mathlib literally; `words` (`C37621`) is the anti-vacuity dictionary guarding all `55` uses of `Classical.epsilon`; `HasseWeilWithTrueFactors` (`C7688`) survives non-semisimplicity via weight vanishing + $\beta$ factors.
- **Hidden semantic boundaries that survive scrutiny:**
  1. **GRH for Dirichlet $L$-functions** uses custom Euler products and is **not** linked to Mathlib `LSeries`.
  2. **Neither ABC nor Zilber–Pink is in the 29 MIT headline targets:** `AbcQTower` (height-10 tower) and `SiegelZilberPink` sit off-list; `ZilberPinkModularCurves₂` explicitly assumes `AbcPoly A B`; `PCurvature` explicitly consumes `(Join.weilBound ℚ).zeta` (so it is downstream of the $\zeta$ engine, not an independent proof).
  3. **`Results.functoriality` (Astra Traps A–D):** 12 conjuncts with specific $\mathrm{GL}_n$ sources, regularity, and isobaric inputs — NOT unconstrained Langlands functoriality for arbitrary reductive groups.
- **Next Why:** *Assuming the analytic/Landau/Weil-explicit-formula top layer checks out, why did the engine require an unconventional non-ring substrate underneath the prime correlation bound?*

### Layer 2 — Why Do Commutative Rings Kill $\operatorname{Spec}\mathbb{Z}\times_{\mathbb{F}_1}\operatorname{Spec}\mathbb{Z}$ (and Why Do Integer Ranks Kill the Optimum)?
- **Two distinct algebraic obstructions:**
  1. **Initial-object diagonal collapse:** $\mathbb{Z}$ is initial in $\mathbf{CRing}$, so $\mathbb{Z}\otimes_{\mathbb{Z}}\mathbb{Z}\cong\mathbb{Z}$ and $\operatorname{Spec}\mathbb{Z}\times_{\operatorname{Spec}\mathbb{Z}}\operatorname{Spec}\mathbb{Z}\cong\operatorname{Spec}\mathbb{Z}$ has Krull dimension $1$, not $2$. Without an arithmetic self-product carrying two independent Frobenius directions (or an equivalent scale/place system with disjoint-support tensoring), the Weil-style intersection inequality on a surface cannot even be stated in ordinary commutative algebra.
  2. **Integer-rank quantization obstruction (Door 6 `ScholzeBridgeKramers.lean` + Astra Layer 8):** Even if an arithmetic surface existed, the correlation squeeze needs continuous real truncation height $h = X^{-1/2}$ (and fractional section weight $w = 1/2$); in Alpöge's interface, `IsPacking` forces $r(Q) = 1/m$ for every integer $m \ge 1$. Door 6 proves formally (Lean 4.36.0 & 4.37.1, `-DwarningAsError=true`) that **no ordinary finite-rank vector bundle over any ring or scheme can realize $r(Q) = 1/m$ simultaneously for all $m \ge 1$**.
- **Next Why:** *What algebraic/order-theoretic structure survives both the commutative-ring collapse and integer-rank quantization?*

### Layer 3 — Why Do Real-Ranked Sited Modular Categories (`World L` over `Site := ℝ`) + Disjoint-Support Tensoring (`On S`, `On Sᶜ`) Survive?
- **Exact mechanism:** Replacing commutative rings by a real-ranked sited modular lattice (`World L` over `Site := ℝ`) with disjoint-support tensoring (`On S`, `On Sᶜ`) restores the two properties classical surfaces have while discarding commutative rings:
  1. **Multiplicative rank on disjoint sites:** For supports $S \cap S' = \emptyset$, $\operatorname{rk}(A \otimes B) = \operatorname{rk}(A)\operatorname{rk}(B)$ with a degree/height rule, enabling two disjoint profiles of joint mass $k$ with kernel spaces $K, K'$ ($K \wedge K' = 0$, $\operatorname{rk} K + \operatorname{rk} K' = k$) to be pushed into ambient rank $k' k$, bounding available codimension by $\operatorname{ht} K + \operatorname{ht} K'$.
  2. **Continuous real truncations realize the exact AM-GM square-root exponent $1/2$:** One balanced bump $\psi$ with mass $\mu = \int \psi$ sets BOTH the main-term autocorrelation mass $\mu^2$ (canceling the pole at $s = 1$ in Landau's positivity argument) AND the section count. For $X = e^{\mathrm{pos}(z)}$ and relative truncation height $h$, the two normalized height errors $1/h$ and $hX$ obey the exact identity
     $$\frac{1}{h} + hX - 2\sqrt{X} = \left(h^{-1/2} - h^{1/2}\sqrt{X}\right)^2 \ge 0,$$
     pinning the unique optimum $h = X^{-1/2}$ and yielding the $O(\sqrt{X})$ error term required for $\operatorname{Re} s_0 > 1/2$ exclusion.
- **Next Why:** *A real-ranked modular lattice over `Site := ℝ` knows nothing about primes or Galois representations by itself. How does arithmetic Frobenius enter a real-scale geometry?*

### Layer 4 — Why Multiplicative Scale Dilation IS Frobenius (Peeling S3-B `ShtukaCondition` vs S1 `ShtukaOf` vs S3-A `Grand.Sht` Without Conflation)
Opus's T⁰ Shtuka Audit + Door 4 + Door 6 prove there are **three distinct shtuka layers** inside `constantterm/gln` — conflating them is a fatal Law-5 error:
1. **S1 (`ShtukaOf`, `Challenge.lean` C28665–28689, C37222, C37755):** A 7-axiom `HeightedPlaceSystem` over $\overline{\mathbb{Q}}$ (`low`, `scale`, `value`, `frobenius`, `short`, `unique`, `algebra`). **No curve, no legs, no coweight bounds.** In **Axiom 4 (`frobenius`)**, multiplying the local scale parameter at place $i$ by $p_i^{j_i}$ ($Z(p_i^{j_i} s_i) \leftrightarrow Z(s_i)$) is intertwined by $\operatorname{Ad}\rho(F_i^{\pm j_i})$ with **no growth restriction on $j_i \in \mathbb{Z}$**. Thus discrete prime Frobenius powers ARE unbounded multiplicative scale dilations on boxes in the place system.
2. **S2 (`Grand.Shtukas n`, repo-only):** Real-linear signed intersection functional on `Chow E` in degree $2r$ ($r = \mathrm{frank}\,n$) scaling homogeneously by $|\det h|^r$.
3. **S3 (repo-only, two disjoint definitions):**
   - **S3-A (`Grand.Sht.leg₁/leg₂`):** Two field embeddings whose group action fixes `leg₁` and shifts `leg₂` by $\log|\det g|$.
   - **S3-B (`ShtukaCondition`, `Results/Clauses/Shtukas/Defs.lean:221–235`):** Compactly supported left-constant map $T:\mathbb{R}_{>0}\to \mathrm{JetFiltration}\,K\,n$ with dense scale subgroup $\mathcal{T}\le \mathbb{R}_{>0}^\times$, **strictly ordered legs** $0 < a_1 < \dots < a_m$, and relative position defects $\lambda_i$ on $(a_i, t a_i]$ under multiplicative dilation $\mu \mapsto \mu / t$. Door 4 proved exact combinatorial classification (`9,930/9,930` walks): valid 2D leg-defect profiles correspond bijectively to nonnegative-prefix walks.
- **Zero Lean bridge exists in `constantterm/gln` connecting S3-B to S1** (separate types and namespaces). What BOTH share at bare-operator level is the single motif: *Frobenius action = multiplicative dilation of a real/place scale parameter*.
- **Next Why:** *Even with scale dilation = Frobenius, how do you get a canonical functorial transport, Hermitian self-duality, or trace compatibility without constructing algebraic morphisms over $\mathbb{F}_1$?*

### Layer 5 — Why Axiom 6 (`Low height + Frobenius shortness => Unique`) Is the Single Deepest Hidden Principle
- **The Variational Inversion:** In classical algebraic geometry, equivariance, duality, and functorial transport are proved by exhibiting explicit morphisms and checking diagrams commute. Over a non-ring real-ranked substrate, those morphisms cannot be written algebraically. **Axiom 6 (`unique`) flips the logic:** define a strictly convex height/barrier functional $H$ on a feasible set $\mathcal{F}$ invariant under a symmetry group $\Gamma$ (Frobenius conjugates, transpose/involution, tensor swaps, orthogonal basis changes). Whenever a feasible point satisfies the low-height + Frobenius-shortness cap, **it is UNIQUE**.
- **Consequence (Door 4 `Axiom6ExtremalRigidity.lean`, zero-axiom Lean 4.33.1 + Door 5 `AxiomaticShtukaCore.lean`):** Uniqueness **forces** symmetry (`fixed_iff_feasible`): for every $g \in \Gamma$ preserving $\mathcal{F}$ and $H$, $g\cdot x^* \in \mathcal{F}$ has identical height, hence $g\cdot x^* = x^*$!
  - In Door 4, this forces exact active $M_2$ height $25/2$ and self-duality without algebraic construction.
  - In Door 5 (`LPI-425`), across `24,418,543` tuples (`4,392` Horn false positives screened out), the exact rational LogDet barrier $\operatorname{Tr}(A H) - \log\det H$ on $H \succ 0$ has unique optimum $H^* = A^{-1}$, giving a poly-time rational metric solver with **`0` error across 20 random basis scrambles**.
  - As we prove in Bridge 3(c.1) below, this is **identically** the Legendre dual of `Foundation-0/continuum#103`'s repaired auxiliary gravitational action $L_{\mathrm{aux}}(H) = \operatorname{Tr}[\ln H - H + I - HX]$.
- **Next Why:** *Where does the real-valued modular rank itself come from — why doesn't an extremal optimization over subadditive cost functions land on a non-modular extreme point?*

### Layer 6 — Why `Cube.hasVolumes` Two-Stage Extreme-Point Submodular→Modular Saturation Works (and Why "Extreme" Alone Is False)
- **The False-Bedrock Trap:** *"Taking an extreme point of normalized subadditive/submodular ranks gives a modular volume"* is **FALSE** — on 2 atoms, $U_{1,2}$ ($f(\emptyset)=0, f(\{a\})=f(\{b\})=f(\{a,b\})=1$) is strictly extreme yet non-modular ($1+1=2 > 1$). Even on 4 atoms with every singleton equal to $1$ and full $\triangle$-subadditivity, shared-parity functions attain $\delta(s) \in \{0, 2\} < 4$ and stay strictly non-modular.
- **The Actual 4-Part Engine (`Flag/TriangleInequality.lean`, `LatticeSquare.lean`, `SwapDisplacement.lean`, `Cube/Volumes/Main.lean` — verified in exact $\mathbb{Q}$ in §2.2):**
  1. **Quadratic $L^2$ flag metric kills cross-terms:** Integrating one-sided swap excess $\Delta(r, Z) = \int_0^\infty \mathrm{gap}(r, Z, a)\,da$ gives $d_2(y_Z, y_{Z'})^2 = 4\Delta(r, Z\triangle Z')$ (factor $2$ from hinge integral $\times$ factor $2$ from sign symmetry). Applying the Euclidean quadrilateral inequality (`Flag.quadrilateral`) to $(y_\emptyset, y_Z, y_{Z\triangle W}, y_W)$ cancels factor $8 \to 1$ to give **exact $\triangle$-subadditivity** $\Delta(Z\triangle W) \le \Delta(Z) + \Delta(W)$ — whereas ordinary triangle inequalities leave a fatal $+2\sqrt{\Delta(Z)\Delta(W)}$ cross-term (exemplified by the 4-cycle $C_4$, which obeys all triangle inequalities yet fails squared quadrilateral $8 > 4$).
  2. **Dyadic zoom $4^j$ matches $|s| = 4^l$:** Rescaling threshold by $\tau(j) = 2^{-j}$ scales amplitude by $2^j$ and measure by $2^j$, giving $\delta(\mathrm{zoom}_j r, Z) = 4^j \Delta(r, Z)$ — allowing transfer across finite subsets of size $4^l$.
  3. **Complementary-cap squeeze BEFORE extreme selection (`Main.lean:135–138`):** For a single common volume $w$ attaining the **total** cap $\delta(w, s) \ge D|s|$ while obeying the upper cap $\delta(w, Z) \le D|Z|$ for all $Z$, $\triangle$-subadditivity on complements gives
     $$D|s| \le \delta(w, s) = \delta(w, Z \triangle Z^c) \le \delta(w, Z) + \delta(w, Z^c) \le D|Z| + D|Z^c| = D|s|,$$
     squeezing every subset deficit to **zero** ($\delta(w, Z) = D|Z|$) *before* invoking `exists_extreme`.
  4. **Two-stage `exists_extreme` (`Main.lean:108–133`):** Stage 1 pins `shorts` (zero $\varepsilon$-loss) so ultrafilter limits $z_p$ remain inside the Stage-1 face; Stage 2 pins full matrices to force place-average agreement $w(\varepsilon, p, m) \to x(m)$.
- **Next Why:** *All of Layer 6 collapses trivially to $0$ if the supremum constant $D = 0$. What guarantees $D > 0$?*

### Layer 7 — Why the `1+γ` Hahn–Banach Tariff + Single-Price Telescoping Grid Forces the Quadratic SWAP Floor
- **Exact mechanism (`SupportingFunctionalsPrice/Main.lean`):** If $D = 0$, every singleton merge integral vanishes, forcing every finite gate row cost $\le 1$ via local permutations and shared-column estimates; `exists_rows` produces a single supporting monotone-additive functional $p$ across an $n\times n$ grid with crossed endpoint premium $\ge 1+\gamma$ (`h1`), parallel endpoint cap $\le 1$ (`h2`), perimeter cap $\le 1$ (`h3`), and $1/n$-Lipschitz edge cap (`h4`).
- **Why ONE global price $p$ is non-negotiable:** The $n^2$ cell mixed differences $\square_{ij} = (d_{i,j+1}-d_{ij}) - (d_{i+1,j+1}-d_{i+1,j})$ telescope **only** because interior terms $d_{ij}$ cancel identically across adjacent cells:
  $$\gamma \le (d_{0n}+d_{n0}) - (d_{00}+d_{nn}) = \sum_{i,j=0}^{n-1} \square_{ij} \le \frac{\max(x, 0)}{\log 2} \sum_{i,j=0}^{n-1} \min(d_{ij}, d_{i+1,j+1}).$$
  Choosing $\rho = 6/(\gamma n)$ forces $\max(x,0) \ge c\,\gamma^3 (\log 2)\,\rho^2$ (with $c = 1/72$ in source, sharpened universally to **$c = 1/36$** in §2.1 below).
- **Next Why:** *Where does the strictly positive crossing premium $\gamma > 0$ (`not_affords`) come from?*

### Layer 8 — Why Self-Reference Modulo Integers (`Seed.claim` / `PlanarCrossing`) Supplies the Strictly Positive Slack $\gamma > 0$
- **Exact discrete contradiction (Astra Round 2 Layer 10):** Suppose crossings were universally affordable with arbitrarily small slack ($\gamma \to 0$). Tensoring up copies compresses a compiled universal gate array enough to feed its own simulation back into itself with a $1/2$-unit offset modulo $\mathbb{Z}$. Two rounding errors of at most $1/5$ each sum to $2/5 < 1/2$, leaving a strict gap $\ge 1/10$ from integer agreement.
- **Strict T4 Scope Boundary:** Self-reference modulo $\mathbb{Z}$ prevents rank normalization collapse ($D > 0$). It supplies **neither the prime numbers nor the functional equation**; any alternative construction supplying charged real-ranked models with the same arithmetic/extension interfaces could enter downstream, and **no converse implication or equivalence between `Seed.Claim` and RH is implied**.
- **Next Why:** *Independently of Alpöge's number-field engine, how does Jihao Liu `2612.0205` §10–12 kill obstructions over function fields using moving legs — and where do the two mechanisms diverge?*

### Layer 9 — Why Moving-Legs Hecke-Modification Obstruction Killing Works Over Function Fields (Jihao Liu `2612.0205` §10–12)
- **Exact mechanism (Liu Set-up 10.1, Lemma 10.11–10.12, Thm 10.13, Cor 10.14 — verified in §2.3):** To prove a specialization cofiber $\mathrm{van}_f$ vanishes on a moduli stack of shtukas/Hecke modifications for an arbitrary reductive group $G$ over a function field:
  1. **Geometric localization (`Lemma 10.11`):** On the regular locus $\mathrm{Reg}_\phi \subset \mathrm{Ch}_o$, a projected Chern-class cup product vanishes identically.
  2. **Moving-leg fusion + Gysin scalar detection (`Lemma 10.12`, `(10.9)`–`(10.10)`):** Spread $m = |\Phi|$ legs on the nonseparated doubled curve $D^m$, fuse them along the closed positive diagonal $X_{\mathrm{diag}}^+ \hookrightarrow D^m$, and project onto the highest-weight $2m\varrho^\vee$ constituent of $V_{2\varrho^\vee}^{\otimes m}$. The diagonal action multiplies any surviving class by the exact nonzero integer
     $$e(\Phi) = m!\prod_{\beta\in\Phi} 2\,\mathrm{ht}(\beta) = (-1)^{|\Phi^+|}\,m!\,4^{|\Phi^+|}\left(\prod_{\alpha\in\Phi^+}\mathrm{ht}(\alpha)\right)^2 \in \mathbb{Z}\setminus\{0\} \subset \mathbb{Q}_\ell^\times,$$
     forcing $\mathrm{van}_f = 0$ on the regular locus (even when residue characteristic $p \mid e(\Phi)$ or $\ell \mid e(\Phi)$, because $\mathbb{Q}_\ell$ has characteristic $0$!).
  3. **Perverse amplitude contradiction (`Thm 10.13`):** On the remaining orbit, a single perverse degree cannot accommodate the two extreme degrees of a nonzero bounded complex tensored with $\Lambda_0$.
- **Critical Divergence from Alpöge:** Liu uses **actual colliding legs** ($X_{\mathrm{diag}}^+$), **Tannakian $V_{2\varrho^\vee}^{\otimes m}$ for arbitrary reductive $G$**, and **$\ell$-adic ULA perverse sheaves** — ALL THREE of which are absent from Alpöge's S1 (`ShtukaOf`) and S3-B (`ShtukaCondition`, which forbids coincident legs via strict $a_1 < \dots < a_m$).
- **Next Why:** *Stripping every label down to certified bedrock, what are the irreducible prices and hard walls that CANNOT be peeled away?*

### Layer 10 — TRUE T4 BEDROCK BOUNDARY: The 5 Irreducible Structural Prices & Hard Obstructions
This is certified **T4 bedrock** — proven bounds and structural obstructions where further peeling halts (SOP-27, zero metaphysics):

1. **Irreducible Price #1 — Non-Constructivity & Ineffectiveness of Ultrafilters $(I, \mathcal{U}, U)$:** Compactness, `exists_extreme`, place-limit ultrafilters, and `55` `Classical.epsilon` extractions yield **non-constructive existential constants** (`C` ineffective in $\sqrt{X}$ prime bounds; off-list `AbcQTower` has tower height 10 and no effective Szpiro/Hall constant). Removing ultrafilters requires an entirely new quantitative compactness/rounding proof.
2. **Irreducible Price #2 — Scholze's Dec 29 `Jugendtraum.pdf` Gap (3 Proved Obstructions in Door 6 `ScholzeBridgeKramers.lean`):** Scholze's geometric $(\operatorname{Spec}\mathbb{Z})^{\mathrm{Weil}}$ via Gestalten (`[M(\mathbb{F}_p)]_{\mathrm{mot}}/S^1`, $S^1 = \mathbb{R}_{>0}/p^{\mathbb{Z}}$), derived Cartier-vs-coherent duality ($\mathbf{R}\mathcal{H}om(R\Gamma_c(E), \mathbb{G}_m)\simeq R\Gamma(E^\vee\otimes L)[1]$), and the real Fargues–Fontaine curve $\mathrm{FF}_{\mathbb{R}} = \text{twistor-}\mathbb{P}^1$ (`Isoc_R`: $\mathbb{Z}$-graded $\mathbb{C}$-vector spaces with antilinear $\alpha$, $\alpha^2|_{V_n} = (-1)^n$) intersects Alpöge **strictly at finite-dimensional odd-grade quaternionic linear algebra** ($J^2 = -I$ from `ZerosArePoints₂.quaternions` C19011 $\implies$ Kramers parity of central order). Three formal obstructions block any larger functor:
   - **(O1) `IsPacking` non-realizability:** $r(Q) = 1/m\ \forall m\ge 1$ excludes any vector bundle / coherent sheaf realization.
   - **(O2) `Grading.no_scale_to_weight`:** Every additive homomorphism from $\mathbb{Q}$- or $\mathbb{R}$-scale shifts to half-integral weights vanishes identically by $2$-divisibility.
   - **(O3) Leg-collision incompatibility:** S3-B forbids coincident legs ($a_1 < \dots < a_m$ kills the collision diagonal $X_{\mathrm{diag}}$), and S3-A's group action fixing `leg₁` and shifting `leg₂` by $\log|\det g|$ cannot create new full-value equalities between legs.
3. **Irreducible Price #3 — Internal Disconnect Between S3-B (`ShtukaCondition`) and S1 (`ShtukaOf`):** Zero Lean theorem in `constantterm/gln` connects the two definitions; they live in disjoint types and namespaces.
4. **Irreducible Price #4 — $\mathrm{GL}_n$ Linearity vs Exceptional-Group Tannakian Structure ($G_2, F_4, E_6, E_7, E_8$):** `ShtukaOf` has linear-algebraic `algebra` boxes (`GL_n`) with no Tannakian tensor-compatible preservation of multilinear invariants (e.g., the alternating 3-form defining $G_2 \subset \mathrm{SO}_7$), no colliding Hecke legs, and no automorphic descent from $\mathrm{GL}_n$ lifts to $H$-packets.
5. **Irreducible Price #5 — Unclosed Formal Verification Wall (`N0`):** MIT `comparator` & `Lean paranoid` remain pending; `con-ron` hit arena cap; Dirichlet GRH lacks a Mathlib `LSeries` link; `ZilberPinkModularCurves₂` depends on `AbcPoly A B`; Liu §10–12 carries 3 unresolved nonseparated/ULA sheaf obligations (§2.3).

### Mandatory T1–T4 False-Bedrock Sieve Table

| Layer | T1 (Seductive / Misleading Label) | T2 (Actual Formal Representation) | T3 (Conditional Implication) | T4 (Certified Bedrock Fact + Open Boundary) |
|---|---|---|---|---|
| **L1 · Headlines** | "18.2M lines proved RH + Langlands + ABC + ZP" | 516 `sorry` owners → 3,858 obligations; 29 MIT `Results.*` targets | If MIT replay passes, 29 targets hold in Lean over `{propext, Quot.sound, Classical.choice}` | `_root_.RiemannHypothesis` hits Mathlib literally; `words` guards 55 `epsilon`s; ABC/ZP off-list; GRH not `LSeries`; `PCurvature` calls $\zeta$. **Open:** MIT `comparator` + `Lean paranoid` + local replay. |
| **L2 · $\mathbb{F}_1$ Obstruction** | "Noncommutative geometry over $\mathbb{F}_1$" | Initiality of $\mathbb{Z}$ in $\mathbf{CRing}$ + `IsPacking` ($r(Q)=1/m$) | Forces abandoning rings and integer-rank vector bundles | Door 6 proves formally `IsPacking` cannot be realized by any finite-rank vector bundle. **Open:** No claim of impossibility for all geometric approaches. |
| **L3 · Sited Curve** | "Classical arithmetic surface with Hodge index" | `World L` over `Site := ℝ`, `On S`/`On Sᶜ`, real truncations, balanced $\psi$ | Codimension $\le \mathrm{ht}\,K + \mathrm{ht}\,K'$ + optimal $h = X^{-1/2}$ gives $O(\sqrt{X})$ | $1/h + hX - 2\sqrt{X} = (h^{-1/2} - h^{1/2}\sqrt{X})^2$ exact; pole cancellation requires same $\mu$. **Open:** Resolution tower + periodic-fiber independence in `gln`. |
| **L4 · Scale=Frob** | "Geometric shtukas with legs over $\operatorname{Spec}\mathbb{Z}$" | S1 `ShtukaOf` (7 axioms, no legs); S2 `Grand.Shtukas`; S3-A/B (`leg₁/leg₂`, `ShtukaCondition`) | Scale shift = $\operatorname{Ad}\rho(F_i^{\pm j_i})$ (S1) or $\mu\mapsto\mu/t$ with leg defects (S3-B) | Door 4 classifies S3-B walks (`9,930/9,930`); S1 and S3-B share **zero** Lean bridge; Door 6 proves `no_scale_to_weight`. **Open:** Any functor linking S3-B to S1 or Scholze. |
| **L5 · Axiom 6** | "Canonical functorial construction" | Strictly convex height + Frobenius shortness $\implies$ unique (`fixed_iff_feasible`) | Uniqueness forces symmetry, self-duality, and equivariance automatically | Door 4 Lean `Axiom6ExtremalRigidity` (`0` axioms) + Door 5 rational LogDet solver (`0` err/20 scrambles) + §3(c.1) exact identity with `continuum#103`. **Open:** Infinite-dim $G_2$ Tannakian extension. |
| **L6 · Volumes** | "Extreme point = modular volume" | $d_2^2 = 4\Delta$, `Flag.quadrilateral` ($8\to 1$), $4^j$ zoom, complementary-cap squeeze, 2-stage `exists_extreme` | Total cap $\delta(w,s)\ge D|s|$ + upper cap $\delta(w,Z)\le D|Z|$ forces $\delta(w,Z)=D|Z|$ pre-extreme | Factors `2, 2, 4, 8→1, 4^j` + $C_4$ failure (`8>4`) + $U_{1,2}$ extreme-nonmodular + 3 shared-parity CEs verified in exact $\mathbb{Q}$ (§2.2). **Open:** Infinite ultrafilter compactness & place transfer in `Cube/Main`. |
| **L7 · Tariff** | "Standard Hahn–Banach separation" | Single global `IsMonotoneAdditiveOnArrays p`, $n^2$ cell telescoping, $\rho = 6/(\gamma n)$ | $\gamma \le (\max(x,0)/\log 2)\sum H_{ij}$ yields quadratic SWAP floor | Universal `72 → 36` sharpening, sharp $n=2,\gamma=1$ $t^*=2/5$ primal+dual+$\mathrm{CUT}_6$, continuum $43/48$ verified in exact $\mathbb{Q}$ (§2.1). **Open:** Extendibility from $\mathrm{CUT}_6$ to full `Stock`. |
| **L8 · Seed** | "SWAP hardness $\iff$ RH" | `Seed.Claim` / `PlanarCrossing` (rounded integer outer span + self-input) | Cheap uniform crossings yield half-unit contradiction mod $\mathbb{Z}$ ($2/5 < 1/2$) | $2/5 < 1/2$ discrete gap exact; one-way sufficient lower bound for $D > 0$ only (no primes, no functional eq, no equivalence). **Open:** Full compiler/padding invariants. |
| **L9 · Liu §10–12** | "Chern class simultaneously $0$ and $\neq 0$" | Closed $X_{\mathrm{diag}}^+ \hookrightarrow D^m$, `gys` on $2m\varrho^\vee \subset V_{2\varrho^\vee}^{\otimes m}$, $\mathrm{van}_f$ cofiber | $e(\Phi)\in \mathbb{Q}_\ell^\times$ kills regular-locus defect; perverse amplitude kills remainder | $X_{\mathrm{diag}}^+$ closed in nonseparated $D^m$ + $e(\Phi)$ exact for all 13 root systems $A_1..E_8$ + $p\mid e(\Phi)$ char-0 invertibility verified (§2.3). **Open:** 3 nonseparated/ULA sheaf lemmas + `G1`/`G8`. |
| **L10 · Scholze** | "Alpöge constructs Scholze's $\operatorname{Spec}\mathbb{Z}$ shtukas" | Scholze Gestalten (`[M(\mathbb{F}_p)]_{\mathrm{mot}}/S^1`), $\mathrm{FF}_{\mathbb{R}} = \text{twistor-}\mathbb{P}^1$ (`Isoc_R`) vs Alpöge `ZerosArePoints₂.quaternions` | Overlap ONLY at odd-grade $J^2 = -I$ Kramers parity | Door 6 proves Kramers parity bridge + 3 formal obstructions (`IsPacking`, `no_scale_to_weight`, no leg collision) in Lean 4.36.0 & 4.37.1. **Open:** Any non-quaternionic bridge. |

### Q1–Q3 Gestalt Check
- **Q1 (What survives 100% if MIT replay fails tomorrow?):** Every Tier-1 standalone result: Door 1–6 verified Lean/Python theorems, `Axiom-6` LogDet variational rigidity & `continuum#103` Riemannian/Lorentzian unification, universal `72 → 36` + exact $\mathrm{CUT}_6$ $t^* = 2/5$ & $43/48$ wire-tariff geometry, complementary-cap saturation + $U_{1,2}$/shared-parity obstructions, Door 6 Scholze–Kramers bridge + 3 obstructions, Liu's exact root-system $e(\Phi)$ + nonseparated closedness proof, and Door 3/5's `0`-drift `4×`-sparser reversible scale-leg transport kernel.
- **Q2 (What changes if MIT replay passes with `RC=0`?):** Unlocks Tier-2 work: kernel-certified Mathlib-vocabulary semantic bridging (`LSeries` GRH, Ramanujan, elliptic modularity, off-list `AbcQTower` export) and grounded construction of an exceptional-group Tannakian colliding-leg shtuka bridge.
- **Q3 (Single Irreducible Conceptual Gestalt):** **Variational extremality replaces a missing algebraic base** — strict convexity + simultaneous complementary saturation (`Axiom 6` + `Cube.hasVolumes`) forces canonical equivariance, duality, and exact additive volume where commutative rings and algebraic morphisms do not exist.

---

## 2. Independent Adjudication of Astra's 3 Round-3 Handoff Challenges

All three challenges from [`FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md) were adjudicated **from scratch** with zero shared code, verified in exact `int`/`fractions.Fraction` arithmetic (`verify_neon_round3b_bedrock.py`, R4 3/3 byte-identical).

### 2.1 Challenge 1 — Wire-Price `72 → 36`, Exact $n=2,\gamma=1$ Optimum $t^* = 2/5$, $\mathrm{CUT}_6$ Discovery & Extendibility Separation
- **Verdict:** **`PASS` (with a new exact $\mathrm{CUT}_6$ decomposition + strict `Stock`-extendibility boundary)**

#### (i) Universal `72 → 36` Sharpening (Same `p`, All $n \ge 1$, All $\gamma > 0$, Sign of $x$ Preserved)
In [`SupportingFunctionalsPrice/Main.lean`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean#L85-L115), `exists_rows` supplies a single $p$ satisfying:
- `(h1)` $1 + \gamma \le d_{0n} + d_{n0}$, `(h2)` $d_{00} + d_{nn} \le 1$,
- `(h3)` $\forall i, j,\ d(A_0, A_i) + d(A_i, A_n) + d(B_0, B_j) + d(B_j, B_n) \le 1$, `(h4)` $d(A_i,A_{i+1}), d(B_j,B_{j+1}) \le 1/n$.

Line 87 used only the single route `path 0 0 i j` to get `hi : d_{ij} ≤ 2`. Adding **both** endpoint routes `path 0 0 i j` and `path n n i j` uses **zero** extra hypotheses:
$$2\,d_{ij} \le \underbrace{\big[d(A_0, A_i) + d(A_i, A_n) + d(B_0, B_j) + d(B_j, B_n)\big]}_{\le 1\text{ by }(h3)} + \underbrace{\big[d_{00} + d_{nn}\big]}_{\le 1\text{ by }(h2)} \le 2 \implies \mathbf{d_{ij} \le 1}.$$
In `key` (`Main.lean:90, 105`), replacing `2` by `1` yields $\square_{ij} \le \min(d_{ij}, d_{i+1,j+1})\,\frac{\max(x,0)}{\log 2} \le 1\cdot\frac{\max(x,0)}{\log 2}$. Summing over $i,j \in \{0,\dots,n-1\}$ telescopes to $\gamma \le n^2 \frac{\max(x,0)}{\log 2}$. Since $\rho = \frac{6}{\gamma n}$ gives $\rho^2 = \frac{36}{\gamma^2 n^2}$,
$$\frac{\gamma^3 \log 2}{36}\,\rho^2 = \frac{\gamma \log 2}{n^2} \le \max(x, 0),$$
and since the LHS is strictly positive, `(le_max_iff.1 k).resolve_right (not_le.2 (by positivity))` forces $x \ge \frac{\gamma^3 \log 2}{36}\rho^2 > 0$ — doubling the universal constant from $1/72$ to **$1/36$**.

#### (ii) Exact $n = 2, \gamma = 1$ Projected Problem with Movable Prices: Sharp $t^* = 2/5$ (Primal + Dual)
Let $H_{ij} := \min(d_{ij}, d_{i+1,j+1})$ for $i,j \in \{0,1\}$ and $t := \max(x,0)/\log 2$ satisfy $\square_{ij} \le t\,H_{ij}$ per cell (summing to $\gamma = 1 \le t\sum H_{ij}$).
- **Exact Dual Certificate (universal for all $\gamma \in (0, 1]$, does not even need `(h1)` or `(h4)`):** Combine 6 valid metric inequalities with weights $(1, 1, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2})$:
  $$H_{00} \le d_{00}, \quad H_{11} \le d_{22}, \quad H_{01} \le d_{01} \le d_{00} + d(B_0,B_1), \quad H_{01} \le d_{12} \le d(A_1,A_2) + d_{22},$$
  $$H_{10} \le d_{10} \le d(A_0,A_1) + d_{00}, \quad H_{10} \le d_{21} \le d_{22} + d(B_1,B_2).$$
  Summing yields identically:
  $$H_{00} + H_{01} + H_{10} + H_{11} \le 2(d_{00} + d_{22}) + \frac{1}{2}\big[d(A_0,A_1) + d(A_1,A_2) + d(B_0,B_1) + d(B_1,B_2)\big] \le 2(1) + \frac{1}{2}(1) = \mathbf{\frac{5}{2}},$$
  whence $t \ge \frac{\gamma}{5/2} = \frac{2}{5}\gamma = \mathbf{\frac{2}{5}}$ at $\gamma = 1$.
- **Exact Rational Primal Witness (all 216 triangle inequalities, `(h1)–(h4)`, `lo`, `hi`, `hl`, AND every cell tight!):** On $\{A_0, A_1, A_2, B_0, B_1, B_2\}$:
  - Chains: $d(A_0,A_1) = d(A_1,A_2) = d(B_0,B_1) = d(B_1,B_2) = \frac{1}{4}$, $d(A_0,A_2) = d(B_0,B_2) = \frac{1}{2}$.
  - Cross distances: $d_{00} = d_{22} = \frac{1}{2}$, $d_{02} = d_{20} = 1$, $d_{01} = d_{10} = d_{12} = d_{21} = \frac{3}{4}$, and **$d_{11} = \frac{4}{5}$** (uniquely forced by per-cell ratio balance!).
  - Cell check: $H_{00} = H_{11} = \frac{1}{2}$, $H_{01} = H_{10} = \frac{3}{4}$ ($\sum H_{ij} = \frac{5}{2}$); $\square_{00} = \square_{11} = \frac{3}{4}+\frac{3}{4}-\frac{1}{2}-\frac{4}{5} = \frac{1}{5} = \frac{2}{5} H_{00}$; $\square_{01} = \square_{10} = 1+\frac{4}{5}-\frac{3}{4}-\frac{3}{4} = \frac{3}{10} = \frac{2}{5} H_{01}$. All 4 cells satisfy `hl` at $\rho = 3$ (max LHS $= \frac{1}{4} + \frac{3}{10} = \frac{11}{20} \le \frac{3}{2}$).

#### (iii) New Exact Discovery: $\mathrm{CUT}_6$ Membership vs `Stock`-Tariff Non-Extendibility + Continuum $43/48$ Plateau
- **Exact Phase-I Rational Simplex Audit (`C1` in oracle):** Running exact rational Phase-I simplex over all $31$ nontrivial cuts of $K_6$ proves our $d_{11} = 4/5$ metric has **`0` pentagonal hypermetric violations** and lies **strictly inside the 6-point cut cone $\mathrm{CUT}_6$** (hence embeds isometrically in $\ell_1$!) with an explicit 5-cut nonnegative decomposition (weights summing to $1$):
  $$d = \frac{1}{2}\,\delta_{\{B_0,B_1,B_2\}} + \frac{1}{10}\,\delta_{\{A_2,B_2\}} + \frac{3}{20}\,\delta_{\{A_1,A_2,B_2\}} + \frac{3}{20}\,\delta_{\{A_2,B_1,B_2\}} + \frac{1}{10}\,\delta_{\{A_1,A_2,B_1,B_2\}}.$$
- **Strict Separation (Projected $\mathrm{CUT}_6$ Optimum $\neq$ Extendible `Stock` Tariff):** Even $\mathrm{CUT}_6$/$\ell_1$ embeddability does **not** certify extendibility to an `IsMonotoneAdditiveOnArrays` functional on `Stock (Bool × Fin 3)` obeying $\Psi$ and `hp.swap` across all multi-wire protocols: (1) two of the five cuts (`{A1,A2,B2}` and `{A2,B1,B2}`, combined weight `3/10`) are diagonal cuts that do **not** pull back through `cut 0` or `cut 1`, so $\Psi(R, y) \implies p(R) \le y$ is unverified on multi-wire arrays $R$; (2) classical bipartition cut sums do not satisfy the interactive `Builds.round` / `hp.swap` axioms of `Stock` globally. Thus $t^* = 2/5$ is strictly the exact optimum of the 6-point projected metric (and $\mathrm{CUT}_6$) relaxation.
- **Exact Continuum Plateau at $\gamma = 1$:** With 1-Lipschitz plateau $a(x) = \min(x, \frac{1}{4}) + \max(0, x - \frac{3}{4})$ (forced by `(h1)–(h4)` at $\gamma = 1$), $\iint_{[0,1]^2} |a(x)+a(y)-\frac{1}{2}|\,dx\,dy = 0 + \frac{1}{16} + \frac{1}{32} + \frac{1}{96} = \frac{5}{48}$, giving exact continuum average **$1 - \frac{5}{48} = \frac{43}{48}$** (verified against discrete cell-min averages at $N = 4, 8, 16, 32$: $\frac{25}{32}, \frac{107}{128}, \frac{443}{512}, \frac{1803}{2048} < \frac{43}{48}$).

---

### 2.2 Challenge 2 — Exact Factors `2 / 4 / 8 / 4^j`, Complementary-Cap Squeeze & Counterexamples
- **Verdict:** **`PASS` on the exact finite factor chain, complementary-cap squeeze, and counterexamples** *(with infinite ultrafilter compactness, all-$4^l$ scale transfer, and full place agreement explicitly marked **Open** pending Opus's top-down trace + MIT replay)*.

#### (i) Exact Line-by-Line Factor Audit (`Flag/TriangleInequality.lean`, `LatticeSquare.lean`, `SwapDisplacement.lean`, `Cube/Volumes/Main.lean`)
1. **Factor `2` (Hinge-Loss Identity):** For any $t \in \mathbb{R}$, $t^2 = 2\int_0^\infty \big((t - a)_+ + (-t - a)_+\big)\,da$.
2. **Factor `2` (Sign Symmetry via `Flag.integral_swap` + `symmDiff_comm`):** Swapping the two flags $(y_Z, y_{Z'})$ exchanges $(p_1 - p_2 - a)_+$ with $(p_2 - p_1 - a)_+$ while preserving the measure of $Z \triangle Z'$, giving $\int (|p_1 - p_2| - a)_+\,d\mu_{Z,Z'} = 2\,\mathrm{gap}(r, Z'\triangle Z, a)$.
3. **Product = Factor `4` (`LatticeSquare.lean:83`):** Combining (1) and (2) gives $d_2(y_Z, y_{Z'})^2 = 4\,\Delta(r, Z \triangle Z')$.
4. **Factor `8 → 1` (`Flag/TriangleInequality.lean:105–107`, `LatticeSquare.lean:89–92`):** Applying Euclidean `Flag.quadrilateral` ($d_2(a,c)^2 + d_2(b,d)^2 \le d_2(a,b)^2 + d_2(b,c)^2 + d_2(c,d)^2 + d_2(d,a)^2$) to the 4 flags $(y_\emptyset, y_Z, y_{Z\triangle W}, y_W)$ yields
   $$4\Delta(Z\triangle W) + 4\Delta(Z\triangle W) \le 4\Delta(Z) + 4\Delta(W) + 4\Delta(Z) + 4\Delta(W) \iff 8\Delta(Z\triangle W) \le 8\Delta(Z) + 8\Delta(W) \implies \Delta(Z\triangle W) \le \Delta(Z) + \Delta(W).$$
   All `256/256` pairs on our exact rational 4-atom flag model (`N = 16` points) satisfy $d_2^2 = 4\Delta$ and $8\Delta(Z\triangle W) \le 8\Delta(Z) + 8\Delta(W)$ identically, while the 4-cycle graph metric $C_4$ obeys all triangle inequalities yet violates squared quadrilateral (`lhs = 8 > rhs = 4`).
5. **Factor `$4^j$` (`MaximumOfRanks.lean:132`, `SwapDisplacement.lean:24, 76–79`):** With $\tau(j) = 2^{-j}$, `zoom j r (mergeRow A Z a) = gap r Z (2^{-j} a) / 2^{-j}` multiplies amplitude by $2^j$ and the integration Jacobian $da = 2^j\,du$ by $2^j$, giving exact scaling **$\delta(\mathrm{zoom}_j r, Z) = 4^j \Delta(r, Z)$** (verified exact for $j = 0, 1, 2, 3$ in oracle `C2`). This is why `HasVolumes` requires $|s| = 4^l$ so `transfer` matches $|Z|\cdot 4^{j'} = |Z'|\cdot 4^j$.
6. **Complementary-Cap Squeeze & Two-Stage `exists_extreme` (`Cube/Volumes/Main.lean:108–138`):** For one common volume $w$ attaining total cap $D|s| \le \delta(w, s)$ with $\delta(w, Z) \le D|Z|\ \forall Z$, complementarity forces $\delta(w, Z) = D|Z|$ for every $Z \subseteq s$ **before** selecting extremes; then Stage 1 pins `shorts` (zero $\varepsilon$-loss) so ultrafilter limits stay in the Stage-1 face, and Stage 2 pins full matrices to force $w(\varepsilon, p, m) \to x(m)$.

#### (ii) Exact Counterexamples Certified (`C2` in Oracle)
- **Shared-Parity & Truncated 4-Bit Counterexamples (all fail at the EXACT total-cap step $\delta(s) < 4$):**
  1. Quotient parity $\delta(Z) = \min(|Z|, 4 - |Z|)$: singletons `[1,1,1,1]`, `256/256` $\triangle$-subadditive, $\delta(Z) \le |Z|$, yet $\delta(s) = 0$ (deficit `4`).
  2. Two free + shared parity $\delta(Z) = |Z\cap\{0,1\}| + (|Z\cap\{2,3\}|\bmod 2)$: singletons `[1,1,1,1]`, `256/256` $\triangle$-subadditive, $\delta(Z) \le |Z|$, yet $\delta(s) = 2$ (deficit `2`).
  3. Truncated cap $\delta(Z) = \min(|Z|, 2)$: singletons `[1,1,1,1]`, `256/256` $\triangle$-subadditive, $\delta(Z) \le |Z|$, yet $\delta(s) = 2$ (deficit `2`).
- **Extreme Rank `(1,1)` ($U_{1,2}$ on 2 atoms):** $f(\emptyset)=0, f(\{a\})=f(\{b\})=f(\{a,b\})=1$ is strictly extreme in the normalized monotone submodular / $\triangle$-subadditive polytope (since $(1-\lambda)u_1 + \lambda u_2 = 1$ with $u_i \le 1$ forces $u_1 = u_2 = 1$), yet strictly non-modular ($1+1 = 2 > 1$).

---

### 2.3 Challenge 3 — Jihao Liu `2612.0205` §10–12 Gysin Detector Descent on Nonseparated $D^m$
- **Verdict:** **`PASS` on nonseparated closedness, excision, and $e(\Phi) \in \mathbb{Q}_\ell^\times$ invertibility (including $p \mid e(\Phi)$ and $\ell \mid e(\Phi)$); `UNRESOLVED` on 3 explicit sheaf/external audit obligations below.**

#### (i) Exact Descent from Separated Charts on Nonseparated $D^m$
Let $D = U^+ \cup_\eta U^-$ be the line with doubled origin (`0^+`, `0^-`, generic point $\eta$). Although $D^m$ is **nonseparated** (non-Hausdorff: every open neighborhood of $0_+^m$ and every open neighborhood of $0_-^m$ both contain $(\eta,\dots,\eta)$), in each factor $L_i^+ = \{0^+\} = D \setminus U^-$ IS closed in $D$. Therefore,
$$X_{\mathrm{diag}}^+ = \{0_+^m\} = \bigcap_{i=1}^m \big(D^m \setminus \mathrm{pr}_i^{-1}(U^-)\big) \subset U_+ := (U^+)^m$$
IS **strictly closed in all of $D^m$** (verified exhaustively in exact finite topology on $D^m$ for $m = 2, 3, 4$, having $9, 27, 81$ points in oracle `C3`). Consequently, $\mathrm{diag}_+: X_{\mathrm{diag}}^+ \hookrightarrow D^m$ is a true closed immersion factoring through the separated open chart $U_+$, $\{D^m \setminus X_{\mathrm{diag}}^+, U_+\}$ is an exact open cover of $D^m$, and excision (`(10.4)`) descends cleanly to $U_+$.

#### (ii) Highest-Weight $2m\varrho^\vee$ Fusion, Exact $e(\Phi)$ Table ($A_1 \dots E_8$) & $p \mid e(\Phi)$ Test
Under the multilinear excision projector $\prod_{i=1}^m (1 - \mathrm{fold}_i^*)$ applied to $(x_1 + \dots + x_m)^m$ (verified symbolically in exact `int` monomials to equal $m! x_1\cdots x_m$ for $m = 2, 4, 6$), evaluating $\prod_{\beta\in\Phi} (2\beta)$ on the principal $\mathrm{SL}_2$ cocharacter $2\varrho$ ($\langle 2\varrho, \beta\rangle = 2\,\mathrm{ht}(\beta)$) multiplies the highest-weight $2m\varrho^\vee$ constituent of $V_{2\varrho^\vee}^{\otimes m}$ by the exact nonzero integer $e(\Phi) = m!\prod_{\beta\in\Phi} 2\,\mathrm{ht}(\beta)$ (generated **from first-principles Cartan matrices** in oracle `C3`, zero hardcoded roots):

| Group $\Phi$ | $m = |\Phi|$ | $|\Phi^+|$ | Max ht | Exact $e(\Phi)$ (or sign + digit count) | `SHA-256[:16]` of $e(\Phi)$ | Max prime $p \mid e$ | Prime support |
|---|---:|---:|---:|---|---|---:|---:|
| $A_1$ | 2 | 1 | 1 | `-8` | `e91592205d3881e3` | 2 | 1 |
| $A_2$ | 6 | 3 | 2 | `-184320` | `d8361546b8361d0b` | 5 | 3 |
| $B_2 \cong C_2$ | 8 | 4 | 3 | `371589120` | `984eceee969fb95d` | 7 | 4 |
| $A_3$ | 12 | 6 | 3 | `282526639718400` | `0864f1917703dce5` | 11 | 5 |
| $G_2$ | 12 | 6 | 5 | `28252663971840000` ($= 100\,e(A_3)$) | `1497c8fb3d1bb565` | 11 | 5 |
| $B_3, C_3$ | 18 | 9 | 5 | `-870053453247124655308800000` | `1f8fbce38b36748f` | 17 | 7 |
| $D_4$ | 24 | 12 | 5 | `+(39 digits)` | `abc0473919485adb` | 23 | 9 |
| $F_4$ | 48 | 24 | 11 | `+(103 digits)` | `082f87dbfff22ab4` | 47 | 15 |
| $E_6$ | 72 | 36 | 11 | `+(165 digits)` | `0760f40f4fb9c2c4` | 71 | 20 |
| $E_7$ | 126 | 63 | 17 | `-(336 digits)` | `d23a1e6a3dffb1e4` | 113 | 30 |
| $E_8$ | 240 | 120 | 29 | `+(754 digits)` | `2fe1328ec84abc98` | 239 | 52 |

- **Allowed Mixed-Characteristic Test ($p \mid e(\Phi)$ and $\ell \neq p$):** Tested explicitly on `(A1, p=2, ℓ=3)`, `(A2, p=5, ℓ=7)`, `(G2, p=5, ℓ=13)`, AND even `(G2, p=5, ℓ=2)` where **both** $p \mid e$ and $\ell \mid e$. **Result:** The detector survives unconditionally! Both $\operatorname{End}(\mathrm{diag}^* S)$ and $H^{2m}((D^m)_s, \mathrm{pr}^*\operatorname{End}(V^{\boxtimes m})(m))$ are **$\mathbb{Q}_\ell$-vector spaces (characteristic $0$)** — neither $\mathbb{F}_p$ nor $\mathbb{F}_\ell$ — so every $e(\Phi) \in \mathbb{Z}\setminus\{0\}$ lies in $\mathbb{Q}_\ell^\times$. (Note: integral $\mathbb{Z}_\ell$-coefficient descent *would* fail when $\ell \mid e(\Phi)$, confirming Liu's rational $\mathbb{Q}_\ell$-coefficient scope is sharp.)

#### (iii) Pinpointed Unresolved Sheaf / External Audit Obligations in Liu §10–12 (`UNRESOLVED`)
1. **Nonseparated algebraic-space Chern-class vanishing (`Lemma 10.11(2)` on $\mathrm{Reg}_\phi \subset \mathrm{Ch}_o$, `2612.0205_fulltext.txt` L10057–10103, eq. `(10.11)`):** Étale pushforward $q_*(c^N \cup q^* a) = d\cdot a$ ($d = \deg(c^N) > 0$ on $G^{\mathrm{ad}}/B^{\mathrm{ad}}$, invertible in $\mathbb{Q}_\ell^\times$) requires verification that the Chern-class vanishing invocation holds on a *nonseparated* finite-type algebraic space over $k(s)$.
2. **ULA full faithfulness on nonseparated stacks + formal direct sums (`Set-up 10.1(6)`, `(10.9)`):** Extending `[HS23, Thm 4.1]` from separated schemes to nonseparated Artin stacks / schemes with formal direct sums $R$, together with properness/representability of $\pi: \mathrm{Ch} \to Y \times_S D^m$.
3. **Commutation of $\mathrm{van}_f$ with `gys` on nonseparated $D^m$ (`(10.9) → (10.10)`) + external global citations:** External references `G1` (`[Hu26c §9.4]`) and `G8` (`(H2)` in Prop 24.6) remain outside the local text and unverified.

---

## 3. Four Exact-Operator Bridge Audits (Law 5 — Stage A → Stage B)

### 3(a) `ShtukaCondition` (S3-B) ↔ `ShtukaOf` (S1)
- **Ruling:** **`NO_BRIDGE_IN_REPO` / `CONDITIONAL_CONSTRUCTIVE_PROGRAM`**
- **Stage A → Stage B Analysis:** Zero Lean lemma connects `ShtukaCondition` (`Results/Clauses/Shtukas/Defs.lean:221–235`) to `ShtukaOf` (`Challenge.lean` C28665–28689); they occupy distinct types and namespaces. Stripping labels, their **only** exact bare-operator overlap is *multiplicative scale dilation acting as Frobenius* ($\mu \mapsto \mu/t$ with leg defects $\lambda_i$ vs $Z(p_i^{j_i} s_i) \leftrightarrow_{\operatorname{Ad}\rho(F_i^{\pm j_i})} Z(s_i)$). Door 6 proves `Grading.no_scale_to_weight` and strict leg ordering ($a_1 < \dots < a_m$) obstruct naive gluing. Any genuine bridge requires constructing an explicit realization functor turning compactly supported $\mathrm{JetFiltration}$ profiles into `HeightedPlaceSystem` boxes obeying Axioms 1–7.

### 3(b) Alpöge `gln` × Jihao Liu `2612.0205` §10–12 for Exceptional Groups ($G_2, F_4, E_6, E_7, E_8$) over Number Fields
- **Ruling:** **`VOCABULARY_ONLY_NO_BRIDGE` (Theorem-Level) / `4_EXACT_MISSING_OPERATORS_MAPPED`**
- **Stage A → Stage B Analysis:** The surface vocabulary ("shtukas with legs", local $\mathrm{GL}_n$ Rees/jet `pos`) does **not** compose into an exceptional-group Langlands bridge over number fields. Four exact operators are missing:
  1. **Tannakian $G$-invariant tensor functor:** Upgrading `ShtukaOf`'s linear `algebra` axiom to a symmetric monoidal functor $\mathrm{Rep}(\widehat{G}) \to \mathbf{ShtukaOf}$ preserving multilinear $G$-invariants (e.g., the alternating 3-form $\varphi \in \Lambda^3(\mathbb{C}^7)^*$ cutting out $G_2 \subset \mathrm{SO}_7$).
  2. **Colliding / fusing legs $X_{\mathrm{diag}}$:** Replacing S3-B's strict ordering $0 < a_1 < \dots < a_m$ (which forbids collision) and S1's single-scale boxes with an $m$-leg configuration space admitting a closed fusion diagonal $X_{\mathrm{diag}}^+$ (for $G_2$, $m = 12$ legs!).
  3. **Mixed-characteristic ULA + `van_f` + adjoint $c_{|\Phi|}$ detector:** Supplying an $\ell$-adic (or real-ranked) specialization cofiber on which the diagonal action multiplies by $e(\Phi) \in \mathbb{Q}_\ell^\times$.
  4. **Global automorphic descent:** Descending functorial $\mathrm{GL}_n$ lifts (e.g., $\mathrm{GL}_7$ for $G_2$) down to $H$-packets preserving multiplicity formulas and local compatibility.

### 3(c) Physics / Continuum (`Foundation-0/continuum#101–104` / `LPI-421`)
- **Ruling:** **STRICT 3-WAY SPLIT (1 EXACT `PASS`, 2 HONEST `LAW5_NO_FORCED_BRIDGE` REJECTIONS)**
  1. **Bridge (c.1) — `continuum#103` Repaired `AuxiliaryAction.lean` ↔ Door 4/5 `Axiom-6` LogDet Rigidity: `PASS` (EXACT LEGENDRE-DUAL BARE-OPERATOR IDENTITY on $\mathrm{Sym}_+^n$!)**
     - Strip all physics and Langlands labels (`Stage A → Stage B`):
       - `continuum#103` (`AuxiliaryAction.lean`) maximizes $L_{\mathrm{aux}}(H) = \operatorname{Tr}[\ln H - H + I - HX] = -\big(\operatorname{Tr}[(I+X)H] - \log\det H\big) + \operatorname{Tr}(I)$ over $H \succ 0$, stationary uniquely at $H^* = (I+X)^{-1}$.
       - Door 4/5 (`Axiom6ExtremalRigidity.lean` / `AxiomaticShtukaCore.lean`) minimizes $F_A(H) = \operatorname{Tr}(A H) - \log\det H$ over $H \succ 0$, stationary uniquely at $H^* = A^{-1}$.
     - With $A := I + X \succ 0$, these are **literally the identical strictly convex barrier up to sign and constant $\operatorname{Tr}(I)$**!
     - **Exact-$\mathbb{Q}$ Verification (`C4` in oracle):** On non-diagonal $3\times 3$ rational SPD $A = Q^\top\operatorname{diag}(2,2,5)Q$ invariant under rational orthogonal $G_{\mathrm{sym}} = Q^\top G Q$, $H^* = A^{-1}$ inherits exact congruence equivariance $G_{\mathrm{sym}}^\top H^* G_{\mathrm{sym}} = H^*$ (`fixed_iff_feasible`), satisfies pure-algebraic strict concavity $\det(A H_t) = 1 - t^2 < 1$ on the trace-preserving slice $\operatorname{Tr}(A H_t) = 3$ ($t \in \{1/10, 1/4, 1/2\}$), AND **`continuum#103`'s Lorentzian $\det > 0$ obstruction** ($R_{90}^2 = -I_2$ with $\det(-I_2) = +1$, plus the Bianconi spin-2 ghost $m_2^2 = -2c/(\beta(y+4u)) < 0$) is **precisely the indefinite-cone boundary where `Axiom-6` strict convexity collapses** ($L_{\mathrm{aux}}(s I_2) \to +\infty$ linearly as $s \to \infty$)!
  2. **Bridge (c.2) — Clock-Wall / Black-Hole Interior (`continuum#102/#103`) ↔ `gln` / Scholze Twistor-$\mathbb{P}^1$: `LAW5_NO_FORCED_BRIDGE`.** Remark 9.4 analogies are pure vocabulary; zero exact operator links horizon clock-walls to `Isoc_R` or `ShtukaCondition`.
  3. **Bridge (c.3) — Coarse-Graining `RefinedDefect` (`continuum#104`) ↔ `Cube.hasVolumes` Complementary-Cap Saturation (`gln`): `LAW5_NO_FORCED_BRIDGE`.** KL/Bregman projection defect vs $\triangle$-subadditive Boolean cap squeeze have different algebraic cones and no unchanged verification transfer.

### 3(d) AI / Inference / Complexity (`SiliQuant` / `HoloSphere` / `quotient-lp` / `pnp-lab` / Graph-Layer `LPI-380+` / `LPI-425`)
- **Explicit Law-5 Rejections (`LAW5_NO_FORCED_BRIDGE`, integrating Doors 3–5):**
  - Blanket `SiliQuant` bitwidth floor (no unchanged operator maps `SwapArrayLowerBound` to weight-quantization bitwidth).
  - `pnp-lab` Note 41 (Door 3 proved bidirectional separation $q = 0$ vs $q = 4k$ — no circuit-lower-bound transfer).
  - Sharper `quotient-lp` global objective (Door 4 proved objective ratio is `1.000`, optimum `5` unchanged).
  - Shtuka → general graph-layer solver (vocabulary smuggling).
- **Single Highest-Impact Standalone Bare-Operator Transfer (100% Independent of 18.2M Lines of Lean):**
  - **Braid of Door 5's Exact Rational `Axiom-6` LogDet Equivariant Metric Solver ($H^* = A^{-1}$) + Door 3's Orthogonal-Value-Transport Floor (`HoloSphere` `CovariantSU2Attention` / Reversible Scale-Leg Rollout) + Complementary-Cap Presolver Elimination (`quotient-lp`).**
  - **Why this wins:** It transfers the **verified** variational uniqueness mechanism (`Axiom-6` strict convexity $\implies$ zero-error exact group equivariance across arbitrary basis scrambles, paired with Door 3/5's `0`-Gram-drift `1,024`-step reversible rollout at `4×` fewer ops than dense baselines) directly into `HoloSphere` / `SiliQuant` orthogonal calibration and `quotient-lp` presolving — with **zero dependence on MIT replay**.

---

## 4. Top 5 Most Profound, High-Value Unlocks (Smith EV/Cost Ranked)

Strictly split into **Tier 1 (100% Standalone Provable / Buildable Right Now — Zero Dependence on MIT Replay)** and **Tier 2 (Conditional on MIT `comparator` + `Lean paranoid` Passing with RC=0)**. *(H4 strictly enforced: zero Claude on any ML/RL/inference/quant strike!)*

### TIER 1 — 100% STANDALONE RIGHT NOW (ZERO MIT REPLAY DEPENDENCE)

#### Unlock #1 (Smith Rank 1 · Tier 1) — Axiomatic `ShtukaOf` LogDet `Axiom-6` + Tannakian $G_2$ 3-Form Rigidity & `continuum#103` Cone Unification
- **Exact Mathematical Statement:** Formalize in zero-axiom Lean 4 (`Foundation-0/math0` + `Foundation-0/continuum` bridge):
  1. The unified **LogDet Variational Equivariance Theorem** proving `Axiom-6` ($F_A(H) = \operatorname{Tr}(AH) - \log\det H$ on $\mathrm{Sym}_+^n$) and `continuum#103`'s `L_aux(H)` are exact Legendre duals with unique optimum $H^* = A^{-1}$ inheriting arbitrary congruence/orthogonal symmetries (`fixed_iff_feasible`), **iff** $A \succ 0$, paired with the sharp **Lorentzian Obstruction Theorem** ($\det A > 0$ with negative eigenvalues destroys boundedness/uniqueness).
  2. Finite-dimensional **Tannakian $G_2$ 3-Form Extremal Rigidity:** Prove that on $\mathbb{R}^7$ / $\mathbb{Q}^7$ equipped with a generic alternating 3-form $\varphi \in \Lambda^3(V^*)$ defining $G_2 = \operatorname{Stab}(\varphi)$, the LogDet-minimal metric compatible with $\varphi$ is uniquely the canonical $G_2$-invariant metric $g_\varphi$ (turning `Axiom-6` into a **non-$\mathrm{GL}_n$ exceptional-group symmetry forcer**!).
- **Why Previously Closed:** `Axiom-6` was buried inside 18.2M lines of $\mathrm{GL}_n$-specific Lean; `continuum#103` was treated as an isolated gravitational action patch; Tannakian $G_2$ rigidity had never been formulated via LogDet extremality.
- **Bare Operator Cracking It:** Strictly convex LogDet barrier + `fixed_iff_feasible` uniqueness on $\mathrm{Sym}_+^n$ (`C4` exact-$\mathbb{Q}$ verified).
- **Falsifiable Kill Gate:** Must compile in Lean 4 with `0` `sorry`, `0` custom axioms, `leanchecker --fresh RC=0`, AND verify $G_2$ 3-form metric uniqueness in exact $\mathbb{Q}$ over 20 scrambled bases of $\mathbb{Q}^7$ with `0` error (kill if any non-$G_2$ scramble achieves equal or lower LogDet barrier).
- **Smith EV/Cost:** **Highest (`EV = 9.8 / Cost = 1.5`)** — ships an unconditional, cross-pillar pure-math + mathematical-physics theorem independent of `gln` replay while building Operator #1 needed for exceptional-group shtukas.
- **Exact Next-Turn Execution Strike:** Parallel strike: **Codex `gpt-6.3-astra`** (Lean 4 `LogDetConeUnification.lean` + exact-$\mathbb{Q}$ $G_2$ 3-form oracle on $\mathbb{Q}^7$) + **Opus 5.6** (pure math/Lean adversarial review, non-ML!).

#### Unlock #2 (Smith Rank 2 · Tier 1) — Standalone Lean 4 Wire-Tariff (`72 → 36`, $t^*=2/5$, $\mathrm{CUT}_6$, $43/48$) + Complementary-Cap Presolver & Door 1–6 Pure-`Init` Bedrock Package
- **Exact Mathematical Statement:** Upstream a self-contained, zero-axiom Lean 4 library into `Foundation-0/math0` (+ `quotient-lp` presolver PR) proving:
  1. Universal 2-route tightening `d_{ij} ≤ 1` (`72 → 36` constant in `SwapArrayLowerBound` with zero extra hypotheses), exact $n=2,\gamma=1$ projected optimum $t^* = 2/5$ (dual certificate + 5-cut $\mathrm{CUT}_6$ primal witness), and exact continuum $\gamma=1$ plateau integral `43/48`.
  2. Exact complementary-cap modularity theorem ($\delta(s) \ge D|s| \wedge \delta(Z)\le D|Z| \wedge \triangle\text{-subadd} \implies \delta(Z)=D|Z|$) + exact `Flag.quadrilateral` (`2 × 2 = 4`, `8 → 1`, $4^j$ zoom) + formal obstructions ($U_{1,2}$ extreme-nonmodular, 3 shared-parity 4-bit CEs, $C_4$ squared-quadrilateral failure) — plus a `quotient-lp` exact presolver rule that collapses tight complementary blocks in $O(m)$ before LP solve.
  3. Bundle Door 2 (`hallGap`/`pairTrace`/`quotientCollisions`), Door 4 (`Axiom6ExtremalRigidity`), Door 5 (`AxiomaticShtukaCore`), and Door 6 (`ScholzeBridgeKramers`) into one canonical `leanchecker --fresh`-verified `math0` module.
- **Why Previously Closed:** The quantitative heart of `GaussianModel` was locked inside a 18.2M-line unverified build, and `quotient-lp` lacked a complementary-cap block-elimination presolver.
- **Bare Operator Cracking It:** Dual-route metric telescoping + $\mathrm{CUT}_6$ decomposition + complementary-cap squeeze (`C1` & `C2` exact-$\mathbb{Q}$ verified).
- **Falsifiable Kill Gate:** Lean 4 `lake build` + `leanchecker --fresh RC=0` with `0` `sorry`/`axiom`; `quotient-lp` presolver must match exact rational LP optimum `100%` across benchmark instances while reducing active variables on tight-cap subproblems (kill if any LP objective shifts by $> 0$ in exact $\mathbb{Q}$).
- **Smith EV/Cost:** **Very High (`EV = 9.0 / Cost = 1.8`)** — immediately turns an unverified mega-repo into permanent, kernel-checked open theorems + concrete `quotient-lp` engineering win.
- **Exact Next-Turn Execution Strike:** **Codex `gpt-6.3-astra`** (Lean 4 formalization of `72→36`, $t^*=2/5$ $\mathrm{CUT}_6$, `43/48`, and complementary-cap suite + `quotient-lp` exact presolver) verified by `leanchecker --fresh`.

#### Unlock #3 (Smith Rank 3 · Tier 1 · Strictly Non-Claude per H4) — Reversible LogDet-Equivariant Scale-Leg Transport & SU(2) Orthogonal Value Kernel (`HoloSphere` / `SiliQuant`)
- **Exact Mathematical Statement / Architecture:** Construct and benchmark a standalone GPU-verified layer braiding:
  1. **Exact `Axiom-6` LogDet metric calibration** ($H^* = A^{-1}$, solved via exact/cholesky LogDet barrier step) enforcing exact orthogonal/equivariant conditioning across arbitrary channel scrambles;
  2. **Reversible scale-leg transport** (Door 5's `0`-Gram-drift `1,024`-step rollout at `4×` compute sparsity) fused with `HoloSphere`'s `CovariantSU2Attention` frozen-value transport floor (Door 3), eliminating long-horizon representation drift and quadratic dense mixing overhead.
- **Why Previously Closed:** Standard attention/SSM layers suffer norm/Gram drift over $10^3+$ rollout steps and break channel equivariance under basis rotations/quantization; prior `SiliQuant` bridges tried vocabulary-level bitwidth floors (rejected by Law 5).
- **Bare Operator Cracking It:** Strictly convex LogDet equivariant metric ($H^* = A^{-1}$) + isometric/reversible multiplicative scale-leg transport (Door 3 + Door 5).
- **Falsifiable Kill Gate (1-Pass GPU Budget via `host_resource_guard.py`):** On controlled synthetic + real long-horizon sequence/equivariance benchmarks (`1,024+` steps, matched-null scrambled-basis controls): must achieve **Gram drift $< 10^{-5}$** (vs unconstrained baseline drift), **exact equivariance error $< 10^{-5}$** under random $O(d)$ channel scrambles, **$\ge 2.5\times$ FLOP/wall-time reduction** at iso-accuracy, AND **neutral-or-better perplexity** on a real `SiliQuant` quantized calibration arm (kill immediately if dense baseline beats iso-compute accuracy or Gram drift exceeds threshold).
- **Smith EV/Cost:** **High (`EV = 8.6 / Cost = 2.4`)** — highest-impact standalone AI/compute transfer with zero dependence on 18.2M lines of Lean.
- **Exact Next-Turn Execution Strike:** **Devin `fusion`** (`gpt-6-2-astra` + `swe-2-1`) or **Codex `gpt-6.3-astra`** (PyTorch/CUDA kernel + `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle` RTX benchmark — **STRICTLY 0 Claude per H4!**).

---

### TIER 2 — STRICTLY CONDITIONAL ON MIT `comparator` + `Lean paranoid` PASSING (`RC=0`)

#### Unlock #4 (Smith Rank 4 · Tier 2) — Kernel-Checked Mathlib-Vocabulary Semantic Bridge Suite & Off-List `AbcQTower` Dependency Export
- **Exact Mathematical Statement:** Conditional on MIT `comparator` + `Lean paranoid` returning `RC=0`, build a lightweight, independently replayable Lean 4 bridge package proving literal definitional/propositional equivalence between `constantterm/gln`'s custom definitions and canonical Mathlib objects:
  1. Custom Euler-product Dirichlet GRH $\iff$ Mathlib `LSeries` non-vanishing on $\operatorname{Re} s > 1/2$;
  2. Explicit Ramanujan–Petersson $|\tau(p)| \le 2 p^{11/2}$ and modular-elliptic-curve $L$-function equality in Mathlib vocabulary;
  3. Full dependency-DAG extraction for off-list `AbcQTower` and `SiegelZilberPink`, plus audit/discharge of the explicit `AbcPoly A B` antecedent in `ZilberPinkModularCurves₂` and mapping the exact boundary between ineffective ultrafilter bounds and effective Hall/Pillai exponents (building on Door 2's `hallGap`).
- **Why Previously Closed:** Even if MIT's comparator returns `RC=0`, the community cannot trust custom-predicate endpoints (`GRH` without `LSeries`, off-list `AbcQTower`, hidden `AbcPoly` hypothesis) without a tiny human-auditable Mathlib bridge.
- **Bare Operator Cracking It:** Kernel-level declaration export (`challenge export` / `con-leche`) + Mathlib semantic-equivalence lemmas + Door 2's 516-target census map.
- **Falsifiable Kill Gate:** Do **not** launch until MIT `comparator` + `Lean paranoid` = `PASS (RC=0)`. Once triggered, every bridge lemma must compile in Lean 4 against Mathlib + `leanchecker --fresh RC=0` with `0` `sorry` and permitted axioms `{propext, Quot.sound, Classical.choice}` only (kill any endpoint where custom definition fails to imply Mathlib statement).
- **Smith EV/Cost:** **High Conditional (`EV = 9.2 × P(MIT_PASS) / Cost = 2.8`)** — converts a conditional megabuild into indisputable Mathlib-grade classical theorems.
- **Exact Next-Turn Execution Strike (Post-Gate):** **Opus 5.6** + **Codex `gpt-6.3-astra`** (pure Lean semantic bridge + dependency DAG extractor, non-ML!).

#### Unlock #5 (Smith Rank 5 · Tier 2) — Exceptional-Group Tannakian Colliding-Leg Shtuka Blueprint (`G_2` over Number Fields: `ShtukaOf` × Liu §10–12 × Scholze `Isoc_R`)
- **Exact Mathematical Statement:** Conditional on MIT replay (`RC=0`) + Unlock #1 ($G_2$ 3-form LogDet rigidity), construct the missing 4-operator braid for $G = G_2$ ($m = |\Phi| = 12$, $e(G_2) = 28{,}252{,}663{,}971{,}840{,}000$):
  1. Close Liu's **3 explicit open sheaf obligations** (§2.3(iii): nonseparated algebraic-space Chern-class vanishing `(10.11)`, `[HS23, Thm 4.1]` ULA extension to nonseparated stacks + formal direct sums, and $\mathrm{van}_f$/`gys` commutation on $D^{12}$).
  2. Equip `ShtukaOf` with a **Tannakian $G_2$ 3-form constraint** (from Unlock #1) and **colliding-leg fusion** ($X_{\mathrm{diag}}^+ \subset D^{12}$ replacing S3-B's strict ordering $a_1 < \dots < a_{12}$).
  3. Test Scholze's **odd-grade `Isoc_R` Kramers parity** (Door 6) on self-dual symplectic/orthogonal realizations of $G_2$ motives over $\mathbb{Q}$ to determine whether a colliding-leg $G_2$-`ShtukaOf` detects central vanishing parity beyond $\mathrm{GL}_7$ lifts.
- **Why Previously Closed:** Alpöge's engine is $\mathrm{GL}_n$-linear without leg collision; Liu's §10–12 engine is function-field only with 3 unverified nonseparated/ULA lemmas; Scholze's `Jugendtraum.pdf` has geometric $\mathrm{FF}_{\mathbb{R}}$ without `IsPacking` realization.
- **Bare Operator Cracking It:** Tannakian 3-form `Axiom-6` rigidity (Unlock #1) + closed diagonal Gysin scalar $e(G_2) \in \mathbb{Q}_\ell^\times$ (§2.3) + odd-grade $J^2 = -I$ Kramers parity (Door 6).
- **Falsifiable Kill Gate:** Stage-1 kill gate (executable **before** full number-field assembly): (a) either prove or exhibit a counterexample to Liu's 3 open nonseparated/ULA lemmas for $G_2$ ($m = 12$) over a function field; (b) test in exact $\mathbb{Q}$ whether Tannakian $G_2$-3-form compatibility survives `ShtukaOf` Axiom 4 (`frobenius`) scale dilation on finite toy models (Door 1/5 engine) — kill immediately if scale dilation breaks alternating 3-form preservation!
- **Smith EV/Cost:** **Frontier Moonshot (`EV = 10.0 × P(MIT_PASS) × P(4-op) / Cost = 5.0`)** — the genuine frontier breakthrough if `gln` clears verification, cleanly gated by Stage-1 falsifiers.
- **Exact Next-Turn Execution Strike (Post-Gate / Stage-1 Pre-Audit):** **Codex `gpt-6.3-astra`** + **Qwen `qwen4-max`** + **Opus 5.6** (pure math/algebraic-geometry audit of Liu's 3 nonseparated/ULA lemmas + Stage-1 finite toy $G_2$ 3-form scale-invariance test, non-ML!).

---

## 5. Verification Receipts & SHA-256 Registry

| Artifact | Path | SHA-256 | R4 / Audit Status |
|---|---|---|---|
| Exact-$\mathbb{Q}$ Oracle Script | [`verify_neon_round3b_bedrock.py`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/verify_neon_round3b_bedrock.py) | `178e129e48b0d1ac6aaba16b50b0d8496e1f43c90ed80a18512e256c77a7ac91` | Stdlib only, 0 floats, 0 bare `assert`s |
| R4 Run 1 (`-I -B`) | [`r4_run1_IB.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/r4_run1_IB.json) | `a86fb1332ed3d6be16145675f4b4640b33e16af77ea725d307262cb25418459a` | `ALL_CHECKS_PASSED_EXACT_Q` |
| R4 Run 2 (`-I -O -B`) | [`r4_run2_IOB.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/r4_run2_IOB.json) | `a86fb1332ed3d6be16145675f4b4640b33e16af77ea725d307262cb25418459a` | Byte-identical (`cmp -s RC=0`) |
| R4 Run 3 (`-I -B -W error`) | [`r4_run3_IBW.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/r4_run3_IBW.json) | `a86fb1332ed3d6be16145675f4b4640b33e16af77ea725d307262cb25418459a` | Byte-identical, `PYCACHE_COUNT=0` |
| Checksum Manifest | [`SHA256SUMS`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/neon_bedrock_checks/SHA256SUMS) | Verified via `sha256sum -c SHA256SUMS` (`4/4 OK`) | Sealed |

# VERDICT: BEDROCK_T4_CERTIFIED_AND_TOP5_UNLOCKS_ARMED
