# MANUSCRIPT 386 — HARD PEEL ("HOW & WHY") of `openai/math` PR #10 (family 386)

**Date:** 2026-12-19 · **Pin:** PR head `da599f2cecbc41da346df8a6f7af76ef37f27771` · Lean `v4.34.1`, Mathlib `d13f23b7`
**Inputs read:**
- **Manuscripts:** the four family-386 `.tex` sources in `../raw/` (BSD 62,370 lines; RH 47,907; Sha 51,043; Tate 6,701), read by four parallel readers.
  - Each reader read the abstract, introduction and sketch in full, plus the endgame sections. The ~40k-line middle chapters were read by targeted statement only.
  - Line numbers below are `.tex` lines.
- **Read in full myself:** `lean/docs/386.md`, `README.md`, the CONTENTS family-386/002 entries, `history.md`, all 5 ComparatorChallenge `.lean`/`.json` files, and the assembly files `WeakBSD`, `ShaFiniteness/Comparator`, `ShaAV/Comparator`, `FunctionFieldBSD/Comparator`, `RankCircuits/Arithmetic`.
- **Fetched by raw URL into `_tmp_sparse/` (since deleted):** `BSD/RADCOM`, `BSD/Statement`, `EllipticRank/Statement`, `RankCircuits/LT/{Coda,Might}`, `RankCircuits/XL/{Assembly,Modularity,Classic/Atlas}`, `Transcendence/Modularity/GalEC/EulerProof`, `ShaFiniteness{,/Statement}`, `ShaAV/Finiteness`.
- **Not scanned:** none of the 23,600 leaf files.

**Legend:**
- **[V]** = I verified it in the Lean or source text.
- **[M]** = manuscript text, quoted by a reader with line numbers.
- **[I]** = my inference.

**Sieve used:**
- **T1** = vocabulary (named theory)
- **T2** = mechanism (the inequality chain)
- **T3** = structural principle (positivity / duality / pigeonhole)
- **T4** = bare domain-free operator

---

## 0. Headline verdicts

1. **CORRECTION to `QUICK_TRIAGE`/`DEEP_SUMMARY` [V+I].** The triage flagged CONTENTS' "resolves BSD in its Millennium Prize formulation" as overstated. That flag should be **downgraded**.
   - The official Clay problem statement (Wiles) states the conjecture as: *the Taylor expansion at s=1 is c(s−1)^r + …, c≠0, r = rank C(ℚ)*. That is exactly Weak BSD.
   - The leading-coefficient formula appears there only as a "refined version" remark.
   - The Lean `weakBSD` (`∃ L, Meromorphic L ∧ L = E.LSeries on Re>3/2 ∧ meromorphicOrderAt L 1 = finrank ℤ E(ℚ)`) is equivalent to that statement.
   - Caveat: verify the wording against the Clay PDF before quoting it externally. The BSD manuscript itself calls the c_r formula "the refined conjecture [Clay]" (l.263–269).
2. **Hidden landmark [V].** The Lean library contains a proof of **modularity of every E/ℚ**.
   - `RankCircuits.XL.Modularity`: "Every rational elliptic curve admits a weight-two cusp form on some Γ₀(N), with q-expansion matching its full Euler product at *all* primes and with a Fricke sign."
   - It is proved by `LT.modularity := XL.Assembly.modularity_of_might might`.
   - Its assembly instantiates `Gal.TW` (Taylor–Wiles), `Patch.Standard`, `Iw.Gear`, `Auto.Ihara`, `CFT.Global`, `Theta.dihedral`.
   - `weakBSD` consumes it through `lSeries_eq`. `386.md` does not mention it.
   - If the tree compiles, this alone is a Wiles–BCDT formalization. (The ongoing human-led FLT project does not have this.)
3. **Spec fidelity [V].**
   - `weakBSD` is faithful.
   - The `tateShafarevich` definitions (E/ℚ and AbVar/k) are faithful; the proof is in §2.3.
   - The `∃ P:Picard`, `∃ T:Kummer`/`AllPrimes` and `∃ R:Restrictions` existentials in `TateDivisorsSurface`/`FunctionFieldBSD` are **not vacuous**. Every structure is pinned up to unique isomorphism by characterizing axioms (§3.4). The theorems are iso-invariant.
   - Elliptic RH is **not a Comparator challenge**. It exists only as the internal `RankCircuits.HW.EllipticRH`, so its statement is not externally pinned.
4. **Manuscript ≠ Lean route (open audit item) [I].**
   - The RH manuscript needs Sato–Tate (BLGHT; Prop 9.18, l.45433).
   - The BSD manuscript needs Elkies' infinitude of supersingular primes (l.1487–1497) and ERH (#8).
   - The Lean build is axiom-clean, so either these are formalized under opaque module names (no `SatoTate`/`Elkies` file names exist in the tree), or the Lean route differs from the papers.
   - Next check: `grep` the `RankCircuits/{Harp,Torque,Sharp,…}` statement files for a semicircle/equidistribution `def`.
5. **Dependency spine [M].** The papers form a DAG through unrefereed OpenAI preprints:
   - `#8 ERH` → `[I] RH(E)` → `[II] Sha` → `[III] BSD`;
   - `#6 [Euclidean]` (tensor/Strassen spectral points) → `Tate`;
   - `#9 [ATG]`, `[SimAdelic]` → `[I]`, `[II]`, `[III]`.

   **No paper is self-contained.** Weak BSD over ℚ is exactly as strong as [I]'s RH, which is the source of T_L → r_an.

---

## 1. ENGINE 1 — Rank circuits / RADCOM analytic duality (Weak BSD over ℚ)

### 1.1 Exact formal targets [V]

```lean
-- ComparatorChallenges/BSD.lean (L53–56); solution OAI.NumberTheory.BSD.WeakBSD
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
def WeakBSD : Prop := ∃ L, HasMeromorphicContinuation E L ∧
  meromorphicOrderAt L 1 = Module.finrank ℤ E.Point
theorem weakBSD : NumberField.WeakBSD E   -- E : Affine ℚ, [E.IsElliptic]
```

Internal statements:

- `BSD/Statement.MainStatement`: `(∃! L, IsLFunction E L) ∧ ∀ L, IsLFunction E L → ∃ a:ℕ, analyticOrderAt L 1 = a ∧ pointRank E = (a:Cardinal)`.
  - `IsLFunction` = `Differentiable ℂ L ∧ HasProd (localFactor E s) (L s)` on Re s > 3/2. That is entire continuation of the real Euler product.
  - Local factors come from Mathlib's `localPolynomial` over ℤ_p of the minimal model.
  - `pointRank` is cardinal-valued, so finite generation is never assumed. This makes it robust to the `finrank = 0` junk value.
- `RADCOM.lower : ∀ m ≤ ord, m ≤ pointRank` ("points from vanishing").
- `RADCOM.independent` produces `P : Fin m → E(ℚ)` with `∑ vᵢ•Pᵢ` torsion ⇒ `v = 0`.
- `EllipticRank.Upper` gives `pointRank ≤ ord` ("vanishing from points").
- `RankCircuits.Arithmetic` bundles:
  - `RankBound`
  - `EllipticRH`: `∀ L Λ, IsCompletion E L Λ → Λ s = 0 → s.re = 1`, with Λ = N^{s/2}(2π)^{−s}Γ(s)L(s) and Λ(2−s) = ±Λ(s)
  - `Radial`: `∀ r ≤ rank, ∀ c < r, ∀ᶠ x→0⁺, c < x·Re(L′/L)(1+x)`

  `Radial` is the Goldfeld/Nagao–Mestre "Euler-product-at-the-centre" form of rank ≤ ord.

### 1.2 HOW — the core equations [M, BSD tex]

**Main theorem (l.273–278):** `rank E(ℚ) = ord_{s=1} L(E,s)`. It is proved as two independent halves (l.285–293):
- "Vanishing from points": rank_alg ≤ rank_an
- "Points from vanishing": rank_an ≤ rank_alg

**The duality pivot.** Both halves are anchored to one prime-power sum (l.667–672, cited to [I, Cor 1.4], i.e. it needs RH for L(E,s)):

$$T_L:=-\frac{2}{L^2}\sum_{p\nmid N,\ p^j<e^L}(L-j\log p)\,\frac{A(p^j)\log p}{p^j}=r_{an}+O_E(L^{-1}).$$

The triangular weight is the overlap $|I\cap(I-u)|=(L-|u|)_+$ (l.696). Each term factors as (common-quotient length $\log p/p^{j/2}$) × (Frobenius correlation $A(p^j)/p^{j/2}=2\cos j\theta_p$) (l.864, 907–911).

**Half A (rank ≤ ord): score/flag double count.**
1. Velocities $U_p$ with $\mathcal N(0,2)$ marginals obey the Frobenius recurrence $U_p(x-\ell_p)+U_p(x+\ell_p)=2\cos\theta_p\,U_p(x)$ (l.1463), hence $\mathbb E[U_iU_{i+j}]=2\cos(j\theta_p)$ (l.896).
   - When a_p ≠ 0, irrationality of θ_p/π forces joint Gaussianity (Lemma `mean:irrational`, l.1686–1720). The reader checked this and it is correct.
   - When a_p = 0, origin averaging is used, plus an auxiliary supersingular prime P with log P > 20L (Elkies, l.1487–1500).
2. The score is $\mathcal Q=-X/2$ (l.1591–1599). The mean is $\mathbb E\mathcal Q=r_{an}+o(1)$ (l.1987–1990), via the angular term $\mathcal T_\psi=-\tfrac{r_{an}}2(1+P^{-1})^2+\dots$ (l.1953).
3. Uniform lower bound `thm:score` (l.1625–1637): $\liminf_L\inf_{\text{layouts}}\mathcal Q\ge r_{alg}$, where the laws are fixed before the layout.
   - **Row bound** (canonical height on an orthonormal frame, $\sum\|te_i\|^2=mt^2$, l.800): $\sum_j W_j\ge 2r e^{-r/\lambda}-O(L^{-1/200})$.
   - **Column bound** (shared congruences on common quotients mod p save $(u+v-uv)\log p$, l.2147): $NW_j\le 2h_j(rA_\lambda+\mathcal Q+O(L^{-2/25}))$.
   - Letting λ→∞: **$2m\le W\le m+\mathcal Q$** (sketch l.838), so $m\le\mathcal Q$.
4. Conclusion (l.1996): $r_{alg}\le\liminf\inf\mathcal Q\le\liminf\mathbb E\mathcal Q=r_{an}$.

**Half B (ord ≤ rank): points from a zero.**

5. Quaternionic phases $h_p$ satisfy $2\sqrt p\,\Re h_p=a_p$ ([I, Thm 9.1]). The kernel degree is $-\deg K=(w-\mu)\nu+r|q|^2+O(L^{-1})$ (l.997).
   - The generating function is $[u_1\cdots u_n]\det(I+\mathrm{diag}(u_i)D)^{r_{an}}$ (l.44112). Gram matrices therefore have rank ≤ 4r.
6. Second moment (Lemma `st:10.35`, l.1023–1028): $\mathbb E\sum_{i\le4r}(\lambda_i-\tfrac14)^2=O(1/n)$, so rank is exactly 4r with positive probability.
   - Then $\mathbb H\otimes\mathbb H^{op}\cong M_4(\mathbb R)$ gives r orthonormal Frobenius-compatible translation directions (`st:12.1`).
7. Packing ([II, Thm 4.4]) gives a return near the origin at one good prime (`st:14.1`).
   - Repeated shortening by binary forms must stop, because otherwise the slope gain $\ge\rho\sum\lambda\log q$ would diverge with $\sum\log\ell/\ell$.
   - The kernel is supported at one point $P_*$ (`st:15.9`).
   - Rationality: ≥ 0.98d degree-one places contradict ideal counts (`st:15.10`).
   - Independence: $\mathrm{Gram}(\mu_i)\succeq 200a\,\mathrm{diag}(R_i)$ ⇒ a independent points (`st:15.1`, l.61418).

**Corollaries [M]:**
- prime-count asymptotic `cor:counts` (l.61980): $-\sum\frac{A(p^j)\log p}{p^j}(T-j\log p)=\frac{r}{2}T^2+(\log\frac{2\pi}{\sqrt N}+\gamma)T+O_E(1)$;
- χ-parts over multiquadratic K, and Selmer coranks (these use [II]);
- **unconditional Tunnell converse** (l.62078–62083): n is congruent ⇔ $R_8=2R_{32}$;
- terminating (non-effective) Mordell–Weil algorithm (l.62128).

### 1.3 WHY it works where Gross–Zagier / Kolyvagin / Euler systems stalled — 8-layer peel

| Layer | Answer |
|---|---|
| **L1 (T1 vocabulary)** | "Rank circuits", "RADCOM row calculus", "Frobenius shear", "torsion grids". These are names for flag-translation bookkeeping on spaces of sections. |
| **L2** | Gross–Zagier/Kolyvagin manufacture one point from $L'(E/K,1)$. For $r\ge2$, "the central value and the first derivative both vanish, so $L'(E/K,1)=0$ whatever the choice of quadratic twist" (l.384–387). With no non-zero first derivative there is no point source. |
| **L3** | The new method never evaluates $L$ or $L'$ at the centre. It reads r as the **quadratic coefficient of the whole explicit formula** ($T_L\to r$), a global average over all prime powers. That requires RH for $L(E,s)$, supplied by [I]. |
| **L4** | Both halves compute **the same quantity twice**: the degree change of filtrations under translation by division points. Arithmetically it is computed from heights (m independent points ⇒ cost 2 per direction). Analytically it is computed from Frobenius correlations $2\cos j\theta_p$, giving $\mathcal Q\to r_{an}$. |
| **L5 (T2 mechanism)** | Half A is the sandwich $2m\le W\le m+\mathcal Q$. Half B turns "$r$-fold zero" into "Gram rank exactly 4r" by a second-moment bound, then into r points by packing and slope minimization. |
| **L6 (T3 principle)** | Positivity of a quadratic form (Cauchy–Schwarz/Hodge-index) gives a lower bound. Inclusion–exclusion over shared congruences gives the matching upper bound. An integer appears as the limit of a normalized average. |
| **L7** | Domain-free: "a multiplicity (order of a zero) and a dimension (rank of a lattice) are both the second moment of one quadratic form on a cone of filtrations, measured from opposite sides." |
| **L8 (T4 bare operator)** | The flag pairing: $\Pr(w_U\ge s,w_V\ge t)=\dim(U_s\cap V_t)/\dim V$ and $\langle U,V\rangle=\mathbb E[w_Uw_V]$. Double counting of this form, with a Gaussian-correlation coupling, is all the engine does. Arithmetic enters at three points only: canonical height, Frobenius recurrence/quaternion phase, and the explicit formula (RH). |

**T1–T4 sieve verdict:**
- T1 is vocabulary only.
- T2 survives as the sandwich plus the second-moment rank witness.
- T3 survives as positivity versus inclusion–exclusion.
- **T4 = double-counted quadratic form on filtrations.** Transfer status: the T4 operator is domain-free; its *inputs* (RH for E, Sato–Tate, Elkies) are not.

### 1.4 EXACT WALL AUDIT — why Weak BSD, not the full c_r formula

**What the paper says [M] (l.263–269):** "The refined conjecture [Clay] expresses $c_r=L^{(r)}(E,1)/r!$ in terms of periods, the regulator, Tamagawa numbers, rational torsion and $\Sha(E/\mathbb Q)$ … **We do not determine $c_r$ in general.**"
- No conditional statement is made.
- "Regulator" and "Tamagawa" occur once each.

**Why the engine is structurally blind to c_r [I, five independent reasons]:**
1. **Normalized limits only.** Every controlled quantity is a normalized limit ($T_L\to r$, gains/ε², slopes/width). In `cor:counts`, r is the $T^2$ coefficient, the $T$ coefficient is the universal $\log(2\pi/\sqrt N)+\gamma$, and $c_r$ is buried in the $O_E(1)$ remainder. That remainder is controlled by zeros, not by arithmetic.
2. **Regulator normalized away.** The height pairing enters only through an *orthonormal* frame: Gram = I, "each vector contributes one to the trace" (l.1248).
3. **ℤ-structure erased.** The argument works in $E(\mathbb Q)\otimes\mathbb R$ with division points, which erases torsion and lattice index. It sees $\dim$, never $\det$.
4. **Sha invisible by design.** "Neither proof uses finiteness of Sha" (l.1172–1176).
5. **Ineffective.** Everything is ineffective (ultrafilters, liminf), so no exact constant can come out.

**Why function fields get the full formula [M, Tate tex l.233–235, 5135, 5752–6084]:**
- Over $K=\mathbb F_q(C)$, $L(A,s)$ is *cohomological*: a characteristic polynomial of Frobenius on a finite-dimensional space (l.5776–5777).
- The chain is: Tate for the surface ⇒ $\mathrm{Br}$ finite (Milne) ⇒ $\Sha$ finite (Artin–Grothendieck $\Sha(J/K)\simeq\mathrm{Br}(Y)$) ⇒ the full formula. This is Kato–Trihan, re-derived via Geisser–Suzuki Weil-étale cohomology.
- So **"Sha finite ⇒ full BSD" is a theorem over function fields, because the leading coefficient is a finite determinant.**

**The single missing bridge over ℚ [I]:** an *exact* leading-term identity. Concretely, either

- (i) a **higher Gross–Zagier formula over ℚ**: $L^{(r)}(E,1)/r!$ = (period) × (arithmetic intersection/regulator-type determinant) for every r. The function-field analogue is Yun–Zhang, "Shtukas and the Taylor expansion of L-functions" (r-th derivatives = intersection numbers on moduli of r-legged shtukas). Over ℚ there is no moduli of "r copies of Spec ℤ over 𝔽₁". Notably, [I] builds exactly a *synthetic* $\operatorname{Spec}\mathbb Z\times_{\mathbb F_1}\operatorname{Spec}\mathbb Z$, but uses it only for **inequalities** (energy ≥ 0), never for an **equality** of intersection numbers;

or

- (ii) a **Weil-étale / Lichtenbaum–Deninger cohomology for Spec ℤ** with an operator whose regularized determinant is $L(E,s)$. With that, the function-field argument would port verbatim.

Weak BSD plus finite Sha makes the formula *well-posed* for every rank. It does not make it *provable*.
- For $r\le1$ the bridge exists: Gross–Zagier + Kolyvagin + main conjectures, and OpenAI family 002.
- For $r\ge2$ even the p-adic route stalls. Perrin-Riou/Schneider p-adic BSD needs non-degeneracy of p-adic heights (open). There is also no known comparison between the r-th derivative of the p-adic and complex L-functions for $r\ge2$.

**Fusion with family 002 [M + I], via CONTENTS l.32–59.**
- Family 002 ("Exact BSD formula from low Selmer corank", Oct 7) claims the full leading-term formula for every E/ℚ whose $q^\infty$-Selmer corank is 0 or 1 *for some* q, with no hypotheses on reduction or torsion.
- Family 386 (Sha finite ⇒ Selmer corank = rank at every p; `386.md`: Lean proves "p-primary Selmer corank equals MW rank"), together with Weak BSD (rank = ord), converts that hypothesis into **ord_{s=1} L(E,s) ≤ 1**.
- **Fused, paper-level:** the full Clay refined formula holds for **every** E/ℚ of analytic rank ≤ 1, with no residual hypotheses. The wall is now exactly **rank ≥ 2 leading coefficient** (e.g. 389a1, rank 2).
- With 002/006's Goldfeld density result, the algebraic rank distribution of quadratic twists is also 50/50 between rank 0 and rank 1. (Paper-level; family 002 Lean status was not checked in this pass.)

---

## 2. ENGINE 2 — Descent-to-packing (`ShaFiniteness`, `ShaAV`)

### 2.1 Exact formal targets [V]

```lean
noncomputable def ContinuousCohomology.tateShafarevich (f : V → Type u) … (A : TopRep ℤ G_K) (n) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker
def tateShafarevich [NumberField k] : AddSubgroup (continuousCohomology 1 A.galoisRepresentation) :=
  CC.tateShafarevich (fun v : InfinitePlace k ↦ v.Completion) _ 1 ⊓
  CC.tateShafarevich (fun v : HeightOneSpectrum (𝓞 k) ↦ v.adicCompletion k) _ 1
theorem SAV.AbVar.finite_tateShafarevich (k) [NumberField k] (A : AbVar k) : Finite A.tateShafarevich
```

- `AbVar k` = a proper, geometrically integral group object over Spec k. In characteristic 0, Cartier makes it smooth, so this is exactly an abelian variety.
- The coefficients are `A(AlgebraicClosure k)` with the **discrete** topology.

### 2.2 HOW — descent → packing [M, Sha tex]

**Skeleton (l.181–183):** "For each n ≥ 1 the group Ш(A/k)[n] is finite by finite descent [Lang–Tate]. It remains to bound the orders of the elements."
- So finiteness = finite n-torsion + **bounded exponent**, and the exponent is bounded by contradiction.
- Reduction lemma (l.335–342): a minimal counterexample is geometrically simple and principally polarized by a symmetric Θ, and Sha stays infinite after every finite base change.

**Assume classes ξ of order M → ∞.**

| Ingredient | Exact data [M] |
|---|---|
| Scale | p splits completely, $P=\log p\sim(\log M)^{1/102}$, $m_0=\lfloor P^{100}\rfloor$, $n=2^{m_0}$ (l.612–614) |
| Cube of multiples | $\xi_u=\sum_i u_i2^{i-1}\xi$, $u\in\{0,1\}^{m_0}$, so $N=2^{m_0}$ points (l.547) |
| Torsors | $T_e$ pushouts with $\mathrm{per}(T_e)=M/\gcd(M,c_e)\ge M/2^{m_0}$ (l.604–608) |
| Labels | $a_i\in T_i$ reduce to $s_i+\gamma_{v,i}$, $\gamma\in\Gamma=A[D]$; $q_v(x)=\sum x_i\gamma_{v,i}$; readings $z_v(u)=q_v(x+bu)+z$ (l.733–749) |
| **Ambient space** | Real-indexed filtrations (flags) with joint law $\Pr(w_U\ge s,w_V\ge t)=\dim(U_s\cap V_t)/\dim V_0$. Euclidean apartments form a building, and the space is CAT(0)-like (four-point lemma, l.4108). In the proof it is a cone of normalized rank lattices / $L^2$ flags in ultraproducts (l.4597, 6429). |
| **Metric** | $\langle U,V\rangle=\mathbb E(w_Uw_V)$, $d(U,V)^2=\mathbb E((w_U-w_V)^2)$ (def `flag-pairing`, l.811–827) |
| Point for multiple u | $Z_u=\Phi\big((F[z_v(u)])_{v\mid p}\big)$: Φ averages Harder–Narasimhan flags $\lambda_{sC}/s$ of the local conditions (l.855–882) |
| **Separation** | Not a distance bound but a Lipschitz test functional, the increment $\delta_e=\langle Z_e,F[x,z,b]\rangle-\langle Z_e,F[x,z]\rangle$, with $|\delta_e-\delta_0|\le\sqrt{\log r}\,d(Z_u,Z_{u'})+o(P^{-4})$ and $\delta_0=0$ (l.887–920). Arithmetic lower bound `assembly:main` (l.50131): **$\delta_e\ge c_{X,F}/P$ for every nonzero $e\in\{-1,0,1\}^{m_0}$**. Effective separation radius: $d\gtrsim c/(P\sqrt{\log r})$. |
| Where the arithmetic is | A large period yields a "switch": a small-height point whose conjugates reduce to both $s$ and $s+\tau$ (`abseed:requests`, l.1725). This needs period > $C_{per}D^{2g}l^g$, guaranteed because $\log M-m_0\log2=(1-o(1))P^{102}$ dwarfs $O(\log P)$ (l.3447). The index bound uses conormal varieties and geometric simplicity (l.1789–1823). |
| **Packing bound** | Sharp theorem `thermal:exact` (l.4640–4650). Under an **exponential-moment (entropy) hypothesis** $\log\mathbb E e^{J-R^*}\le\tfrac12B+H$, there are distinct i, i′ with $d(F_i,F_{i'})\le\frac{2H}{\log N}$, and **equality is attainable**. Informally: "d-separated ⇒ at most $e^{2H/d}$ endpoints" (l.4588), a Sudakov-type minoration (l.4756) with **no volume**. Finite-scale version: $(2+10/P)H/\log N$ (l.4709). |
| Instantiation | $H=\max(1,\log|\Gamma|)$ with $\log|\Gamma|=k_*\log r$, $k_*=200Bg^2$. `edge:main` (l.44442): some $e\ne0$ has $|\delta_e|\le\frac{(2+11/P)H\log r}{m\log2}\le P^{-4}$ once $m\ge P^{99}$. |
| **Contradiction** | $0<\dfrac{c_{X,F}}{P}\le\delta_e\le|\delta_e|\le P^{-4}$ (l.50498–50525), so $c\le P^{-3}$, but c stays fixed as P → ∞. Hence periods are bounded. |

### 2.3 WHY unconditional for all A/k (no modularity, no Euler systems) [M + I]

**Inputs actually used** (reader's census):
- Lang–Tate/Kummer finite descent, Chebotarev (Thorner–Zaman), canonical heights, Minkowski/Riemann–Roch, Mumford theta groups, Harder–Narasimhan slopes, Shannon entropy, Sudakov, nonstandard models.
- Plus [I]'s arithmetic tensor product formula and localized packet estimate (Thm 3.24), and [ERH] (cited once in the introduction; the body route goes through [I]).
- Faltings, Zarhin, Néron, Arakelov, Siegel: **0 uses**.
- "We need no information about the L-function of A" (l.306–311).

**WHY peel:**
1. Sha's obstruction is only that **one class has a large period**.
2. A large period forces a **geometric** event: two prescribed reductions realized by one small-height point.
3. That event is converted into a uniform **information gain** δ ≥ c/P per digit, by superadditivity of entropy.
4. Exponentially many ($2^{m_0}$) gains cannot fit in a space with only $|\Gamma|^{O(1)}$ local values per coordinate, by **entropy packing**.
5. Nothing in steps 1–4 depends on $L(A,s)$ or on the dimension of A beyond $g$ in constants, so it applies to **all A/k**.
6. **T4:** a *metric pigeonhole*. Entropy-bounded packing in a CAT(0) cone of filtrations is set against a Lipschitz information-gain functional that is ≥ c/P on every nonzero difference.

**Sanity check that passes [M]:** local triviality is genuinely used at *every* good place (l.2648–2655, discriminant control of the origin field), not only above p. Without that, the argument would "prove" bounded exponent for classes trivial only at S ∪ {v|p}, which is false.

**Effectivity:** none. Ultrafilters and elementary extensions are used (l.10917). At best, log M ≲ P₀^{102} with ineffective P₀(A,k).

### 2.4 Audit of Lean `tateShafarevich` vs classical Ш(A/k) [V+I]

**Verdict: equivalent. There is no gap in the direction the theorem needs.**

1. **Cohomology.** Continuous $H^1$ of the profinite $G_k$ with *discrete* coefficients equals locally-constant crossed homomorphisms modulo coboundaries. That is standard Galois cohomology $H^1(k,A(\bar k))$. ✓
2. **Subtle point: local coefficients.**
   - Lean's local map is `map (absoluteGaloisGroup.map (algebraMap k k_v)) (𝟙 _)`. It restricts the cocycle to $G_{k_v}$ but **keeps coefficients $A(\bar k)$**, whereas the classical definition uses $H^1(k_v,A(\bar k_v))$.
   - The kernels agree. $G_{k_v}$ acts on $\bar k$ through $\mathrm{Gal}(\bar k/\bar k\cap k_v)$, the Galois group of the henselization $k_v^h$ (finite v) or of the real-closed $\bar k\cap\mathbb R$ (real v). The comparisons are:
     - $H^1(k_v^h,A)\cong H^1(\hat k_v,A)$: the torsion pieces agree because $A[n]$ is the same Galois module, and $A(k^h_v)/n\cong A(\hat k_v)/n$ by density plus openness of $nA(\hat k_v)$;
     - real-closed vs ℝ by Tarski transfer.
   - The second comparison passed a quick check only.
3. **Direction actually needed.** The comparator proof injects the challenge group into the solution's internal Ш, which uses the local point `f.top`/`v.lift`, via `local_coboundary` and `Finite.of_injective`. So **even if** the challenge group were bigger than the classical one, finiteness of the internal group (classical, with $A(\bar k_v)$) would still be what is proved. The theorem is therefore never weaker than classical finiteness.
4. Archimedean places are included (`InfinitePlace.Completion`). Over ℚ there is one real place (`IsTotallyReal`). ✓
5. Residual risk (low):
   - `absoluteGaloisGroup.map` depends on a choice of embedding of algebraic closures. Kernels are conjugation-invariant. ✓
   - Universe: `k : Type`. ✓

---

## 3. ENGINE 3 — Arithmetic tensor / Frobenius-graph intersection + global height inequality

### 3.1 Elliptic RH — HOW [M, RH tex; argument in Ch 11, l.46904–47347]

**Statements:**
- Thm 1.1 (l.202): every zero of $\Lambda(E,s)=(\sqrt N/2\pi)^s\Gamma(s)L(E,s)$ has Re s = 1.
- Thm 1.2 (l.315): for all m ≥ 1, all zeros of $\Lambda_m(s-m/2)$ lie on Re s = (m+1)/2.
- CM with 4 | m: simple poles at m/2 and m/2+1; entire otherwise.

**Model:** Weil's Castelnuovo/Hodge-index on $C\times C$ (l.784–811):
$-\tfrac12(D^\circ)^2=\mu\nu-\tfrac12D^2=\big|\sum n_i\pi_p^i\big|^2\ge0$, with $-\Gamma_i^\circ\cdot\Gamma^\circ_{i+j}=p^i(\pi_p^j+\bar\pi_p^j)$.

**Chain:**
1. **Profiles.** Profiles P on ℝ × G, with G = SU(2) (non-CM) or Pin(2) (CM). Mass $\mu=\int P$, comass $\nu=\int e^tP$, quaternionic mixed degree $q(P)=\int e^{t/2}\gamma P$ (l.1016–1030). These are the analogues of $\sum n_i,\sum n_ip^i,\sum n_i\pi_p^i$.
2. **Local Frobenius rotation** (Thm 9.1): $(t,\gamma)\mapsto(t+j\log p,\gamma h_p^j)$ with $2\sqrt p\,\Re h_p=p+1-\#E(\mathbb F_p)$.
   - "It is essential that the rotation for $p^j$ be the j-th power of the rotation for p" (l.1011). This is where the Euler product's multiplicativity enters.
3. **Global "Hodge index"** from transposition symmetry of the synthetic square $\operatorname{Spec}\mathbb Z\times_{\mathbb F_1}\operatorname{Spec}\mathbb Z$ (Thm 10.2, (10.13), (10.44)): **$E(P,w-\mu):=-d(K_w(P))-(w-\mu)\nu\ge0$** (1.5, l.1053).
4. **Local intersection upper bound** (Prop 9.21, (9.42)): $h_w(P+Q)\le h_w(P)+wM(Q)+\sum\xi(Q_i)-\sum_pC_p(Q,Q)-\dots$
   - Combined with step 3: **$\mathcal R(P)-\mu\nu\le\sum_I\xi(P_I)$** (1.6).
5. **Translation-uniform cost** (Lemma 11.3): $A(1_JR^{-1}H)\le C$, independent of where J sits.
6. **Sign trick** (Lemma 11.5), the analogue of $|\#C-q-1|\le2g\sqrt q$. Taking $Q_\pm$ gives
   $\big|\sum_{p,j}\omega_pw_{p,j}|I\cap(J-jL_p)|\int u(\gamma)\,\mathbb E_pv(\gamma h_p^j)\big|\le C$ (11.11).
   - The scalar term is handled by ζ's explicit formula, using RH(ζ) from [ERH].
7. **Sym^m** by summing matrix entries, $\sum u(\gamma)u(\gamma\alpha)=\Re\operatorname{tr}U(\alpha)$:
   **$B_m(d)=\sum w_{p,j}(b_m(p^j)-e_m)(h-|d-jL_p|)_+=O_{E,m,h}(1)$** (11.12).
8. **Endgame** (classical, checked):
   $\int_0^\infty e^{-zd}B_m(d)\,dd=-\big(\tfrac{2\sinh(hz/2)}z\big)^2\big(\tfrac{L_m'}{L_m}-e_m\tfrac{\zeta'}{\zeta}\big)(\tfrac12+z)$.
   - The left side is holomorphic on Re z > 0, so there are no zeros with Re s > 1/2.
   - The functional equation reflects this to the other half-plane.

**No Deligne-style tensor-power amplification.** Sym^m enters only through matrix coefficients of the single phase $h_p$.

**Over-proving check [I, reader]:** with u = v = 0, the machinery alone bounds $-\widetilde K_0[f,f]$ one-sidedly. By Landau's theorem, that already gives RH(ζ). So the engine **re-proves RH(ζ)** if it is sound, consistent with PR #8's "alternative proof via Frobenius correlations". It does *not* apply to Epstein/Davenport–Heilbronn functions, because there is no $h_p$ with power structure. No cheap false-statement counterexample was found.

### 3.2 Tate for divisors — HOW [M, Tate tex]

**Statements:**
- Thm 1.1 (l.188–195): S is a smooth projective surface over $\mathbb F_q$ (not necessarily geometrically connected), and $c_1:\mathrm{Pic}(S)\otimes\mathbb Q_\ell\twoheadrightarrow H^2(S_{\bar k},\mathbb Q_\ell(1))^{F}$; moreover $-\operatorname{ord}_{s=1}\zeta(S,s)=\rho_S$.
- Main Theorem: smooth proper Y over finitely generated K of characteristic p.

**Mechanism: a proof by contradiction via communication complexity**, *not* the classical Lefschetz-pencil → Jacobian → Sha chain (that chain runs only in the BSD direction, Part III). "From an arithmetic object that should not exist we construct a linear algorithm … too efficient to exist" (l.293–296).

1. A non-algebraic Frobenius-fixed $\gamma\in H^2(\mathbb Z_\ell(1))$ gives Brauer classes $b_t$ of order $\sim\ell^t$, via $0\to NS\otimes\mathbb Z_\ell\to H^2\to T_\ell\mathrm{Br}\to0$ (l.1486). The key equivalence is $x=j\iff(x-j)\beta_t=0$ (l.440).
2. **Opposite charges on the cross.** Two rows of opposite sign cannot both carry nonzero sections on the thickened cross D (l.2312). Otherwise $s_+\otimes s_-$ would trivialize $b\beta_t\ne0$.
3. **Frobenius graph.** The charge of the positive row pulls back to qb, and $qb+q(-b)=0$ (l.2462), using $F_q^*=q\Phi$. This is the only place Frobenius-invariance enters, and it is the place to audit.
   - The result is a rank gap of a square matrix: $\rho(T(\mathbf a))\ge1-Cs/R$ if ξ = 0, and $\le1-\delta$ if $\bar\xi\ne0$ (Thm 5.1, l.2076).
4. **Tensor amplification.** $P_j(x)=T_1\otimes\dots\otimes T_r$ with $r\sim t^2$, so $\sum_jP_j(x)\otimes S_j\approx$ the shift $S_x$. This computes "addition".
5. **Compressibility.** Transport along a semistable pencil to a Hermitian surface, where $\mathrm{Br}[n]=0$, makes the letters poly(t)-template compressible. "$\log_2m_t=t\log_2\ell$ bits … $O(\log t)$ bits suffice per block" (l.676).
6. Three additions give approximate message *exchange*. That is forbidden by a Strassen-spectral-point lower bound cited from [Euclidean] (PR #6) (l.910, 1272).
   - Audit item: [Euclidean] is stated for complex tensors but applied over $\bar{\mathbb F}_p$.

### 3.3 WHY Lean stops at m = 1 and at dim ≤ 2 / finite fields — engineering vs obstruction

| Restriction | Verdict | Evidence |
|---|---|---|
| **RH: m = 1 only** | **Engineering + deep-input gap, not a proof obstruction.** Step 7 is uniform in m [M]. | The m-dependent inputs are statement-level and deep: Newton–Thorne automorphy of Sym^m (non-CM), Godement–Jacquet functional equation, Carayol local–global, Hecke/Deuring + Harron–Lei for CM (l.47285–47297). The *definition* of Λ_m needs Weil–Deligne parameters, $(\ker D_m)^{I_p}$ and Artin conductors. For m = 1 the Lean already has (internal) modularity (§0.2), so the m = 1 statement and continuation are in hand. The cheapest next rung is **m = 2** (Gelbart–Jacquet / Shimura lift). |
| **Tate: dim ≤ 2 over finite fields** | **Pure engineering gap.** The new mathematics *only* proves surfaces over $\mathbb F_q$ [M]. | Everything beyond is classical black-box reduction (Cor 14.1, l.6121–6200): de Jong/Morrow (Lefschetz pencil, Deligne's lcm theorem, Katz–Messing, crystalline weak Lefschetz), Kahn for dim ≥ 4, Ambrosi Cor 1.2.3 for finitely generated fields, hard Lefschetz for one-cycles. All of these need crystalline cohomology and Weil I/II, which are absent from Mathlib. Minor paper gap: "smooth proper" vs the recalled "smooth projective" reduction (l.6123). |

### 3.4 Vacuity audit of the existential spec (`∃ P : Picard`, `∃ T : Kummer`/`AllPrimes`, `∃ R : Restrictions`) [V]

**Verdict: NOT vacuous.** Each structure is pinned up to unique isomorphism, and every conclusion is iso-invariant.

| Structure | Pinning axioms |
|---|---|
| `Picard` | `cl : Line X → Pic X` surjective, with `cl L = cl M ↔ Coboundary (ratio L M)`; `sub`; `pull_cl`. So Pic X ≅ Čech-H¹(𝒪*) over one-chart-per-point atlases, with determined pullback. |
| `Kummer P ℓ` | `F X n ↪ G_m` mono with exact `F → G_m --ℓⁿ--> G_m`, so F ≅ μ_{ℓⁿ}. `Gm` sections ≃ Γ(U,𝒪)ˣ. `transition` is lower ≫ incl = ℓ•incl. `limit` gives `∃!` on compatible systems, so HZ ≅ lim H²(μ_{ℓⁿ}); lim¹ vanishes over $\bar k$ by finiteness. `InverseImage` is the left adjoint (unique). `coeff` is fixed by `canonical` plus mono-ness. `picIso` is fixed by extension classes. `c1` is fixed by `c1_proj` + `limit`. |
| `AdicOne`, `LocalPolynomial` | `F ≅ const ℤ/ℓⁿ`. The polynomial is fixed by `det(1 − (t/q_v)Φ | H¹^{I_v})` for *every* geometric Frobenius and every t, with `∃!`. The prover must therefore show ℓ-independence and rationality, which is true by Grothendieck SGA7. The geometric Frobenius is characterized as σ(x)^{q_v} ≡ x. |
| `Restrictions` | The global and local sheaves are represented by A on the small étale site, `coeff` by `canonical`, and restriction by `pull`. So Ш = ker(H¹_ét(K,A) → ∏_v H¹_ét(K_v,A)). Étale H¹ = Galois H¹ = fppf H¹ for smooth A, so the p-part is correctly included. |
| `Dual`, `NT`, `Regulator`, `Neron`, `VolumeData` | The universal property of the dual (Poincaré); Néron–Tate pairing as $\lim \mathrm{ht}(nx,ny)/n^2$ through any proper model with log q_v-normalized degrees; the Néron mapping property; Lie-bundle cohomology cardinalities $q^{\dim}$. |
| `formula` | $\frac{\#Ш\cdot\mathrm{Reg}}{\#A_{tor}\#A^\vee_{tor}}q^{\chi(\mathrm{Lie})}\prod c_v$. This matches the paper (Thm 1.2, l.272–282) and the Kato–Trihan/Ulmer form ($\tau=q^{\chi(\mathrm{Lie})}\prod c_v$). The height sign is irrelevant because the regulator uses `\|det\|`. |

**Residual risks (low):**
- `Scheme.{0}` universe;
- T is chosen *before* X (harmless by iso-invariance);
- `Order.krullDim X ≤ 2` is the topological Krull dimension (correct for finite-type schemes over a field);
- Comparator was not run and `enable_nanoda: false` (unchanged from triage).

---

## 4. THE UNIFIED META-KEY across PRs #6 → #8 → #9 → #10

### 4.1 How the four PRs plug together [M citations]
- **#6 Euclidean tensor geometry** (ω = 9/4; Strassen spectral points) supplies **lower bounds**: "exchange of two tensor factors admits no block approximation" (Tate l.910, 1272; [MatrixExponent] l.694).
- **#8 ERH / Dedekind** supplies **ζ_F zero control**: Lemma B:dedekind with $\sum_{N\mathfrak p\le x}\log N\mathfrak p=x+O_F(x^{0.6})$. It also supplies the shared "wires / pressure / packets / Gaussian law for two wires" metric machinery of RH Part I.
- **#9 ATG / absolute spectral height** supplies the **arithmetic tensor product formula** ([ATG Thm 5.8], [I Thm 3.5]) and spectral heights of filtrations.
- **#10** assembles all of this into RH(E) → Sha → BSD, plus Tate → function-field BSD.

### 4.2 Stripped of jargon (Law 5): Stage A → Stage B
- **Stage A (encode):** turn the arithmetic object into **filtration-valued random variables** on a single space of sections.
  - Vanishing orders at torsion points, HN flags of local conditions, Frobenius-graph restrictions, and Brauer charges all become flags F with weight variables $w_F$.
  - Two flags have a joint law $\Pr(w_U\ge s,w_V\ge t)=\dim(U_s\cap V_t)/\dim V$.
  - The pairing $\langle U,V\rangle=\mathbb E[w_Uw_V]$ makes the cone of flags a CAT(0)/building-like metric space. Degrees and heights are expectations.
- **Stage B (decide):** apply **one domain-free comparison**. A **quadratic form evaluated twice by symmetric double counting** gives a positivity lower bound (Hodge index / Cauchy–Schwarz / second moment ≥ 0). Opposing it is an **entropy-type upper bound** (inclusion–exclusion over shared congruences / Sudakov packing / communication lower bound). The integer squeezed between them is read off as the limit of a normalized prime-power average.

**THE ONE BARE OPERATOR:**

> **`Squeeze(Φ) := positivity(⟨·,·⟩ on the filtration cone, by symmetric double count)  ≤  Φ  ≤  entropy/packing budget(shared local data)`**, applied to a normalized prime-power average Φ whose limit is an integer (rank, multiplicity, or "0 = no exotic class").

| Instance | Positivity side | Budget side | Integer read off |
|---|---|---|---|
| #10 BSD half A | 2 per height direction | m + Q from shared congruences | m ≤ r_an |
| #10 BSD half B | Gram second moment ⇒ rank 4r | packing return + slope | r independent points |
| #10 Sha | Lipschitz gain δ ≥ c/P on every difference | Sudakov packing ≤ 2H/log N | contradiction ⇒ bounded exponent |
| #10 RH(E) | energy E(P,w−μ) ≥ 0 (synthetic Hodge index) | local intersection saving | bounded B_m ⇒ zeros on line |
| #10 Tate | rank gap from opposite charges on a Frobenius graph | template compressibility vs #6 exchange lower bound | no non-algebraic Tate class |
| #8 ERH / abc / Vojta | same energy positivity over ζ_F | packets / prime-ideal budget | zeros on line; height inequalities |
| #9 Beal / FLT / spectral height | spectral height positivity of tensored filtrations | arithmetic tensor product formula | no solutions / height bounds |
| #6 Euclidean tensors | Strassen spectral point (monotone, multiplicative functional) | tensor rank / border rank budget | ω = 9/4; circuit lower bounds |

### 4.3 SOP-19 interposition result (`interpose_386.json`)
- 2/7 pillars hit: `optimization_quantization` (convex_covering_packing: lattice, packing) and `pure_math_formal` (spectral_inertia_duality via "hodge"; asymptotic_complexity_constructivity via "lower bound").
- The RAG hits are generic (S152, S263, S89, S126, S191, S85, S90, cave-expedition). This is a **weak signal**. The concrete transfers in §5 were derived by hand.
- Guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

---

## 5. RANKED DOOR-UNLOCK PLAYBOOK — top 8

These are ranked by (probability of a clean result) × (value) / cost. "0 smuggling" means each door states the first falsifiable check before any claim.

| # | Door (exact target) | Key | First obstruction / kill-gate to test | Class |
|---|---|---|---|---|
| **1** | **Clay-wording bridge.** A Lean (Mathlib) lemma: `WeakBSD E → ∃ c ≠ 0, ∃ r = finrank, L(s) = c(s−1)^r + o((s−1)^r)` near 1, i.e. Wiles' Clay Taylor form. This settles the triage dispute formally. | E1 (consumer) | (i) `meromorphicOrderAt` ↔ leading Taylor coefficient ≠ 0 (Mathlib `MeromorphicAt.order_eq_int_iff`). (ii) **Read Mathlib@d13f23b7 `WeierstrassCurve.LSeries` / `localPolynomial`** and confirm the bad-prime factors (split +1, non-split −1, additive 0) match the classical $L(E,s)$. KILL if the bad-prime convention is off. | **Fast (1 day, Mathlib)** |
| **2** | **Second-moment rank witness + separation sandwich in Pure-`Init`.** (a) A PSD d×d Gram with $\sum(\lambda_i-c)^2<c^2$ has rank d (BSD `st:10.35` with c = 1/4). (b) $2m\le W\le m+Q\Rightarrow m\le Q$. (c) The astra key: $U^*U>D$ ⇒ injective mod torsion. | E1 → our `math0` Witt-rank wall | (a) and (b) are elementary. The real test is whether the **Witt-rank wall** instance in `scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND2_B.md` §B.3 supplies a Gram matrix with the needed second moment. KILL if our wall's Gram is only PSD with no moment control (the astra key already notes "the Gram witness, support, and relation cost need separate proofs"). Reuse `astra_hard_peel/WittBounds.lean`. | **Fast (1–2 days, Pure-Init 4.36)** |
| **3** | **Packing-lemma transfer: `thermal:exact` discrete analogue → Minkowski–Davenport packing.** Prove or refute in exact ℚ: N flags with an exponential-moment budget H have a pair at distance ≤ 2H/log N, with tightness. | E2 → Davenport/Minkowski (`scratch/lpi173_blitz/neon_duo_davenport_4/FINDINGS.md`) | Exact-ℚ brute force over flags in $\mathbb F_2^k$/$\mathbb Q^k$ for small k, N, with Gaussian weights replaced by discrete laws. KILL if the bound fails for non-Gaussian laws (then it is Gaussian-specific and does not transfer to lattice minimality, which needs *integral* subrelations). | **Fast (2 days, Python exact + Init)** |
| **4** | **Congruent-number / Tunnell stress test.** `cor:tunnell` makes "n congruent ⇔ $R_8=2R_{32}$" unconditional. For squarefree n ≤ 10⁴ compute $R_8,R_{32}$ (Pure-Init verified counts). For every n with equality, search for a rational triangle witness; also run 2-descent on $y^2=x^3-n^2x$. | E1 (corollary) | KILL / alarm: $R_8=2R_{32}\iff L(E_n,1)=0$ (Tunnell–Waldspurger, unconditional), so r_an ≥ 1. A hit with **2-Selmer rank 0** forces rank 0 and would directly refute Weak BSD. Prior expectation: no hit (BSD-consistent data is vast). The output is a verified witness table, not a proof of BSD. | **Fast (1–2 days)** |
| **5** | **Promote Elliptic RH to a Comparator challenge, then do Sym² RH.** Step 1: a statement-only challenge from `HW.IsCompletion`/`EllipticRH` (today internal and unpinned). Step 2: Sym² (Gelbart–Jacquet) statement. | E3 | Step 1: check `∀ L Λ, IsCompletion → …` is non-vacuous, i.e. `CompletionExistence` is proved (it is, via `Modularity.completion`). Step 2 needs Sym² continuation, so it is Frontier; the paper's proof is uniform in m, but Newton–Thorne/GJ are not formalized. | Step 1 **Fast (1 day)**; Step 2 **Frontier** |
| **6** | **(a) Full BSD leading coefficient over ℚ.** Paper-level fusion 002 ⊕ 386 now covers **all E with r_an ≤ 1**. The remaining target is r ≥ 2 (e.g. 389a1). | E1 + missing bridge | The bridge is an **equality** version of the synthetic Spec ℤ ×_{𝔽₁} Spec ℤ intersection (a higher Gross–Zagier formula over ℚ, cf. Yun–Zhang over function fields) or a Weil-étale determinant. First test: does [I]'s energy $E(P,w-\mu)$ admit an **exact** (not ≥ 0) evaluation on a rank-2 profile reproducing $L''(E,1)/2$ for 389a1 numerically (compare with Ω·R·#Ш·∏c/tors² recomputed from LMFDB)? KILL if the energy is only defined up to o(1). | **Frontier** |
| **7** | **(c) BSD beyond ℚ.** `NumberField.WeakBSD` is **already defined for any number field K** in the challenge file. Target: E over real quadratic K (modularity known by Freitas–Le Hung–Siksek ⇒ continuation), then modular $A_f/\mathbb Q$ ($L=\prod_\sigma L(f^\sigma,s)$). | E1 + E3 + E2 (Sha already done for all A/k) | Engine 1 needs RH for L(E/K,s) and per-conjugate phases (GL₂ with coefficient field, not SU(2)), and the Frobenius recurrence at split primes of K. KILL-gate: does [I]'s phase construction (auxiliary curve $y^2=x^3-x$, ℤ[i]-actions swapped at inert primes) generalize beyond ℚ? Note that Sha finiteness for all A/k is already in Lean, so only the rank half is missing. | **Frontier** |
| **8** | **(d) Tate dim ≥ 3 / f.g. fields, plus (f) Bloch–Kato/TNC.** | E3 (Tate); E1 wall (BK) | Tate: pure engineering, porting Morrow/de Jong, Kahn, Ambrosi. Blocked on crystalline cohomology and Weil II in Mathlib. First sub-target: one-cycles via hard Lefschetz *given* Tate for divisors (a statement-level reduction). Bloch–Kato/TNC: same bridge as door 6 (exact leading term); the rank part for Sym^m is not claimed. Park it. | **Frontier** (Tate is engineering; BK is mathematical) |

**Explicit evaluation of the requested items:**
- **(a) Full Clay refined BSD over ℚ:** door 6. Open for r ≥ 2; the fusion closes r ≤ 1 at paper level.
  - Per §0.1, the *official* Clay statement is Weak BSD, which family 386 claims. The prize-relevant work is therefore **independent verification** (kernel build plus a human audit of [I]), not c_r.
- **(b) Sym^m RH:** door 5. Paper-uniform; the Lean gap is the automorphy inputs.
- **(c) Modular $A_f$ and totally real / general K:** door 7.
- **(d) Tate dim ≥ 3 / f.g. fields:** door 8. Engineering, not an obstruction.
- **(e) Goldfeld / effective MW / congruent numbers:**
  - congruent numbers: door 4 (Fast);
  - Goldfeld: paper-level corollary of 002/006 ⊕ 386 (algebraic ranks of twists 50/50 in {0,1});
  - effective MW: `cor:algorithm` terminates, but with **no runtime bound**, so effective heights remain open.
- **(f) Bloch–Kato/TNC:** door 8. Same wall as (a).
- **(g) Cross-pollination:**
  - **math0 / Witt-rank wall:** door 2.
  - **Minkowski–Davenport packing:** door 3.
  - **DAZE / `continuum`:** Engine 3 step 8 (a one-sided bounded sum ⇒ holomorphic Laplace transform ⇒ zero-free, Landau) is the same shape as the continuum "positive compression ⇒ square completion" X-row in `astra_hard_peel/HARD_PEEL_1K_REPORT.md` l.283. Transfer the *one-sided ⇒ two-sided via sign trick $Q_\pm$* (Lemma 11.5) as a test against the DAZE negative star-kernel obstruction (`scratch/lpi163_daze_full_paper/DAZE_UNIFIED_EXEC_SUMMARY.md`). Status: Stage-1 hypothesis only.
  - **abc-lean:** no direct transfer. #8's Vojta/abc rides the same energy positivity, but the abc-lean target needs an explicit radical estimate that none of these engines provides (status O, consistent with astra row l.279).

---

## 6. Risk register (what would break the claims)

1. **[I] (RH for E) is load-bearing for everything over ℚ.**
   - BSD needs $T_L\to r$ from it, and Sha uses its tensor product formula and packet estimate.
   - Its correctness rests on Ch 2–10 (abstract categories built by trimmed ultrapowers) and Thm 10.2's transposition symmetry, all unrefereed.
2. **Citation drift.** BSD cites [I, Cor 1.4], [I, Thm 12.3/12.5] and [I, Thm 11.4], but the bundled RH tex has no `st:12.3`/`st:12.5`, and its "1.4" is an equation label. The companion versions are out of sync, so these citations cannot be checked against the bundled copy.
3. **Lean ≠ paper route** (§0.4): Sato–Tate and Elkies have no visible Lean modules. Either they are formalized under opaque names (a landmark in itself), or the formal route differs.
4. **Nobody has built it.** The author did "not run Lean or Comparator locally", approvals were empty, and the PR merged in 45 s. Kernel-building 3.59M lines remains the single highest-value verification act (prior U-3a).
5. **Hard internal steps (by engine):**
   - BSD: `thm:score`/`u:arith` (~42k lines; uniform over layouts with laws fixed first).
   - Sha: `assembly:main`, where $c_{X,F}$ must be uniform in the growing auxiliary field K.
   - Tate: Thm 2.(iv) simultaneous approximation, plus the characteristic change in [Euclidean].
