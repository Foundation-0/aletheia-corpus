# RECEIPT — family-386 hard peel (`openai/math` PR #10 @ `da599f2c`), 2026-12-19
Full report: `MANUSCRIPT_386_HARD_PEEL.md`. Interposition: `interpose_386.json` (2/7 pillars, generic RAG, weak signal).
Coverage: 4 tex read in parallel (intro/sketch/endgame in full; ~40k-line middles by statement only); all 5 Comparator specs plus 12 top assembly files read in Lean; 0 leaf files scanned.
**Engine 1, Weak BSD (rank circuits / RADCOM).**
- HOW: the analytic rank is the limit $T_L=-\frac2{L^2}\sum(L-j\log p)\frac{A(p^j)\log p}{p^j}\to r_{an}$. This limit needs RH(E) from companion [I].
- rank ≤ ord: one degree change of flags is counted twice, giving the sandwich $2m\le W\le m+\mathcal Q$.
- ord ≤ rank: $\det(I+\mathrm{diag}(u)D)^r$ ⇒ Gram rank ≤ 4r; a second moment $\mathbb E\sum(\lambda_i-\frac14)^2=O(1/n)$ ⇒ rank exactly 4r; packing plus slope minimization then yield r independent points.
- WHY it beats GZ/Kolyvagin: it never uses $L'(1)$ (which is 0 for r ≥ 2); it reads r as the $T^2$ coefficient of the whole explicit formula.
- WALL: every controlled quantity is a normalized limit, the regulator is orthonormalized away, ⊗ℝ erases the ℤ-structure, and Sha is unused. So $c_r$ is invisible.
- Missing bridge: an exact leading-term identity over ℚ, either a higher Gross–Zagier formula (Yun–Zhang analogue) or a Weil-étale determinant.
- Fusing with family 002 gives the full formula for every r_an ≤ 1 (paper level). The open wall is r ≥ 2.
**Engine 2, Sha (descent → packing).**
- HOW: Sha[n] is finite (Lang–Tate), so only the exponent needs bounding. Place the cube of $2^{m_0}$ multiples in a CAT(0) cone of flags with $\langle U,V\rangle=\mathbb E[w_Uw_V]$.
- Sudakov-type packing gives a pair with $d\le 2H/\log N$, with no volume argument.
- A large period gives a Lipschitz gain $\delta_e\ge c/P$ on every nonzero difference. Then $c/P\le P^{-4}$ is a contradiction.
- WHY unconditional: it uses no L-function of A, only heights, Chebotarev, HN slopes and entropy, plus [I] and ERH. That covers all A/k. It is ineffective.
- Lean `tateShafarevich` = classical Ш. Kernels agree via henselization and real-closure comparisons, and the comparator injects into the internal Ш that uses $A(\bar k_v)$.
**Engine 3, RH(E) and Tate.**
- RH: Weil's Hodge index is transported to a synthetic $\mathrm{Spec}\,\mathbb Z\times_{\mathbb F_1}\mathrm{Spec}\,\mathbb Z$, giving energy $\ge0$. Frobenius phases $h_p^j$ and the sign trick $Q_\pm$ give $B_m(d)=O(1)$; the Laplace transform is then holomorphic, so all zeros are on the line.
- Tate: a non-algebraic Tate class yields Brauer charges, which force a rank gap on a Frobenius graph. Tensor amplification plus compressibility then contradicts the #6 exchange lower bound.
- The Lean stops at m = 1 and dim ≤ 2 for engineering reasons (automorphy inputs; Morrow/de Jong, Ambrosi, crystalline cohomology), not because of a mathematical obstruction.
**Unified meta-key (#6 → #8 → #9 → #10).** Encode the object as filtration-valued random variables on one space of sections, with joint law $\dim(U_s\cap V_t)/\dim V$. Then squeeze: positivity of the double-counted quadratic form ≤ Φ ≤ an entropy/packing/communication budget, and read the integer off a normalized prime-power average.
**Spec-fidelity verdict.**
- `weakBSD`, both Sha statements, Tate and FF-BSD are faithful. The `∃ Picard/Kummer/AllPrimes/Restrictions` existentials are rigid, not vacuous.
- CORRECTION: Wiles' official Clay statement is c(s−1)^r with c ≠ 0 and r = rank, i.e. Weak BSD. The triage's "overstated" flag should be downgraded (verify against the Clay PDF).
- NEW: the Lean contains `XL.Modularity` (every E/ℚ is modular via Taylor–Wiles patching), which `386.md` does not advertise.
- Open audit items: Sato–Tate and Elkies are used in the papers but no Lean modules for them are visible; BSD↔RH citation numbering has drifted; EllipticRH is not a Comparator challenge; nothing has been built yet.
**Top 5 doors to hit first.**
1. FAST: Mathlib lemma WeakBSD ⇒ Clay Taylor form, plus an audit of the Mathlib `LSeries` bad-prime factors.
2. FAST: Pure-Init second-moment rank witness and the $2m\le m+Q$ sandwich, tested on our Witt-rank wall (reuse `WittBounds.lean`).
3. FAST: exact-ℚ test of the `thermal:exact` packing lemma for transfer to Minkowski–Davenport.
4. FAST: Tunnell stress test for n ≤ 10⁴. A hit with R₈=2R₃₂ and 2-Selmer rank 0 would refute Weak BSD.
5. FAST→FRONTIER: promote EllipticRH to a Comparator challenge (1 day), then Sym² RH, then full c_r for r ≥ 2 (Frontier).
