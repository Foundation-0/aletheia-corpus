# S6 · Five-path convergence
S1 vs S5 — 287 source wrappers, 292 expected probes, five focused checks, no full replay here. S1's 69 P / 140 F / 78 W are semantic judgments.
S6B overcorrects on “statements only”. T/PolynomialMaps and T/Mordell contain proofs of fueter_polya_conjecture and mordell_uniform. External equivalence remains a separate test.
Seed feeds the shared lift. Zeta uses Castelnuovo–Severi, recurrence Positivity uses the arithmetic dichotomy, Period requires ratio data.
**Full norm.** HasFullNorm.inner_digitPoint_info assumes full norm, uniform Y and V.FactorsThrough Y.
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a
\(\operatorname{profileMass}(a)=\sum_k\int\sum_i a_{ki}(\mu)\,d\mu/\mu\).
(A) \(\langle\zeta_{b_s}(V),\zeta_{b_z}(V)\rangle=\operatorname{logInner}(b_s,b_z)=(\log2)\,E(\min(s,z)).\)
\(\sup_{z\in\mathbb N}(qz-E(z))=\min_{0\le f\le1,\ \mathbb Ef=q}\mathbb E[Uf].\)
(B) \(B\le2iA,\qquad u+i<j,\qquad E(w)>2E(z)+8B\tau.\) Bounded loss still forces \(\log_2m=D/512+O(1)\).
**Proposed 84 → 74 → 72.** \((m,D,i,u,j,r,e)=(128,5632,256,2473,2730,6400,1),\qquad g=11B,\quad \tau=1/16 .\)
\(D(h-\rho)<(j+96D/r)h=2814.48h<2816h=Dh/2 .\)
\(\log_2 T\le20\cdot211815584\cdot4000\cdot6400\cdot129\cdot263=3679368867004416000000<2^{72}.\)
Rational \(h\le2\rho+2^{2^{72}}\) remains conditional on the moment, tail and chart work. The appendix checks limited implications.
**Propagation.** \((d-\lambda w_{\rm rad})L\le E_0'+a_0+\lambda b_0+o(L).\) Positive cost requires \(Q_{\mathrm{syz}}=d/w_{\rm rad}>\lambda\) for strictness.
(E) \(d>w\iff s>r+1+\deg R_{\rm out}.\) At slope two on the line require \(2s>d+4+2R_{\rm out}\).
vojta_explicit retains exceptions. AbcManyTerms requires joint gcd and no zero proper subsum, with \(\theta+\sum_{i\notin J}1/p_i<1/C_s\).
**#977.** Slope two gives the large-prime result. Full abc gives, for fixed integer \(a\ge2,\ 0<\eta<2\),
\[\boxed{\sum_{\substack{p\parallel a^n\pm1\\p>n^{2-\eta}}}\log p=n\log a-o(n).} \tag{G}\]
Odd simple primes here are non-Wieferich. Fixed-field normalized log norms give \(nh+o(n)\). Subfield RH separates all subset square classes by quadratic tests.
**S6B kills.** No identical pairings, continuous bypass, unrestricted Strassen separation or blanket proof certification. No primitive-root inference or universal variety.
**Survivors.** Catalytic exclusion extends on paper to mixed menus with ratio \(e^{n\delta}\). Full norm preserves the Gibbs matrix. Legendre duality retains fractional atoms.
## Ranked strikes
1. Mathlib filtered order product (F) and multiplicity lemma, then conditional (G).
2. Mathlib joint-support inequality and gap, then conditional factorial_three_high and four_uniform with degree 8 excluded.
3. Seed-only mixed routing obstruction.
4. Rational 72 moment bounds and chart replay.
5. Reduced pullback with explicit exceptional locus.
