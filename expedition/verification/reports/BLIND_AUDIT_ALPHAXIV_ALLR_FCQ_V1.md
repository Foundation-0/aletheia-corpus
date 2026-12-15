# Blinded audit of the all-r Fuss–Catalan quasimodular tower

**Verdict — FAIL (v1.0)**

The audit covers the source manuscript, reading copy, bibliography, metadata, typeset paper and compilation record. Section and theorem numbers refer to v1.0. The two original tables reproduce. The universal claims exceed the evidence.

## Blocking findings

**B1 — Theorems 6.1 and 6.2, abstract and metadata.** Put $L_m=[w^m]\log H$ and $M=(p-1)/2$. The proof establishes the exponential formula for the recursively defined $L_m$ and, for every prime $p\ge5$, the coefficientwise congruence
$$\Psi_{p,M}\equiv -pL_M\pmod{p^2\mathbb Z_{(p)}[E_2,E_4,E_6]}.$$
The explicit identification $L_m=B_{2m}E_{2m}/(2m(2m)!)$ has hypotheses $1\le m\le10$. Both lookup tables default to zero outside that range. Their finite comparison cannot justify replacing the main term at arbitrary weight. The proof normalises the recursive term by its value at $(1,1,1)$, a unit. A classical all-weight identification needs a separate argument.

**B2 — Theorem 6.2.** The bound on the cusp valuation after division by $p$ is $\ge1$, while the leading valuation is $-1$. Hence the gap is **at least 2**. At $p=23$ the coefficients of $E_{22}$ and $E_4E_6\Delta$ in the depth splitting of $\Psi_{23,11}/23$ are
$$-\frac{29335391064743}{16251307021061624860508160000},\qquad
-\frac{134220683144021}{240640531850267889500160000}.$$
Their valuations are $(-1,2)$, giving **gap 3**. The derivative splitting gives $(-1,1)$. This refutes simultaneous equality at every prime. A zero cusp has valuation $+\infty$.

**B3 — Theorem 6.2 and §8.** The uniform formal decomposition is the derivative splitting. It gives a homogeneous holomorphic polynomial of constant value one, a zero-constant cusp and a derivative remainder. Its statement does not supply a second universal decomposition in the classical basis. For the depth splitting, set $E_2=0$ in the divisible error, divide the remaining terms by $E_2$, and remove the modular constant along the normalised main term. State this deduction separately and define the depth coefficient. Divisibility is coefficientwise in the indicated lattice. An arbitrary rescaling of a cusp basis need not preserve it.

**B4 — Abstract, §§1, 4 and 8.** The introduction assumes the bivariate identification later labelled conjectural. The special seed is never defined independently of the claimed column formula. Define it by $\Phi(t e^{-t/2}H(t^2))=e^t$, specify the unit branch and distinguish the formal flow from its proposed bivariate evaluation. The abstract ladder requires a derivation, $8\theta J_0=(E_2-1)J_0$ and $J_{m+1}=(8\theta+1)J_m$. The classical series inputs and the substitution are outside this proof. The diagonal also follows directly from the lowest powers of $x$.

## Other findings

- **N1 — §2.** Evaluation at $(1,1,1)$ combines weights. The weight-zero projection takes the scalar monomial alone. The values $1$ and $25/24$ at $(r,k)=(0,3)$ are correct. Arbitrary coefficient maps need not have bounded weight. The bound applies to individual column polynomials.
- **N2 — §§3–4.** Distinguish the seed defect from the generator $E_2$. Require a unit seed, rational flow parameters, $g\ge1$ and vanishing below $g$. Bound the slice index by $0\le2j\le k-1$, use $r_*(k)$ column by column, and require integer $0\le s<k-1$ in the root criterion. The weight-two multiplier has no root at $k=3$. At $k=6$ the quadratic term combines with the linear term in all three channels.
- **N3 — §8.** The submission specification has 16 placeholders and the solution discharges all 16. The separate arithmetic companion lies outside those targets. The 107 audited declarations are a selection, not a census. The blanket claims about placeholders and replay conflate the specification, solution and shared proof library.
- **N4 — §1 and bibliography.** Hanna conjectures coloured-partition identities for columns 1 and 2 in [A355350](https://oeis.org/A355350) and [A355360](https://oeis.org/A355360). Flowers treats integer parameters, with columns 3–5 at zero. [Raney](https://doi.org/10.1090/S0002-9947-1960-0114765-9) is 94(3), 441–451 (1960). The printed 107, 238–247 is wrong. Jacobi's 1829 work is a book. The Andrews–Rose record lacks a journal year field and the reading copy omits its DOI.
- **N5 — §§6–7 and rendering.** The printed valuation macro concatenates two subscripts. The running title is clipped and the witness table and disclosure overflow. The table mixes primes and composites. At $k=21$ the failure concerns extending the divisibility to the factor 7. Both cusp valuations are zero after division by 21 and one before division.
- **N6 — Metadata and evidence.** The abstracts differ in scope. The subject code 11B39 concerns Fibonacci and Lucas numbers. Use 11F33 for modular congruences. Separate the two truncations and distinguish normalised column coefficients from triangle indices.

## Verification record

The shared proof sources and recorded axiom list agree between the two snapshots. Source checks matched all 16 signatures, shared definitions and declarations. The 11 proof files contain no proof holes or new axioms. The 107 distinct recorded entries split as 14 flow, 11 quasimodular, 30 column and 52 arithmetic results. Each lists only `propext`. The public comparison permits `propext`, `Classical.choice` and `Quot.sound`. The recorded library replay and submission checks passed. No fresh local build or replay was performed.

Exact rational checks reproduced the gap windows, group law and differential equation through degree 7 for gaps 1–3. Five parameters gave zero bilateral residual through degree 8 in $xy$ and degree 18 in $q$. Both live triangles matched all 91 entries through row 12. The bridge matched 11 parameters and columns 1–13 modulo $x^{24}$. The four-way comparison matched 1,800 normalised coefficients for nine integers, columns 1–8 and degrees 0–24. All ten perturbations were detected.

Both weight-12 systems have rank 7 and reproduce all four printed scalars. At 13, 17 and 19 the two pairs are $(-1,1)$ after division. At 15 the derivative leading valuations at 3 and 5 are $0,-1$. The polynomial congruence passed at 5, 7, 11, 13, 17, 19 and 23. At weight 22, two full-rank systems of order 16 in monomial coordinates agree with the series calculation through $q^{18}$. This additional finite check does not extend the formal range.

Live records confirmed [Kaneko–Zagier](https://doi.org/10.1007/978-1-4612-4264-2_6), the [Andrews–Rose preprint](https://arxiv.org/abs/1010.5769) and [journal article](https://doi.org/10.1515/crelle.2011.179), [Jacobi](https://www.e-rara.ch/zut/content/titleinfo/1234083) and [Ramanujan](https://ramanujan.sirinudi.org/Volumes/published/ram18.html). All three DOI records and the preprint identifier resolve.
