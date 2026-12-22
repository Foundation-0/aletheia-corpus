# Independent Sign-Off Audit — Erdős 23 Neighbours Package (blinded, pre-publication)

**Scope of inspection.** `paper.tex` read completely in three slices (675 lines); `paper.md` read completely (751 lines) plus the required pattern checks; `references.bib`, `METADATA.json`, `ERDOS23_NEIGHBORS_CERT.json` read in full; all non-base85 logic of `probe_erdos23_neighbors.py` (lines 1–1060, 1823–1825) read in full. Per the audit brief and plan-mode constraints, the verifier was **not executed**; certificate arithmetic was audited by code inspection and cross-checked against the manifest. Lean-side claims (PR 309) and file-level SHA-256 digests in `METADATA.json` cannot be re-verified from inside this package and are assessed for consistency/attribution only.

---

## 1. Mathematical soundness & proof completeness — SOUND

**Theorems 1–2 (1/49, 1/81) and sharpness.** I re-derived the method end-to-end:
- Colour rules: `rules(k)` (verifier L64–84) generates exactly `{(0,1,1),(1,1,1),(1,2,2)}` for k=3 and the seven triples for k=4, matching Table 2 and the JSON `forbidden_triples` for K3/K4. Each rule is sound (odd closed walk ≤ 2k−1, or colour-minimality contradiction). I verified the enumeration logic manually for all sorted triples at k=3,4, including the correctly *allowed* (0,1,2) at k=3, (0,1,3)/(0,2,2)/(3,3,3) at k=4.
- Cut rows: P(mono) = [s_us_v+(2−s_u)(2−s_v)]/4; ordered sampling gives E[1_E·A] = (8/N²)E[#mono] ≥ 8F; row expectation ≥ 8Pr(t_j)(n²F−1). Matches `prepare()` (G, E/F entries with −8·const) exactly. The Z(G) normalization (§4.4) is correct, including Z ≤ L.
- Squares: H = RPRᵀ with P positive definite via fraction-free LDL (`ldl_pd`, L112–127 — Bareiss/Sylvester elimination, `exact_div` refuses remainders); conditional i.i.d. flag argument gives dᵀHd ≥ 0 for both 3-root and 1-root blocks. Block counts 8/14 match the derived layout (10−3=7 and 20−7=13 valid root types, plus one 1-root block).
- Symmetrization: only Φ_Σ (120 orderings) is signed; exchangeability gives E[Φ_Σ]=120E[φ]. The paper is explicit that single orderings can be positive (72/73, 31/32), matching the manifest. Contradiction step: n²F>1 ⇒ non-isolated v ⇒ roots (v,v,v) of type (2,2,2) with positive multiplier (enforced at verifier L428–429) ⇒ Z>0. No connectedness/min-degree/limit assumption; N=0 handled.
- Sharpness (Prop. 1): the m² cycles Z_{a,b} with labels a,b,…,a,b,a+b are edge-disjoint (each of the n label pairs determines (a,b), including (b,a+b) and (a+b,a)); deleting the V₀–V₁ edges leaves a path of parts. Valid for composite m. Twin lemma (all-N equivalence) is correct in both directions.

**Theorem 3 (650 / 2942).** Q ≤ 8εL; u_{pqh}=n(1_{p=1}+1_{q=1})−4 gives uᵀd_v = 2n·d(v)/N − 4 exactly (including sampled vertex = root, since c(v,v)=2≠1 and loops are excluded); Cauchy–Schwarz with K₀=wᵀP⁻¹w yields 2LK₀/n²·ε. Verifier recomputes w by exact solve, checks Rw=u on *all* rows, checks the cycle density vector spans the corank-1 kernel, and rounds up (`Kc >= K`, L463–464). Constants 650/2942 match Table 3 and JSON; non-optimality explicitly disclaimed.

**Corollary 1 (N ≥ 1).** Lemma 2 checked step-by-step: induced shortest odd cycle; two-neighbour distance-2 argument (t even, t≤2 ⇒ t=2); three-neighbour exclusion (4 ≢ ±2 mod odd ℓ≥5); incidence count forces ℓ=n and exact 2-regularity onto C; Step 5 residue check for n=7 ({1,3,4,6}) and n=9 ({1,3,6,8}) leaves only j−i=±1 — I verified all residues; Step 6 a_i=a_{i+4}, gcd(4,n)=1 ⇒ balanced. The verifier's `equality_classification` checks precisely these finite steps. The 4-regular bipartite counterexample to "regularity alone" is correct and checked.

**Corollary 2 (ed ≤ K_n ε^{1/3}N²).** Full proof audited: ε ≥ N⁻² ⇒ tN ≥ 1; Chebyshev |B| ≤ CtN; non-bipartiteness of H from Ct+t³ < 1/n²; ℓ≥n+2 forces a ≥ 4/(n(n+2)), excluded by t₀; |E| ≤ naN; class-size drift |a_i−a_{i+4}| ≤ 2βN propagated over ≤ n−1 steps; rebuilding with s_i ∈ {⌊N/n⌋,⌈N/n⌉}; edit cost mN + N((β+a′)N+m) = O_n(tN²). All inequalities check out, including the subtle d_{H'}(x) ≥ (2/n−a′)N with a′=(n+1)a and the kept-vertex edge accounting. Linear rate and optimal exponent correctly marked open.

**Theorem 4.** W₅ = 10#C₅/N⁵ is correct (triangle-free closed 5-walks are simple; repeat splits off a 1- or 3-walk). Threshold direction verified: N⁵/50500 > N⁵/60000, so "more generally" is the right direction; ratio 120/101 ≈ 1.19; 3125/50500 = 25/404 ≈ 6.2%. ν = 3672335/1 > 0 matches JSON and METADATA; the correction Φ_Σ + ν(120 − 5050·w) is implemented exactly (L526–531) and every orbit is required **strictly** negative, justifying the strict D₂ < N²/25 claim. Trade-off: E[n₁₂₂]=30S verified combinatorially (in triangle-free graphs c(x,z)=2 ⟺ common neighbour, adjacent pairs have none); S(C₅ blow-up)=2/25; slope floor (1/25−1/49)/(2/25)=12/49; (2/5)/(12/49)=49/30; S-threshold (24/1225)/(2/5)=12/245 — all match JSON TR. The dedicated 96-row/9-block/8-root-type certificate is distinct from K3's 28 rows, checked on all 279 orbits (`tf_structures` enforces 279; `tradeoff` enforces root-type coverage and ℓ₀>0). The Z(G) ≥ ℓ₀ = min L_t/a_t argument via ordered-variant counts a_t is correct.

**§8.2 / Table 4 barrier.** c_min(k)=ceil((2k−1)/3) verified for k=3..10 both by hand and against `obstruction_lower_colours` (L572–602), which checks both directions directly on the cycle: 3(c_min−1) < n ≤ 3c_min, minimal triples (1,2,2), (2,2,3), (3,3,3), (3,4,4), (4,4,5), (5,5,5), (5,6,6), (6,6,7), and "k−2 positive colours detect iff k≥5". k=4 needs colour 3 (3·2=6<7); k=5 (3,3,3) at vertices 0,3,6 and k=6 (3,4,4) at 0,3,7 confirmed. Table 4, JSON rows, and the falsified-list entry agree. Order-6 obstruction: 2000·3728561333 − 93·80150983996 = 3,081,154,372 > 0 (recomputed by hand), 93/2000 > 1/25; scope honestly narrowed to the implemented row family of PR 309's `checkcuts`, not kernel-checked. Screening: all 19 rows in Table 6 match JSON exactly; ratios recomputed (e.g. Coxeter 3/8, KG(7,3) 2/5, C₁₃(1,5) 150/169 highest non-cycle); equality enforced only at C₅/C₇/C₉/C₁₁ (L731–732). Spectral values 0.019098/0.007073/0.003350 verified against the exact minimal polynomials of cos(π/n) (4x²−2x−1, 8x³−4x²−4x+1, 8x³−6x−1) with monotone bisection; (n−4)/n² neighbourhood values correct. MaxCut/Ising identity H=2M−|E| correct and checked on all 64 four-vertex graphs.

## 2. Certificate & manifest consistency — CONSISTENT

Every numeric parameter in the paper cross-checks against `ERDOS23_NEIGHBORS_CERT.json`: bounds 1/49, 1/81; orbits 127/777; tight 32/73 (with 31/32, 72/73 positive orderings); cuts 28/79; block ranks (both lists verbatim); max nonzero symmetrized −4,270,657,376 / −10,123,179,192; max single 416,377,175,897 / 2,110,568,113,784; raw sums 5,597,318,920 / 51,413,414,640; C₇=650, C₉=2942; B25 ν=[3672335,1], nu_positive=true, thresholds 1/50500 and 1/60000, max sym −2,736,240; TR α=2/5, floor 12/49, S-threshold 12/245; colour-barrier rows; microscope brackets; all 19 screening rows; numeric-only margins. The verifier **enforces ν ≥ 0** structurally (`validate`, L211–214: integer type check excluding bool, explicit negative-ν RuntimeError, positivity requirement — no bare assert) and the tamper suite includes "negative nu" and "boolean nu". The `ceil((2k−1)/3)` barrier is checked directly, not assumed (`need(cmin == (n+2)//3)` plus sharpness inequalities). Embedded `CERTS` digests for K3/K4/B25/TR (L1051, 1123, 1545, 1686) match the JSON per-certificate `sha256` fields and Table 7 exactly. Layout/root types/flag codes are derived from the rules, not trusted from the payload — a sound anti-smuggling design. The "57 tampered variants" count reconciles: 53 `tamper_cases` + 4 receipt/arithmetic cases = 57.

## 3. Provenance & verification-category honesty — CLEAN

PR 309 (`1b0c483`, full hash `1b0c483d…383f0`) is consistently credited for the Lean kernel-checked k=3 theorem, sharpness, the 1/60000 pentagon theorem, and `verify_erdos23.py` (order-6 obstruction); PR 310 (`92341fd1`, full `92341fd1e8456abdf56422e90db7d8ccd876ad71`) for the embedded rational certificates, stability solves, trade-off, and screening. The 8-char prefixes are uniform across §1.2, §8.1, §10, Table 1, Table 7, `references.bib` (Math0PR/Math0PR2), and METADATA (`pr310_commit`/`_short`). File digests for the probe (`bd969f16…`) and manifest (`f9c071eb…`) agree across METADATA, bib, and Table 7. The JSON is everywhere described as "only the certificate summary and digest manifest", with full payloads attributed to the verifier and Lean files — matching reality (I confirmed the payloads are embedded base85+zlib in the probe). Table 1's categories are accurate: Theorem 2 "Lean port pending", Corollaries 1–2 "written proof", order-6 and screening "exact computation (not kernel-checked)". The verifier docstring itself warns digests detect accidental changes only — honest. Lean-build details (4.36.0/4.37.1, leanchecker, axiom subset) are external claims, consistently attributed, not verifiable here; no internal contradiction found.

## 4. Scope & prior-art honesty — CLEAN

Erdős Problem 23 (k=2) marked open in abstract, §1.3, Table 1, §9 item 5; k≥5 open including the explicit 4-vs-5-colour question at k=5 (§8.2, §9 item 2, §9.1); linear rate O(εN²) and optimal exponent open (abstract, §6.5, §9 item 3). Numerical solver outputs are quarantined (`numeric_only`, §8.4) with explicit "proves neither feasibility nor impossibility". Feru26's withdrawn claim is correctly described and not used; priority stated as provisional; the barrier claim is explicitly scoped to three-point rules in this colour semantics, "not a lower bound on what every proof or encoding needs".

## 5. Markdown parity & cleanliness — CLEAN

Pattern checks for `??`, `\ref`, `\cite`, `\begin{equation}`, `\label{`, `[sec:`, `[tab:` returned **zero matches**. All `\ref` targets in the tex resolve to defined labels. Spot checks (abstract, Table 1, §7.2/7.3, §8.2/Table 4, Corollary 2 incl. full proof, Table 7) plus a full read confirm section-by-section parity: identical constants, thresholds, hashes, commit IDs, table rows, and open-problem wording; section/table/theorem numbering agrees; references rendered as resolved author-year entries.

---

## Findings

**P0 (Blocker):** none.

**P1 (Major):** none.

**P2 (Minor):**
1. **`paper.tex` §5.3 / `paper.md` "Verifier checks":** the paper reports "a diagonal entry raised by 10⁶ was accepted", but the shipped self-test's acceptance control is diagonal **+1** (`self_test`, L998–1001) and the rejection case is +10⁹. The 10⁶ claim is plausible (slack ≈ 1.01×10¹⁰ per the manifest) but is not reproducible from the shipped suite. Align the text with the shipped +1 control or add a +10⁶ control case.
2. **`ERDOS23_NEIGHBORS_CERT.json` `equality_classification.proof`** says "written proof in the companion note", while Table 1 locates the Corollary 1 proof in "This paper" (and it is indeed in §6.4). Both can be true, but the wording should be unified to avoid ambiguity about where the authoritative proof lives.
3. **`paper.md` Table 7 formatting:** the caption sits *above* the table (Tables 1–6 place captions below), and the PR commit header rows are merged into the first data row rather than rendered as full-width header rows as in the tex. Content is complete and correct; purely cosmetic.

**Limitations (not findings):** the verifier was not executed and file/payload SHA-256 digests were not recomputed (read-only audit; base85 payloads not decoded); B25 block ranks and ℓ₀=3,400,719 are payload values absent from the summary manifest and could not be independently cross-checked; Lean kernel-checking claims rest on the externally referenced PR 309 artifacts.

P0 COUNT: 0
P1 COUNT: 0
P2 COUNT: 3
VERDICT: PASS
