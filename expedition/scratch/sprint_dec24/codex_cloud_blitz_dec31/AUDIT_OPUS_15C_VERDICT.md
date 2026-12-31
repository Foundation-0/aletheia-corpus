VERDICT: PASS | P0: 0 | P1: 0 | P2: 5

**Not executed.** This session has no interpreter, so I did not run `verify_folded_seam.py`. I hand-checked the proof, the code logic, the geometric and range checks, and the logarithms. The 5,199-cell and 21-level inequalities at the 10⁻⁷ level cannot be checked by hand. The PASS therefore depends on the script exiting with `PASS` on your machine. I only have consistency evidence for the output reported at `REPORT.md:120` (see section 2).

## P0
None.

## P1
None.

## P2

1. **Ambiguous slack pairs (`REPORT.md:120`).** "Minimum ordinary and enlarged slacks … are (13606,57423) and (2704,33570) respectively" can be read as ordinary = (13606,57423). The script (lines 252–253) prints one (ordinary, enlarged) pair per chart. Write "for H=.2821: ordinary 13606, enlarged 57423; for H=17/60: ordinary 2704, enlarged 33570".

2. **Undefined tags (`REPORT.md:3,13,15,17,69,129`).** `N0`, `N1` and `N2` are never defined. `N2` labels refuted claims at line 15 and an inline counterexample at line 69. Add a one-line legend.

3. **Incomplete benchmark provenance.**
   - `REPORT.md:13` cites only the author's own release and a "supplied" baseline. It cites no published lower bound and no source for the transfer method.
   - Script line 328 compares against `3629/6250` = .58064, which the prose never explains. It gives C ≈ 2.50485, consistent with the 2.5049 release.
   - Script line 332 certifies C(.5810363) ∈ (2.50327752623, 2.50327752624), which the prose does not report.

4. **Limited path tests (script 258–316, `REPORT.md:147`).** The eight paths cover a low or high first row, then low or high folds on both sheets. No path enters the restricted-high branch. None tests an actual AP triple, synchronization or carry exclusion. The proof does not depend on these tests, but the report should state the omission.

5. **Degenerate counterexample (`REPORT.md:69`, script 200).** The triple (.1,.6,.1) has equal endpoints. It does show a −1 carry, but a triple with distinct endpoints is more convincing, for example (.1, .6+ε, .1+2ε) with small ε>0.

## What I verified

### 1. Construction and 3-AP exclusion

**Constants.** A=.034, B=17/60, L₀=.501333…, c₀=.933333…, x₀=−.164667, κ=−.102, β=.301, J≈.33245, D≈.38462, p₀≈.35923, p₂₀≈.40538.

| Step | Result |
|---|---|
| Signed obstruction | Floors sum to ≥0 and caps to ≤3/2, so open intervals force the phase sum to be exactly 1/2. Each phase is then below its floor + 1/2. The next state sum is 2·½−1=0. The terminal sum is below .36, a contradiction. It holds for ordinary, enlarged, restricted and forced rows. |
| H=17/60 edge case | The restricted cap equals 1/2+bp/2 exactly. Strictness survives because the intervals are open. |
| Ordinary rows | C_p ≤ m(p)+3/4, with equality on [J,D]. Defect −1 forces low, high, low. The state sum is 2(−1)+2=0. |
| Separate floors | bF≤gE gives C_F≤1/2+m(E), so the midpoint is on sheet one and both endpoints are low. |
| Enlarged row cases | Endpoint bounds 2r−l≤.129<1/6, 1/2+l and 1/2+r all hold. Two seam endpoints are impossible because .95>.527. |
| Seam midpoint | The value c_t−1/2+v₁+v₃ lies in (L,1−d)⊂(0,1). There is no wrap ambiguity and the high fold is forced. |
| Seam endpoint | The identities for T+L/2 and T+K/2−1/2 both hold. D′−(T+u/2) lies in (−.8,.4), so it is 0 or −1/2. The value −1/2 needs sheet one with u>K, which is rejected. |
| Sheet formula | 2θ≡u−c_t+1/2+2β uses 3c=2 and matches 2T. |
| Angular row | The parity argument forces one F and one E. The effective sum is ≤0. The raw child sum is 2(x₀+c₀−c)=−2κ. The shifts cancel because β_{i+1}=κβ_i. |
| Depth | Forced rows always have at least two coordinates left. The three branches stay aligned in length in every mixed case. |
| Synchronization | Different sheets use identical raw maps. Tied phases on different sheets with separate floors lie below both switches. |

**Transfer to integers.**
- The defect e is constant on each stratum, integral, greater than −2 and not −1, so e≥0.
- The ψ identity is correct, and it needs q₂>−1/8, which is checked.
- The compactness argument, the ε-weighting, the oddness of Q and the bin width γ/(3Q²) are sound.
- Optimizing d gives √(8 log₂(1/λ)).

### 2. Rates and exponents

**Operator.** I re-derived R, W, A₁, A₂, A₃, the switch invariance and the donor split at F, E, J and D. The curvature bounds, the Collatz–Wielandt vectors and the V_n induction constants are also correct.

**Consistency of the reported slacks.** I assumed the ordinary minimum occurs at z=−1/2 on the lower-bound side, with quadratic loss 3607.5×10⁻¹².
- Chart 1 gives P(−1/2)≈17213.5/150000=.114757.
- Chart 2 gives P(−1/2)≈6311.5/55000=.114755.

The two agree closely, and a separate coarse estimate of the eigenfunction is compatible with that value. A coarse hand quadrature of the top enlarged level lands within about 1% of .581. This supports the reported output but does not certify it.

**Ceiling claim.** .5810382>.5810363, so the second lower witness refutes a universal .5810363 ceiling, given that the script passes.

**Logarithms, recomputed independently.**

| Rate | C | Claimed interval |
|---|---|---|
| .5810382 | 2.5032699878984 | <2.50326998790 ✓ |
| .581036 | 2.5032787165046 | (…71650, …71651) ✓ |
| .5810363 | 2.50327752623996 | (…52623, …52624) ✓, upper margin only ≈4×10⁻¹⁴ |
| .580733 | 2.5044809086933 | (…90869, …90870) ✓ |

The series tails are around 10⁻²¹ or smaller, so the exact comparisons can resolve even the tightest margin. The integer check also holds: 441/563=.7833037>.7833005 and 8·441/563<2.5033².

### 3. Code integrity

- **Arithmetic:** There are no float literals, no float-producing operations and no bare `assert`s. Every check raises through `check`.
- **Ordinates:** The hardcoded `heights` and the output of `propose()` are only trial vectors. Both witness inequalities are tested exactly against them, so the argument is not circular.
- **Formulas:** The primitives in `advance`, the `R` and `W` pieces in `prim`, the Green's-theorem sign, the orientation, the divided-difference cross-check, the clipping and `rest` are all correct.
- **State between charts:** `H`, `low`, `high`, the caches and the closures are refreshed correctly for the second chart.
- **Cell count:** 5,156 grid points plus J, p₀ and 42 preimages give 5,200 nodes, hence 5,199 cells ✓.
- **Listing:** By reading, the code embedded at `REPORT.md:150–483` matches the 334-line script. I could not run a byte comparison.

### 4. Scope and novelty

The report disclaims world priority, global optimality, identity with the lost charts and formal verification, and it says the search was numerical. The table bounds only the two stated recursions, not the whole parameter family. I did not check the linked GitHub release or its attribution.
