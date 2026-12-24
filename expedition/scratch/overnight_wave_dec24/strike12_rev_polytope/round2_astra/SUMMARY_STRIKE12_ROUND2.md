# Strike 12 Round 2 | Verdict

1. **RP-4 closed on every asymmetric slice.** For any genuine pair on the balanced triangle, `7a²−2a−1 < 0`.
   With `d=1−a` and light weight `w` the decisive coefficient satisfies
   `4aB = (2a(a−w)−d²)² + d²(7a²−2a−1)`. Two cyclic AM–GM bounds finish the proof.
   The sharp supremum is `(1+2√2)/7`. The corner `(0,1,1)` violates reciprocal support.
2. **RP-AllN proved.** Tight-set contraction with labeled ports gives `F_N = cl(conv(R_N)) = T_N`.
   At five vertices the dimension is 20, with 2,451 vertices and 709 facets. All 136 exact targeted LPs agreed.
   Arbitrary forest splitting fails. The half-weight triangle is a fractional lifted vertex even at exact maxima.
3. **Balanced cycles.** One head attains `1/2`. All higher entries below are unattained suprema.
   - C₃ has rank-two value `(1+2√2)/7` and rank three onward `2/3`.
   - C₄ has rank-two value `4/7`, rank three `2/3`, and rank four onward `3/4`.
   - C₅ has rank-two value `1−1/(2+3t/4)` where `3t⁴+4t³=1`, `0<t<1`.
   - C₅ rank three gives `1−1/(3+(s²−2s³−s⁵)/(1+s³))` where `s⁶+3s³+3s=1`, `0<s<1`.
   - C₅ rank four gives `3/4` and rank five onward `4/5`.
   - General rank two gives `1−1/(2+(n−1)t/n)` for `n=k−1`, `nt^(n−1)+(n−1)t^n=1`, `0<t<1`.
   - Exactly `k` heads are needed to approach `1−1/k`. The general intermediate-rank construction is a lower bound.
4. **Audit.** Strong tournament and cycle inequalities are strict even for nonnegative heads with positive degrees.
   Single-head approximation applies to forest generators. Mixtures are needed for the whole hull.
   The old Pell pair used a limiting corner. The verifier constructs a genuine rational pair above `204/373`.
   Historical restart and dual LP counts lack replay data. No priority claim is made.

**R4** ran CPU-only in all three requested modes, with zero stderr and matching stdout for each script.
Round 1 reproduced 122 checks and 5/5 faults. Round 2 passed 28,583 checks and 9/9 faults.
Round 2 stdout SHA-256 `7a29e6d027600ee85e74349933918ef4dbc0ca6ff4804b20d3d269077a53e52f`.
Verifier SHA-256 `47a7be71dfc6e6047d4fb3e2d5e2008e5dd47c7d0fecfbd051d9a38b1bf39916`.
**Lean handoff.** Four `Init` identities compiled on Lean 4.37.1 with standard axioms only.
The full theorem port remains for Round 3. See `ROUND2_AUDIT_AND_LEAN_BLUEPRINT.md` and `receipts/`.

