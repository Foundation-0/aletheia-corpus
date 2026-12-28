# SOP-27 Why-Peel: Ramsey Witness Audits and Mod-4 Lifting Obstructions

Independent blinded audit applying SOP-25 + SOP-27 recursive "Why?" peeling with the
mandatory 4-test false-bedrock sieve (T1–T4) to both tracks of the target report.

---

## Track B: General Rank-Deficit Lifting Lower Bound

### Bare operators (stripped)

| Operator | Definition |
|---|---|
| Binary decomposition | `D ≡ T (mod 2)`, `D = Σ_r u_r ⊗ v_r ⊗ w_r` over F2 |
| Parity defect | `b(D) = (D − T)/2 mod 2` (entrywise) |
| Jacobian tangent space | `im J_D` where `J_D(du,dv,dw) = Σ_r (du_r⊗v_r⊗w_r + u_r⊗dv_r⊗w_r + u_r⊗v_r⊗dw_r)` |
| Flattening rank | `mu_i(D) = min_X rk_F2 flatten_i(b + J_D X)` |
| Dual annihilator | `lambda ∈ ker J_D^T` with `⟨lambda, b⟩ = 1` |

### Recursive Why-Peel

**Why is a rank-R mod-4 lift blocked?** Because `b(D) ∉ im J_D`.
**Why is `b ∉ im J_D`?** Because there exists `lambda ∈ ker J_D^T` with `⟨lambda, b⟩ = 1`
(the syndrome `sigma ≠ 0`; left-kernel dim ≈ 1979 for 4×4×4 rank-47).
**Why does `Delta' ≥ mu_i` hold?** Because expanding the lift mod 4 gives
`L = D + 2·J_D(d) + 2·Σ e_s`, so `Σ e_s ∈ b + im J_D` (coset reduction), and
`rk flatten_i(Σ e_s) ≤ Delta'` since each `e_s` is rank-1.
**Why is `mu_i ≥ 2`?** Because for every nonzero `p ∈ F2^{d_i}`, no `E ∈ b + im J_D` has
`flatten_i(E) = p ⊗ Q` — certified by a dual `lambda_p` with `p^T flatten_i(lambda_p) = 0`.

### T1 — Prototype / Capacity / Bug Split

- **Prototype sound?** Yes. The Lean core (`LiftingCore.lean`) proves `lift_expand`,
  `coset_reduction`, `dual_certificate_excludes`, `lifting_lower_bound_mode1/2/3` from
  Init-only first principles. `LiftingToy.lean` is a kernel-checked non-vacuity instance
  (a=b=c=2, mu_1=2, 3 certificates covering all 4 parity patterns of p).
- **Capacity boundary:** The theorem covers extra terms `x_s` that each have an **even factor**
  (`x_s = 2·e_s` with `e_s` rank-1 mod 2). This is the scope boundary.
- **Bug split:** No prototype bug found. The C++ primal elimination (`mu.cpp`) and the
  independent Python checker (`verify_mu.py`) agree on all 7 schemas (rankJ, leftkernel,
  `b_in_imJ=False` all reproduced). The `idx()` and `nvars` products were already widened
  to `size_t` in a prior fix; residual `int` products at dimension-computation sites are
  flagged in Gate 5 but do not overflow for the actual input sizes (max NT = 6400).

### T2 — Basis / Metric / Representation Swap

- **Basis swap:** Modes 2 and 3 are obtained by axis permutation (`Term.sw12`, `Term.sw13`)
  with corresponding `evenIdx12/13` remapping — formally verified in Lean
  (`lifting_lower_bound_mode2/3` reduce to mode 1). The mu table is invariant under this
  swap up to dimension permutation, confirmed by the C++ logs.
- **Metric/representation swap:** The dual criterion (`lambda ∈ ker J_D^T`) and the primal
  criterion (syndrome span elimination) are exact F2 duals. Both were run: primal exhaustive
  (`mu.cpp`, all `2^{d_i}−1` vectors per mode) and dual certificates (`verify_mu.py certs`).
  They agree: `mu_i ≥ 2` on all 21 mode-tensor pairs tested.
- **No false bedrock from representation:** The result is representation-independent —
  it depends only on the coset `b + im J_D`, not on the choice of binary decomposition
  within the same mod-2 class (though different decompositions give different `b` and `J_D`).

### T3 — Dual / Quotient / Inversion Flip (SCOPE BOUNDARY EXAMINATION)

This is the critical test. The theorem statement requires each extra term `x_s` to have
an **even factor**. What happens under inversion/generalization?

- **`Delta = 1`, unrestricted `x_1`:** If `D + x_1 ≡ T (mod 4)` and `D ≡ T (mod 2)`, then
  `x_1 ≡ 0 (mod 2)` entrywise, so `x_1` automatically has all factors even — in fact
  `x_1 = 2·e_1` where `e_1` is the mod-2 reduction. **The even-factor hypothesis is
  automatically satisfied for `Delta=1`.** The bound `Delta' ≥ mu_i` applies unconditionally
  at `Delta=1`. Since `mu_i ≥ 2` on all tested schemas, **no rank-(R+1) lift exists**,
  confirmed.

- **`Delta = 2`, unrestricted `x_1 + x_2`:** If `x_1 + x_2 ≡ 0 (mod 2)`, then
  `x_1 ≡ x_2 (mod 2)`. Write `x_1 = 2a + r`, `x_2 = 2b + r` where `r` is the common mod-2
  rank-1 term. Then `x_1 + x_2 = 2(a + b + r)`. The sum `a + b + r` is a sum of **at most 3**
  rank-1 mod-2 terms, so `flatten_i(x_1 + x_2)/2` has rank **≤ 3** in all three modes —
  not necessarily ≤ 2. **The local tangent bound `Delta' ≥ mu_i` with `mu_i = 2` does NOT
  directly rule out `Delta=2` with unrestricted terms.** However, the exhaustive primal
  search shows `mu_i ≥ 2` (no rank-1 representative in the coset), and the upper-bound
  witnesses show `mu_i = 2` exactly for c3 (mode 2) and optf445 (mode 1) via even-factor
  pieces. For unrestricted `Delta=2`, the coset would need a rank-≤2 representative, which
  is exactly what `mu_i = 2` provides — so **`Delta=2` with unrestricted terms is NOT
  excluded** when `mu_i = 2`. This is consistent with the report: c3 and optf445 admit
  `R+2` lifts (with even-factor extra terms), and the table correctly shows `[2,3]` or `2`
  rather than claiming exclusion at `R+2`.

- **`Delta ≥ 3` or non-local mod-2 decompositions (different `D'`):** Outside the local
  tangent bound. If the extra terms sum to something not congruent to 0 mod 2, or if the
  base decomposition `D'` differs from `D` mod 2, the coset reduction `Σ e_s ∈ b + im J_D`
  does not apply. **These cases remain open** — the theorem is explicitly local to a fixed
  binary decomposition `D` and even-factor extra terms.

**T3 verdict:** The hidden scope boundary is real and correctly acknowledged in the report.
The even-factor hypothesis is auto-satisfied at `Delta=1`, partially restrictive at
`Delta=2` (allows rank ≤ 3, not ≤ 2, for the sum), and the theorem says nothing about
`Delta ≥ 3` or alternative mod-2 decompositions. No false bedrock — the boundary is
correctly drawn.

### T4 — Explicit True-Bedrock Certificate vs `FALSE_BEDROCK_SUSPECT`

- **`mu_i ≥ 2` (certified):** Exhaustive primal elimination over all `2^{d_i}−1` nonzero
  vectors `p` per mode, 0 feasible, reproduced independently by `verify_mu.py`. **TRUE BEDROCK.**
- **`mu_i = 2` vs `mu_i ≥ 3` (open):** On 14 of 15 `4×4` modes the value is in `[2,3]`.
  The `mu2` pairs run printed `FEASIBLE dim-2 subspace p1=16 p2=2184` for f444 mode 1
  (and `p1=32 p2=32904`), hinting `mu_1 = 2` for f444, but the witness `E` was not written
  and the result is **unverified**. The f444 dual-certificate stream (3 × 65535 lambdas)
  was generated but its independent check was stopped by the time cap. **OPEN — correctly
  labeled as open in the report, not claimed as proved.**
- **`m444` (integer rank-49):** `mu_i = 0` (b ∈ im J), rank-R lift exists. Correctly
  shown as the contrast case.

**T4 verdict:** `mu_i ≥ 2` is TRUE BEDROCK (exhaustive + independent recheck). `mu_i = 2
vs ≥ 3` is correctly flagged as OPEN. No `FALSE_BEDROCK_SUSPECT`.

---

## Track A: Ramsey Witness Audits, Non-Abelian Cayley Exclusions, Parity-Deficit Theorem

### Bare operators (stripped)

| Operator | Definition |
|---|---|
| Handshake sum | `Σ_v deg(v) = r·|E|` for r-uniform hypergraphs |
| Odd-order regularity obstruction | `n` odd, `r=2` ⇒ regular graph has even degree ⇒ `r ∤ n·Δ` blocks regularity at max edges |
| Cayley inverse-class pruning | Connection sets are unions of inverse classes `{g, g⁻¹}`; backtracking with clique-based pruning |
| Apex-transposition symmetry | `101 = 2×49 + 3` (two 49-orbits + 3 apexes) vs `86 = 83 + 3` (one 83-orbit + 3 apexes) |

### Recursive Why-Peel

**Why is `R(4,4,4;3) ≥ 102`?** Because an explicit 3-colouring of 3-subsets of 101 points
has 0 monochromatic 4-subsets (4082925 checked, group order 147).
**Why trust the colouring?** The verifier (`hverify.cpp`) independently enumerates the
full permutation group by closure, re-derives orbits by colex scan, and checks every
k-subset by plain nested enumeration — deliberately different method from the upstream
generator.
**Why are Cayley graphs excluded?** Exhaustive backtracking over inverse classes with
clique-based pruning; every pruned branch carries an explicit clique re-checked pairwise
against the group table (`cayley_verify.py`, no shared code with `cayley.cpp`).
**Why does parity block regular (3,6)-graphs at n=17?** `17×5 = 85` is odd, so
`Σ deg = 2·|E|` forces total deficit `85 mod 2 = 1`; a regular graph would need deficit 0.
Formalized as `parity_deficit_not_regular` in Lean.

### T1 — Prototype / Capacity / Bug Split

- **Prototype sound?** Yes. `hverify.cpp` uses full-group closure + colex orbit scan +
  plain k-subset enumeration. `cayley.cpp` uses inverse-class backtracking. `cayley_verify.py`
  is a completely independent Python reimplementation. All three agree.
- **Capacity boundary — D21:** The dihedral group of order 42 has 31 inverse classes
  (`2^31 ≈ 2.1×10^9` connection sets). The C++ search completed (6997379 nodes, 4 s,
  0 feasible). **The Python recheck (`cayley_verify.py`) exceeded the 120 s cap and was
  stopped.** This is explicitly logged in the report. **D21 rests on C++ exhaustive search
  only** — a single-implementation result for this one group.
- **Bug split:** No bug found. The C++ and Python implementations agree on all 11 groups
  where both ran. Leaf counts match exactly (e.g. 16777216/16777216 for AGL(1,7) and Z3×D7).

### T2 — Basis / Metric / Representation Swap

- **Group representation swap:** Groups are built from explicit models (cyclic, affine,
  dihedral, direct product) and distinguished by element-order statistics — an isomorphism
  invariant. The multiplication tables are exhaustively checked for the group axioms
  (identity, inverses, associativity) in `groups.py`.
- **Verification method swap:** C++ bitset DFS vs Python set-based recursion — completely
  different data structures and algorithms. Agreement across 11 groups is strong evidence
  against implementation-specific bugs.
- **No false bedrock from representation:** The Ramsey property is isomorphism-invariant;
  the order-statistic separation ensures the correct group is being tested.

### T3 — Dual / Quotient / Inversion Flip

- **Inverse-class quotient:** Cayley connection sets must be inverse-closed, so the search
  space is the quotient of subsets by the inverse pairing — `2^{#classes}` instead of `2^{n-1}`.
  This is the correct quotient and is exploited by both implementations.
- **Apex-transposition inversion:** The 101-point witness (`2×49+3`) is invariant under all
  3 apex transpositions but NOT under the copy swap (`hsym.log`). The 86-point witness
  (`83+3`) has NO apex-transposition symmetry. This asymmetry is a structural fingerprint
  consistent with the different group actions (AGL(1,49)×2 vs AGL(1,83)).
- **Parity inversion:** The parity-deficit theorem runs both directions: odd `n·Δ` forces
  non-regularity (obstruction), and the explicit 42-edge witness achieves the bound with
  exactly one deficient vertex (tightness). Both directions are formalized in Lean.

### T4 — Explicit True-Bedrock Certificate vs `FALSE_BEDROCK_SUSPECT`

- **Witness validity (certified):** Both hypergraph witnesses pass independent verification
  (`hverify.log`: 0 monochromatic, counts MATCH). **TRUE BEDROCK.**
- **Cayley exclusions (certified for 11/12 groups):** Dual-implementation agreement with
  explicit-clique certificates. **TRUE BEDROCK** for those 11.
- **D21 (single-implementation):** C++ only, Python recheck timed out. **Open caveat,
  correctly logged.** Not false bedrock (the C++ code is straightforward and the search
  space is fully explored), but single-implementation.
- **Parity-deficit theorem (certified):** Machine-checked in Init-only Lean with
  `decide +kernel` for all concrete instances. **TRUE BEDROCK.**
- **Circulant exclusion on Z17 (certified):** All 256 circulants fail, each with an explicit
  triangle or independent-6-set certificate checked in-kernel (`no_circulant_36`). **TRUE BEDROCK.**

**T4 verdict:** All headline claims are TRUE BEDROCK except D21 (single-implementation,
correctly caveated). No `FALSE_BEDROCK_SUSPECT`.

---

## Cross-Pillar Exact-Operator Check (Law 5, 0 Smuggling)

The two tracks share exactly one conceptual operator: **mod-2 linear certificates that
rule out a configuration without search**.

| Track A operator | Track B operator | Shared algebra |
|---|---|---|
| `Σ deg(v) = r·|E|` (handshake) | `b(D) = (D−T)/2 mod 2` (parity defect) | Both are mod-2 parity invariants of an integer structure |
| `r ∤ n·Δ` ⇒ not regular | `b ∉ im J_D` ⇒ no lift | Both are "syndrome nonzero" obstructions in a quotient of F2-vector spaces |
| Deficient vertex count `≥ 1` | `mu_i ≥ 2` (coset misses rank-1) | Both are lower bounds from a coset not containing a low-weight element |

**Typed-operator link to `Foundation-0/math0`:** The parity-deficit operator
(`handshake_uniform`, `parity_deficit_not_regular`) and the lifting-obstruction operator
(`coset_reduction`, `dual_certificate_excludes`) are both instances of the same algebraic
pattern: **an F2-linear syndrome map whose non-vanishing on a target certifies exclusion
from a coset**. No untyped or smuggled links — the connection is exclusively through the
shared mod-2 linear-algebra type. The Lean modules are separate (`V24.Parity` vs
`V24.Lifting`) with no cross-imports beyond the shared `Init` prelude, confirming 0 smuggling.

**Law 5 verdict:** PASS. The cross-pillar link is a typed operator identity (F2 syndrome
obstruction), not a smuggled analogy.
