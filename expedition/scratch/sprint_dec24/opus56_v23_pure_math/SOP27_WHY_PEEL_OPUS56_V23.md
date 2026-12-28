# SOP-27 Why-Peel: Recursive "Why?" Analysis of Two Surprises

Independent blinded technical audit. SOP-25 + SOP-27 recursive peeling with the
mandatory 4-test false-bedrock sieve (T1-T4) applied to both surprises in the
frontier report.

---

## Surprise A: Sec. 2.4 Non-Abelian Affine Quotient Gap

### The Surprise

The monochromatic triangle argument in Sec. 2.4 of the source document claims
that a monochromatic good triangle `i < j < k` forces `A_j^* A_j = 0` (the left
self-product of the middle column vanishes in the group algebra over F2). The
argument as written does not establish this.

### Recursive Why-Peel

**Why-1: Why does the argument need `A_j^* A_j = 0`?**
The classification lemma (Lemma 5) that transfers the small-column
classification to actual columns requires the left self-product `A_j^* A_j` to
vanish in the group algebra `F2[Aff(1,F)]`. This is the hypothesis of the
lemma; without it the lemma cannot be applied.

**Why-2: Why doesn't the triangle argument produce `A_j^* A_j = 0`?**
The matching on edge `(i,j)` gives `g_{i,s'} g_{i,s}^{-1} = g_{j,t'} g_{j,t}^{-1}`.
These are **right quotients** (terms of `A_j A_j^*`, i.e. `g g'^{-1}` with `g`
on the left). But `A_j^* A_j` consists of **left quotients** `g^{-1} g'` (terms
of the form `a^{-1} b` for `a,b` in `A_j`). In a **non-abelian** group like
`Aff(1,F) = {x -> ax+b}`, left and right quotients are different sets:
`g h^{-1} != h^{-1} g` in general. The triangle combines three edges to get
`g_{j,t'} g_{j,t}^{-1} = g_{j,s'} g_{j,s}^{-1}`, which is an equality of right
quotients, not left quotients.

**Why-3: Why does the abelian case work but the non-abelian case fail?**
In an abelian group ring, `g h^{-1} = h^{-1} g`, so left and right quotients
coincide and the parity argument goes through. In `Aff(1,F)`, the group
operation is `(a,b)(c,d) = (ac, b+ad)`, which is non-commutative when `a != 1`
or `c != 1`. The left quotient `(a,b)^{-1}(c,d) = (c/a, (d-b)/a)` differs from
the right quotient `(c,d)(a,b)^{-1} = (c/a, d - cb/a)` unless `b(a-c) = 0`.

**Why-4: Why is the fixed-point-free involution missing?**
Even if one could convert right quotients to left quotients, the parity
argument for `A_j^* A_j = 0` requires that the induced map `(t,t') -> (s,s')`
on ordered pairs of `A_j` be a **fixed-point-free involution** (pairing up all
`m^2` ordered pairs with no fixed points, so each group-algebra term appears an
even number of times). The argument never constructs this involution or proves
it is fixed-point-free. Without it, odd-multiplicity terms can survive.

### Bare Algebraic Operators

| Operator | Abelian group ring | Non-abelian `Aff(1,F)` |
|---|---|---|
| Left quotient `g^{-1}h` | equals right quotient | `!=` right quotient in general |
| `A^*A` (left self-product) | `= AA^*` | `!= AA^*` in general |
| Coset `gH` vs `Hg` | equal | distinct left/right cosets |
| Parity of `A^*A` from matching | follows if involution exists | requires extra hypothesis |

### T1-T4 False-Bedrock Sieve

**T1 (prototype/capacity/bug split):** Not a bug in implementation; not a
capacity limit. It is a **prototype-level gap**: the proof sketch confuses
left and right quotient structures that coincide only in the abelian case. The
prototype (abelian group ring intuition) does not transfer to the non-abelian
setting without additional argument.

**T2 (basis/metric/representation swap):** Is there a conjugacy or left-action
switch that repairs Sec. 2.4? **No clean repair found.** Switching from right
cosets to left cosets (or conjugating by an element) does not resolve the
issue because the fundamental asymmetry `g^{-1}h != gh^{-1}` persists under any
basis change in a non-abelian group. A repair would require an **extra
hypothesis** (e.g., that the matching induces a fixed-point-free involution on
ordered pairs, or that the columns satisfy a commutativity condition).

**T3 (dual/quotient/inversion flip):** Inverting all group elements maps left
quotients to right quotients and vice versa, but does not make them equal.
The dual/quotient flip exchanges the problem rather than solving it.

**T4 (explicit true-bedrock certificate):** `FALSE_BEDROCK_SUSPECT`. The
bedrock assumption "a monochromatic triangle forces `A_j^*A_j = 0`" is not
certified. The exact falsifiable check is:

> **Falsifiable check:** Does there exist a configuration of three columns
> `A_i, A_j, A_k` in `Aff(1,F)` with a monochromatic good triangle (same
> cross-pair matching on all three edges) such that `A_j^* A_j != 0` in
> `F2[Aff(1,F)]`?

The exhaustive probe (`a1_ramsey_probe.py`) over 210 four-element subsets
(slopes +/-1, translations 0..4) found **no counterexample** in 4 seconds. The
1820-set pool (`--full`, slopes +/-1,+/-2) also printed "none" in a prior pass.
This means the gap is **unrepaired but not refuted**: the conclusion may still
be true, but the proof as written does not establish it.

### Verdict on Surprise A

Genuine obstruction without an extra hypothesis. The left/right quotient
asymmetry in non-abelian `Aff(1,F)` is a real mathematical phenomenon, not a
notational issue. Theorem A remains a **candidate** (conditional on repairing
Sec. 2.4 and Sec. 2.5). Novelty tag: **N1** (new gap identification).

---

## Surprise B: `w=8, d<=24` Wall Escape to `4x10` Ceiling `40` + `P=127` Cofactor `36`

### The Surprise

The two-block `w=8` CSS lift with all-ones `3x8` support `J_{3x8}` has cofactor
ceiling `min_J Gamma_J = 24`. The pair-deleted `4x10` support (row `i` zero on
columns `2i, 2i+1`) achieves ceiling `40`. Yet `4x11` drops back to `24`. At
`P=127`, an explicit isotropic instance has least cofactor weight `36` in both
sectors.

### Recursive Why-Peel

**Why-1: Why does `J_{3x8}` hit exactly 24?**
For the all-ones `m x N` support, every `m x m` submatrix has permanent `m!`,
and every `(m+1)`-column set `J` gives `Gamma_J = sum_{j in J} perm(S[:,J-j]) =
(m+1) * m!`. For `m=3`: `Gamma_J = 4 * 6 = 24` for every `J`. This is a
**support-level** property, not a weight-level law.

**Why-2: Why does pair-deleted `4x10` hit 40?**
The pair-deleted support has row `i` zero on columns `2i, 2i+1`. This zero
structure breaks the uniformity: some `4x4` submatrices have permanent 0
(when a row's zero-pair is fully inside the column set), and the nonzero
permanents vary. The minimum over `J` of `Gamma_J` rises to 40 because the
zero-pair structure forces certain column combinations to have higher
permanent sums. The bare operator is: **permanent of `m x m` submatrices of
`(m)x(m+1)` column subsets under a zero-pair matching constraint**.

**Why-3: Why does `4x11` drop back to 24?**
Adding an 11th column introduces new `(m+1)`-subsets `J` that include the new
column. Some of these new `J` sets avoid the zero-pair obstruction and achieve
lower `Gamma_J` values, pulling the minimum back down to 24. The pair-deleted
structure that helped at `N=10` (least even column count for 4 rows with a
fixed-point-free pair partition) is diluted at `N=11`.

**Why-4: Why does `P=127` achieve cofactor weight 36?**
The cofactor ceiling `Gamma_J` is a **support-level upper bound** on the
weight of Cramer (cofactor) vectors. The actual weight of a cofactor vector
depends on the **exponent assignment** (the monomial entries `t^{h_j}`), not
just the support. At `P=61`, the best found instance has cofactor weight 24
(the support ceiling is not tight). At `P=127`, a better exponent assignment
pushes the least cofactor weight to 36. The support ceiling of 40 is an
**upper bound**; the realized cofactor weight (36) is below it.

### Bare Combinatorial Operators

| Operator | `J_{3x8}` | Pair-deleted `4x10` | `4x11` |
|---|---|---|---|
| Support `S` | all-ones `3x8` | row `i` zero on `{2i,2i+1}` | row `i` zero on `{2i,2i+1}` + col 10 |
| `perm(S[:,K])` for `m`-subset `K` | always `m! = 6` | varies (0 to higher) | varies |
| `Gamma_J = sum_j perm(S[:,J-j])` | always 24 | min 40 | min 24 |
| Realized cofactor weight (P=127) | n/a | 36 (below ceiling 40) | n/a |

### T1-T4 False-Bedrock Sieve

**T1 (prototype/capacity/bug split):** Not a bug. The `24` wall is a
**prototype-level** property of the `J_{3x8}` support (all-ones `3x8`), not a
capacity law of weight 8. The escape is achieved by changing the **support
prototype** (pair-deleted `4x10`), not by pushing capacity.

**T2 (basis/metric/representation swap):** The "bedrock" that `24` is a `w=8`
law is **false bedrock**. It is a property of one specific support. Swapping
the support representation (all-ones -> pair-deleted) changes the ceiling from
24 to 40. T2 **repairs** the false bedrock: `24` is not fundamental to `w=8`.

**T3 (dual/quotient/inversion flip):** The cofactor vectors are kernel
elements of `H_X` (Z-type logicals) and `H_Z` (X-type logicals). The dual flip
(`X <-> Z`) gives symmetric results (both sectors show 36 at P=127). No
asymmetry to exploit here; the CSS construction is self-dual in this family.

**T4 (explicit true-bedrock certificate):** The cofactor ceiling `40` is
**strictly an UPPER BOUND**, not a true distance. The true minimum distance
could be lower due to **non-cofactor logicals** (kernel elements not in the
Cramer/cofactor family). The exact falsifier is:

> **Falsifier:** Compute the minimum weight of all non-cofactor logical
> operators for the `P=127` instance, or find any logical operator of weight
> `< 25` (which would show the true distance is below the old wall despite the
> cofactor ceiling of 36). Secondary falsifier: check 2-row and 3-row
> quasi-cyclic combinations that might produce lighter logicals outside the
> cofactor family.

**Tag: `40` is an UPPER BOUND (cofactor ceiling), NOT a certified minimum
distance.** The scope disclaimer in the report is accurate.

### Verdict on Surprise B

The `24` wall is a support-level artifact, not a fundamental law. The pair-deleted
`4x10` support genuinely escapes it at the support level (ceiling 40), and the
`P=127` instance realizes cofactor weight 36. However, **true minimum distance
is not yet certified**; a non-cofactor logical could be lighter. Novelty tags:
**N1** for the `4x10` ceiling 40, the exhaustive support histogram, the
`P=127` cofactor-36 witness, and the refutation of the prior falsifier.

---

## Cross-Pillar Exact-Operator Check (Law 5, 0 Smuggling)

Mapping only exact mathematical operators to existing pure-math studies in
`Foundation-0/math0` (repos/math0), with no vocabulary smuggling:

| Exact Operator | math0 Study | Relationship |
|---|---|---|
| Left/right regular action asymmetry in non-abelian group algebras | `qldpc-exact-certifier` (`FinGroup.left_right_comm`, `FinGroup.twoBGA_css_orthogonal`) | Direct match: that study proves left and right regular actions commute over F2 regardless of abelianness, and witnesses non-abelian `d_X != d_Z` asymmetry over `Z_7 rtimes_2 Z_3`. Surprise A's left/right quotient gap is the **same operator** (non-commutativity of left vs right multiplication in group algebras). |
| Cofactor/Cramer vector ceiling for quasi-cyclic CSS codes | `qldpc-exact-certifier` (exact minimum-distance certification vs witnessed upper bounds) | Direct match: that study tags distances as `EXACT_CERTIFIED` only when lower=upper bound; otherwise `UPPER_BOUND_WITNESS`. Surprise B's cofactor ceiling 40 is exactly an `UPPER_BOUND_WITNESS` in that taxonomy. |
| Permanent of 0/1 submatrices as support ceiling | `qldpc-z-torsion-and-margin-bridge` | Related: quasi-cyclic LDPC structure and margin analysis. The permanent-sum `Gamma_J` is a support-level bound distinct from torsion/margin operators. |
| Affine group `Aff(1,F)` non-abelian structure | `affine-zpoly-counterexample` | Related: affine geometry over finite fields. That study concerns Z-polynomial log-concavity counterexamples in affine/projective geometries; the group-theoretic operator (non-abelian affine group) is shared infrastructure, not the same theorem. |
| Pair-partition lift CSS construction | `qldpc-exact-certifier` (two-block group-algebra CSS) | Direct match: pair-partition lifts are a special case of two-block group-algebra CSS constructions. |

**Law 5 compliance:** All mappings use exact mathematical operators (group
algebra left/right actions, Cramer cofactor vectors, support permanents,
pair-partition lifts). No vocabulary smuggling: terms like "ceiling", "wall",
"escape" are used only as informal descriptors, not as loaded technical terms
imported from other domains.

---

## Summary

| Surprise | Root Cause | T1-T4 Result | Novelty |
|---|---|---|---|
| A: Sec. 2.4 gap | Left/right quotient asymmetry in non-abelian `Aff(1,F)`; missing fixed-point-free involution | T1: prototype gap. T2: no clean repair. T3: flip exchanges not solves. T4: `FALSE_BEDROCK_SUSPECT` | N1 (gap identification) |
| B: `24` -> `40` -> `36` | `24` is support-level (all-ones `3x8`), not weight-level; pair-deleted `4x10` changes support prototype | T1: prototype not capacity. T2: false bedrock repaired. T3: self-dual. T4: 40 is UPPER BOUND, falsifier = non-cofactor logical min weight | N1 (ceiling 40, histogram, P=127 witness) |
