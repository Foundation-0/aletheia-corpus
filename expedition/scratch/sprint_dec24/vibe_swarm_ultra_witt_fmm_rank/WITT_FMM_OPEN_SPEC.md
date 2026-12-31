# Witt-carry and FMM lifting: exact open walls

This note separates zero-target thresholds from fixed-target matrix-multiplication lifting. The revised nine-file seal proves the computer-assisted bound `14 <= L_3* <= 32` and supersedes the earlier gluing and parity runs. An earlier all-length binary exclusion reduces the binary length-16 wall to two shapes.

The ternary length-14 wall has three shapes and four ordered rank assignments. The named rank-22 and rank-62 multiplication schemes remain undecided. The exact divergence rate of `L_p*` also remains open.

## 1. Current boundary

| Question | Sealed boundary | Remaining wall |
|---|---|---|
| Binary zero target | `16 <= L_2* <= 28`. A binary mode of dimension at most three has restricted minimum 28. Every binary `3 x 6 x k` cancellation lifts. | Exclude `(4,5,5)` with pair ranks `(11,11,11)` or `(11,11,12)`, and `(5,5,5)` with ranks `(11,11,11)`, to prove `L_2* >= 17`. One detected length-16 cancellation would prove `L_2* = 16`. |
| Ternary zero target | `14 <= L_3* <= 32`, computer-assisted by the revised seal. Every ternary `3 x 4 x k` cancellation lifts. A mode of dimension at most two cannot detect. | Exclude the four length-14 rank assignments listed below to prove `L_3* >= 15`. One detected length-14 cancellation would prove `L_3* = 14`. |
| Binary FMM, mod 4 | Every binary `<2,2,2>` decomposition lifts. Two rank-23 `<3,3,3>` components have no fixed-target failure. A new length-43 `<3,3,3>` seed is obstructed. The supplied `<4,4,4>` rank-47 seed and `<4,4,5>` rank-63 seed have the flip behavior described below. | Rank 22 for `<3,3,3>` and rank 62 for `<4,4,5>` have no certificate. High-length obstructed extensions do not decide those low-rank cases. |
| Ternary FMM, mod 9 | An explicit 32-term zero-target cancellation has nonzero first-step carry. A new fixed-target length-56 `<3,3,4>` seed is obstructed. | A length-74 fixed-target extension obstructs `<3,3,6>`, but no low-rank or otherwise specified `<3,3,6>` scheme is decided by that extension. |
| General primes | `L >= a+b+c` and `L_p*` diverges. Projective incidence gives `L_p* <= (5+o(1)) log p/log log p`, with leading constant 4 when `p = 1 mod 3`. Addition chains give `L_p* <= 15h+9`. | The exact divergence rate and a numerical cutoff are open. With a three-dimensional first mode and a detector diagonalizable in the last two modes, even over an extension field, the minima at `2,3,5,7` are `28,32,36,30`. |

The revised archive SHA-256 is `b891871e7b46af22430d26585681c5df1674ec026acb410a85f546bbc8111c4b`. Its nine files pass the archive integrity check and match the workspace copies. The report hash is `fa9ba74fca99e98c99787717e41efcd13c40d5906a4eb0599d22060b2f94dccd`, and the main verifier hash is `3435f6a2eeb786d1572afb5b39d011ad7c43850757633a0a45579101b77e76a8`.

My replay of that main verifier passed all three interpreter modes with exit 0, 0 B stderr, byte-identical stdout, and no `__pycache__`. The stdout SHA-256 is `cff043d5a7d61bcdab8715eac4c751d30f25bae1de64e57b5d6a6bebadd66bfe`, matching the revised receipt. The changed `grow` stream also passed all three modes with 1,132 entries and 50,679 systems.

The four-row binary table in the older local sieve is preliminary. It does not apply the earlier all-length lift row for pair dimensions `(4,5)` and rank 10. The sealed threshold bundle and the later 15 to 28 attack report both contain that row. Their manifests and source hashes match, and a static audit verifies the all-length rank-11 floors for `(4,5)` and `(5,5)`.

A clean targeted replay of the load-bearing `(4,5;10)` row passed with 251 left lists, 583,615,980 list pairs, zero removals, 79,400 fixed lifts, and 19,215 adjusted lifts. The verifier SHA-256 is `f1de4a729f00f0c20080b7e31adbaf24c5f00854ef0cf867dfaf670c1ed3a7cd`.

Thus the claim that no sealed provenance exists for this exclusion is incorrect. The verifier has since retracted its earlier contrary statement. A fully self-contained publication should still replay the complete bundle.

## 2. The exact first-step test

Let `S = (u_i,v_i,w_i)` be a decomposition over `F_p`, and let `F(S)` be its tensor sum. For a fixed target `M` and arbitrary integer factor lifts, define

```text
K_M(S) = (F(S_hat) - M) / p  mod p
J_S    = sum_i (A v_i w_i + u_i B w_i + u_i v_i C).
```

The first lifting step exists with the prescribed reductions iff `K_M(S)` belongs to `J_S`. A dual detector is a trilinear form `Phi` such that

```text
Phi(-,v_i,w_i) = Phi(u_i,-,w_i) = Phi(u_i,v_i,-) = 0  for every i
Phi(K_M(S)) != 0.
```

This is the Witt-carry obstruction at the first step. A nonzero class rules out higher and integral lifts with the same ordered reductions. A mod-`p^2` lift does not by itself prove an integral lift.

For zero target, `L_p*` is the shortest length of a cancellation with nonzero class in `V/J_S`. Fixed-target failure and zero-target failure are different claims. Concatenating a scheme with a target decomposition frees corrections on both sides and can kill the relative obstruction.

## 3. Wall A: ternary length 14 after the revised rank-9 seal

For a shortest zero-target obstruction, minimization removes zero terms, splits proper zero subsums, merges proportional pairs, and quotients detector radicals. Write `a <= b <= c` for the actual factor-span dimensions, `W` for a connected pair span, and `r = dim W`. The sealed arguments give

```text
L >= a + b + c
r >= a + b
r + c <= L
c <= ab - r.
```

### The revised length-13 exclusion

The corrected seal proves that every connected ternary `4 x 4` pair span of rank 9 with at least 13 projective pure points lifts coherently. The unit-minor argument then lifts every third-mode relation choice. At length 13, the rank-8 cases are excluded by the smaller boxes, and the only remaining rank-9 case has actual dimensions `(4,4,4)` with all pair ranks 9. This proves the computer-assisted bound `L_3* >= 14`.

The final streams have the following revised counts. Stream totals include overlap and are not counts of inequivalent mathematical objects.

| Stream | Rank-8 entries | Final systems |
|---|---:|---:|
| `hyper` | 2,791 | 392,602 |
| `three` | 339 | 46,091 |
| `span` | 1,347 | 163,938 |
| `grow` | 1,132 | 50,679 |
| Total | 5,609 | 653,310 |

The revised receipt reports every required system consistent. It also records 134 basis intersections for the exceptional `k = 4` exclusion and 27,908 simultaneous rank-three tests in the separate attachment module.

My independent replay covered the main verifier and the changed `grow` stream in all three modes. The other streams and the default attachment run are covered by the sealed seven-command receipt unless separately noted in the replay receipt.

The corrected lower E2 catalogs have 28 and 182 entries, with 307 and 10,442 hyperplane tests. These replace the old 29 and 188 catalogs and 311 and 10,563 tests. The revised source hash is `eddde5b3c39e3a63a5ff59ea3e1f929f23464f6f7ad1e934fa1789f75111682e`.

One prose erratum remains in the revised report. Its length-13 summary omits `(4,4,5)` from the listed shapes. That shape is excluded at rank 8 by excess one, so the omission does not affect `L_3* >= 14`.

### The exact length-14 wall

The report lists three first-pair possibilities. Applying the same constraints cyclically to all three pairs gives the complete shortest-minimal assignment list:

| Actual dimensions `(a,b,c)` | Possible ordered pair ranks `(r_ab,r_ac,r_bc)` |
|---|---|
| `(3,5,5)` | `(9,9,10)`, `(9,9,11)` |
| `(4,4,4)` | `(10,10,10)` |
| `(4,5,5)` | `(9,9,10)` |

The ternary excess-one boxes are only `(3,5)` and `(4,4)`. They do not cover `(4,5)` or `(5,5)`. Excess two stops at `(3,4)`. The rank-9 `(4,4)` lemma applies at length 14 because a shortest tuple has at least 14 distinct pair points, exceeding its 13-point hypothesis.

A proof of `L_3* >= 15` must exclude all four assignments by exact mod-9 lifting or structural detector exclusion. One explicit detected length-14 cancellation in any listed case would prove `L_3* = 14`.

At `(4,4,4)` with ranks `(10,10,10)`, every pair satisfies `r+c = 14`. Its four third-mode rows therefore basis the four-dimensional relation space of the opposite pair points. The other cases have analogous relation-space restrictions, with one dimension of slack only for the `(5,5)` pair of `(3,5,5)` when its rank is 10.

Improving the upper bound below 32 is a different task. The restricted minimum is 32 even when the first mode has dimension three and the detector becomes diagonal in the last two modes after field extension. A shorter witness must leave that class or use a different detector structure.

## 4. Wall B: binary length 16 after the provenance correction

Combine the newer `L >= a+b+c` and `r >= a+b` bounds with the earlier all-length rank floors. For a shortest, then dimension-sum-minimal, obstruction, the only remaining length-16 cases are:

| Actual dimensions `(a,b,c)` | Possible ordered pair ranks `(r_ab,r_ac,r_bc)` |
|---|---|
| `(4,5,5)` | `(11,11,11)`, `(11,11,12)` |
| `(5,5,5)` | `(11,11,11)` |

The all-length `(4,5)` rank-10 exclusion kills both preliminary `(4,5;10)` rows. The entire `(4,5,6)` shape then disappears because its mixed pair rank is at least 11 while `r <= 16-6 = 10`. The `(4,6)` and `(5,5)` rank-10 cases are already covered by the newer coherent-lift boxes.

These are necessary conditions for a shortest obstruction, not existence claims and not restrictions on an arbitrary tuple. A proof of `L_2* >= 17` must exclude both shapes and every listed rank assignment by exact mod-4 lifting or structural detector exclusion. One explicit detected cancellation in any listed case would prove `L_2* = 16`.

Improving the upper bound below 28 also has a sharp restriction. If any binary mode has dimension at most three, the sealed restricted minimum is 28. In the dimension-three case, the other two spans must both have dimension at least seven.

A witness of length 17 through 27 must therefore have all modes of dimension at least four. The sealed 28-term upper witness has a three-dimensional mode, so it cannot be shortened within that same thin-mode regime.

## 5. Wall C: fixed-target FMM obstructions mod 4

| Scheme | What is sealed | What remains open |
|---|---|---|
| `<2,2,2>` | Every binary decomposition lifts mod 4, at every length. The rank-7 enumeration gives 36 schemes in one basis-change orbit. | No first-step fixed-target wall remains for the standard target. |
| `<3,3,3>` | The rank-23 Laderman component and the 384-vertex AlphaTensor component have zero fixed failures. A new irredundant length-43 seed is obstructed, with tangent rank 640, carry rank 641, detector support 12, and term-column rank 43. All 200 two-term replacements are classified: 81 obstructed and 119 first lifts. | A rank-22 scheme is not covered. Neither rank-23 success nor the length-43 obstruction transfers to it. |
| `<4,4,4>` | The supplied rank-47 seed fails for the fixed target and for arbitrary independent signs on standard coefficients. Arbitrary standard terms lift. Every vertex reachable with at most 48 terms under the stated flip, split, plus, and merge rules is obstructed: one length-47 vertex and 4,632,876 length-48 vertices. | Excursions through length 49 or higher, other graph components, unrestricted schemes, and minimum detector weight are open. |
| `<4,4,5>` | The supplied rank-63 seed has a unique success inside the ordinary-flip ball of radius four. That success has an explicit 63-product integer lift with coefficients in `{0,+/-1,+/-2}`. In the specified orbit product, 127 of 553,190,400 vertices lift mod 4, and each has an integer lift. A new fixed-target binary extension at length 96 is obstructed. | A rank-62 scheme is not covered. Unrestricted components, minimum multiplication rank, and minimum dual weight remain open. |
| `<3,3,6>` | A new fixed-target binary extension at length 70 is obstructed. | The residue field, rank, and actual factor tables must be fixed before any low-rank claim. |

Across the new binary length-43 and ternary length-56 seeds, all 970 two-term replacements are classified, with 524 obstructed neighbors and 446 first lifts. Losing the displayed detector does not imply lifting, and a two-term change can remove the first obstruction.

For rank 22 or rank 62, the minimum certificate is the actual factor triples, the target convention, the exact carry `K`, the tangent rank and membership result for `J`, and the target allowance. A failure needs an explicit detector and its nonzero pairing. A success needs explicit lifted factors. Flip-orbit claims also need a completeness argument for the traversed component.

Tangent rank need not increase along a successful flip path. Loss of a common detector also does not imply liftability; every inconclusive endpoint needs its own exact membership test.

## 6. Wall D: mod 9 and the fixed/zero-target gap

The explicit 32-term ternary zero-target endpoint has nonzero divided pairing mod 3. Its direct tangent ranks are 191 and 192 before and after appending the carry. This certifies failure mod 9 for that cancellation. It does not certify failure for a fixed matrix-multiplication target.

A new fixed-target ternary `<3,3,4>` seed at length 56 is obstructed, with tangent rank 1057, carry rank 1058, detector support 15, and term-column rank 56. All 770 two-term replacements are classified: 443 obstructed and 327 first lifts. Extension gives fixed-target obstructions at length 74 for `<3,3,6>` and length 100 for `<4,4,5>`. These high-length certificates leave the named low-rank questions open.

For a `<3,3,6>` scheme over `F_3`, the three leg dimensions are `9,18,18`, and the standard target has 54 pure terms. The required test uses exact integer division by 3 and linear algebra over `F_3`. Binary XOR bit planes do not implement ternary addition.

The certificate must state whether the target is fixed, may change by stabilizer offsets, may change independent standard-coefficient signs, or may use arbitrary standard terms.

For a general fixed target with an `s`-term decomposition `P`, concatenation gives a zero-target cancellation of length `r+s`. Its class lives in

```text
V / (J_S + J_P).
```

Only a nonzero class there implies `r+s >= L_p*`. Fixed failure yields that length inequality when `J_P` is contained in `J_S` or when the detecting form also kills `J_P`. Without one of those conditions, the relative class can disappear after concatenation.

For the named multiplication formats, this concatenation route cannot improve the current zero-target upper bounds. The standard target alone has `mnp` terms: 27 for `<3,3,3>`, 54 for `<3,3,6>`, 64 for `<4,4,4>`, and 80 for `<4,4,5>`. Adding the scheme length puts the cancellation far above 28 or 32. A different target decomposition and a detector killing its tangent would be needed.

## 7. Rank-8 enumerator choice and structural constraints

The best prior base for the rank-9 extension was the flat-based coherent-lift enumerator, not the separate pure-basis census. The revised code reuses its catalogs, residue grouping, trimming, and exact lift solver. It is also the natural base for the length-14 rank-10 attack.

Isolated standard-mode timings in this review were:

| Prior computation | Time | Coverage |
|---|---:|---|
| Flat E1 through `(3,5)` | 18.732 s | Zero-excess and excess-one catalogs and lift tests |
| Flat E1 at `(4,4)` | 4.069 s | 137 templates and 8,575 hyperplane tests |
| Flat E2 through `(3,4)` | 10.975 s | Rank-7 and rank-8 excess-two checks |
| Pure-basis rank-8 rows `(3,4)` and `(4,4)` | 88.523 s | 27,179 and 27,871 simultaneous systems |

These timings cover different objects, so they are not a like-for-like algorithm race. The earlier sealed five-worker flat run took 23.548 s for its full binary and ternary workload. For rank 9 and the next rank-10 attack, catalog compatibility matters more than the raw timing difference.

The useful structural constraints are:

* The dimension bound `L >= a+b+c` holds over every prime field, and `L_p*` diverges. The divergence proof gives no numerical cutoff.

* At ternary length 14, the complete wall is four ordered rank assignments in three shapes. The `(4,4,4)` case saturates every pair relation bound at rank 10.

* The exceptional four-point attachment was excluded by basis-support intersections on 11 zero-excess `(3,3)` templates, without choosing exterior coordinates.

* Rank-three attachment tests were needed only on the old `(4,4)` templates. The test is automatic when one old dimension is three.

* A coherent pair lift handles all third-mode relations by a unit minor. No separate third-factor census is needed after coherence.

* Projective incidence gives `L_p* <= (5+o(1)) log p/log log p`, with leading constant 4 when `p = 1 mod 3`. Addition chains also give `L_p* <= 15h+9`.

* With a three-dimensional first mode and a detector diagonalizable in the last two modes, even over an extension field, the minima at `2,3,5,7` are `28,32,36,30`. Restricted minima can decrease as the prime grows.

## 8. Certificate order for the next attack

| Priority | Certificate | Decider |
|---:|---|---|
| 1 | Test `(3,5,5)` with ranks `(9,9,10)` and `(9,9,11)`, `(4,4,4)` with `(10,10,10)`, and `(4,5,5)` with `(9,9,10)`. | Proves `L_3* >= 15` or `L_3* = 14`. |
| 2 | Review the revised catalog completeness and pair-to-three-mode step, correct the length-13 prose omission, and replay any stream not covered by the sealed receipt. | Separates mathematical coverage from interpreter parity. |
| 3 | Test `(4,5,5)` with ranks `(11,11,11)` and `(11,11,12)`, and `(5,5,5)` with ranks `(11,11,11)`. | Proves `L_2* >= 17` or `L_2* = 16`. |
| 4 | Supply and test the actual rank-22 `<3,3,3>` and rank-62 `<4,4,5>` factor tables. | Decides the named fixed-target mod-4 cases. |
| 5 | Supply a residue-field-specific low-rank `<3,3,6>` scheme and test it mod 4 or mod 9 as appropriate. | Decides a named rectangular case without transferring high-length extension evidence. |
| 6 | Extend the `<4,4,4>` closure beyond length 48 or certify a length-49 exit. | Opens or closes the first uncertified excursion layer. |
| 7 | Sharpen the divergence rate, leading constants, and numerical cutoffs for `L_p*`. | Turns the asymptotic upper bound into an exact scaling law. |

Every finite claim needs exact check counts, a completeness argument, current source hashes, and an independent replay. Every explicit lift needs an integer identity if the claim is over `Z`, not only a solution mod `p^2`. Every obstruction needs the detector support, all partial checks, and the nonzero carry pairing. Unverified binary draft proofs are excluded from every bound in this note.
