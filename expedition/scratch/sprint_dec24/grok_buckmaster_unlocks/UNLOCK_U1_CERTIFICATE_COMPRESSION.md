# U-1 Certificate Compression — proved bounds

Audit of the port-matrix / scratch-collapse claim against `repos/navier-stokes/` (certificate program, Lean `SignedTree`, paper Proposition B.1) and the published run numbers. Exact checks live in `verify_port_compression_u1.py` (`python3 -I -B`, `int` / `Fraction` only, `ALL_PORT_COMPRESSION_U1_CHECKS_PASS`).

## Verdict

The existing certificate does not compress to `<30 GB` of archive or to a proved `287.2 GB` scratch peak by unlocking a flag.

Three statements are proved, and they have different scopes.

1. **Streaming identity.** Post-order accumulation of leaf forms equals the batched sum. `SignedTree.nodeInput` is that sum. A schedule that absorbs each child and frees it computes the same quadratic form as the schedule that writes every leaf to disk. The coercive margin of a fixed set of matrices is unchanged.
2. **Memory theorem.** Under the parent-resident schedule, peak bytes equal the maximum, over nodes, of that node's front plus the fronts of its ancestors. On a path of three positive fronts this peak is the sum of all three. The sum of the two heaviest fronts is a different integer.
3. **Port defect.** A symmetric port error `E` with `|x^T E x| ≤ ε ||x||^2` and `ε < α` preserves a positive multiple of the gap. The cross pairing `b^T K v` of a skew block is a separate rank-one Young payment. The same-field pairing `x^T K x` is identically zero.

The archive ratio `1.363 TB → 10–30 GB` and the scratch ratio `80 TB → 287.2 GB (278.5×)` are outside what these three statements give.

A fourth statement is an integral identity, not a compression ratio. If a piece weight vanishes on the support of every forcing field, the skew integrand of (B.14) against that field is the zero function. The identity does not change a front order, does not pass the three Python gates, and does not assign a byte length to the port files.

## What the sources actually lock

`weights/functions.py:72-73` sets `J = len(levels)` and then `require(J == 1)`. The loops underneath are written for several pieces. The lock is this one predicate.

`weights/tail.py:109-110` requires, for every forcing mode `(n, l)`,

```text
abs(l) <= levels[0] and abs(l - n) <= levels[0]
```

so every forcing mode lies in the beat diamond of the **first** level. With `levels = (8, 20, 40, 78)` the gate is `D_8`. A mode such as `(0, 78)` lies in `D_78` and fails the gate. The verifier records that rejection.

`weights/tail.py:283-285` checks `top_block = levels[zone - 1]`. That line is real deactivation bookkeeping. It is idle on this certificate: `plane/admissible_charge.py:55-57` requires `len(levels) == 1`, every `zone == 1`, and every `top_block == levels[0]`. Every cell resolves blocks `|l| <= l_*`. `LIMITS.md` row 45 reads `l_* = 78` from `count/weight_functions.json`.

Lean does not contain the `J == 1` predicate. `PieceWeights` is quantified over arbitrary `nE` and `nM`. `multiplierGap` (`CoerciveChallenge.lean` around the definition used by Proposition B.1) is

```text
periodPairing F M - c * weightedEnergy - cμ * seminormSq - Σ κ_i * periodPairing (act i) M
```

The actuator pairing is the full pairing with `M`. `Solution.lean` discharges `PieceMultiplierDensityWeakHolds` by `pieceMultiplierDensityWeakHolds_proof`. A larger piece count is inside the statement that proof addresses. Re-establishing `IsAdmissibleWeak` for a new weight, including `mu_oneSided`, is a new numerical hypothesis. This pass did not recompile Lean.

Paper Proposition B.1, equation (B.20), as extracted from `paper/finite-time-blow-up-navier-stokes.pdf` (the page carrying (B.20)), keeps `⟨F, Mv⟩_H` and `Σ β_i ⟨b_i, Mv⟩_H`. The following sentence of that proof sketch uses the condition on `j*`: modes of `b_i` vanish wherever `sgn_p(ι) ≠ 0`, and the forcing is then paired with the multiplier only through `−Δv`. That sentence is the bridge from (B.20) to the Laplacian-only form used downstream. Deleting `tail.py:110` without computing `⟨b_i, M_skew v⟩` removes the hypothesis the bridge cites.

## Obstructions checked

**Same-field skew versus cross pairing.** On the 3-mode block

```text
K = [[0, 1, 0], [-1, 0, 0], [0, 0, 0]]
```

`K + K^T = 0`, so `x^T K x = 0` for every `x`. With `b = (1, 0, 0)` and `v = (0, 1, 0)`, `b^T K v = 1`. Skew-adjointness cancels the diagonal energy of one field. It leaves the rectangular pairing of a forcing field against a different field.

**Commutator / cross-block port.** The toy assembly of two cells through one port column is

```text
A0 = [[2, 0, 1], [0, 2, 1], [1, 1, 2]]
```

`A0 - (1/2) I` has positive leading minors, so `x^T A0 x ≥ (1/2) ||x||^2`. An added off-diagonal defect of size `1` (the port entry moved by an O(1) replacement) gives `x^T (A0+E) x = -2` on `x = (2, 1, -2)`. Cross-block entries carry energy. Zeroing them, or replacing them by a rounded product, is a change of the quadratic form.

**Equatorial one-sidedness.** A tail piece contributes the weight `|Ω|` only on modes inside that piece, and admissibility asks each such piece to be one-sided in its frame. Both frames are live on the equatorial collar (the `R_*` mirror of Appendix C). A cell there cannot take a low `top_block` while those modes are declared to be a one-sided piece. Off-collar cells are a different weight design.

**`equality_key`.** `cells/band_closing.py:14-16` stores `sha256(matrix_bytes).hexdigest()[:16]`, a 64-bit tag. Coupled leaves are checked by that tag. An on-the-fly generator is faithful when both sides rebuild the same bytes. The tag is a hash comparison of those bytes.

**`SignedTree` storage.** `nodeInput(ν)` is the sum of `leafForm` over leaves at `ν` plus `front` over children (`CellLayerChallenge.lean`, `SignedTree.nodeInput`). The sum is associative and commutative over `ℚ`. The 3-leaf rational check accumulates in post-order and in a second order and gets the same matrix. No pivot inequality in `IsSignedTree` mentions disk order.

## Post-Order Streaming Tree Memory Theorem

Let `T` be a rooted elimination tree. Let `W(v)` be the byte size of the frontal matrix of node `v` in the working format. Schedule S1 allocates the front of `v`, then for each child in order recurses, adds that child's contribution into the parent, and frees the child, then factors `v`.

While the recursion is inside a descendant of `v`, the front of `v` is live. By induction along the unique path to the root,

```text
P(T) = max_v ( W(v) + Σ_{a ancestor of v} W(a) ).
```

Consequences proved on two 3-node trees in the verifier:

| tree | weights | `P(T)` | sum of the two heaviest |
|---|---|---:|---:|
| fork (two leaves under the root) | 10, 7, 6 | 17 | 17 |
| path of length 3 | 5, 4, 3 | 12 | 9 |

Holding every fork front at once costs `23`, which is the shape of the materialized leaf store. The README of `certificate/` estimates that store at about `65 TB` of leaves and about `10 TB` of tree parts, about `80 TB` for `WORK` with arrays kept, and about `0.2 TB` for a finished `WORK` whose arrays have been released. Those four quantities are the document's estimates. Schedule S1 is the identity above; it removes the reason to persist every leaf. It does not set `P(T)` equal to one front.

The same README records that, on the data this package is built for, no front owned by a top has a leaf among its children. Tops can be built from tree parts. That sentence is about which files a top opens. It is compatible with S1 and it does not evaluate the path sum.

### Published front bytes

`LIMITS.md` §0: real front order `n = 152642` (`k = 28307`); another real front `n = 76080` (`k = 46335`); complex front `n = 79386` (`k = 13346`). Lower-triangle double-double, 16 bytes per real entry and 32 bytes per complex entry:

```text
B(152642) = 152642 * 152643 / 2 * 16 = 186397862448
B(79386)  = 79386 * 79387 / 2 * 32 = 100835462112
B_sum     = 287233324560
B(76080)  = 76080 * 76081 / 2 * 16 = 46257173280
```

`186397862448` bytes is `186.397862448 × 10^9`. `B_sum` is `287.233324560 × 10^9`. Reading the README estimate `80 TB` as `80 × 10^12` bytes,

```text
(80 × 10^12) / B_sum = 1000000000000 / 3590416557
(80 × 10^12) / B(152642) = 5000000000000 / 11649866403
```

`557/2 = 278.5` is a different rational: the verifier checks the inequality. `278.5×` is a one-decimal label of the first quotient. The quotient divides an estimate by an exact sum of two lower bounds.

`B(152642)` is a lower bound on the bytes of that one front. `B_sum` is a lower bound on the bytes of those two fronts if a schedule holds both. They sit in the real tree and the complex tree. A sequential run has simultaneous lower bound `B(152642)`. A path inside the real tree has lower bound `B(152642) + B(76080) = 232655035728` only on the hypothesis that those two fronts are ancestor and descendant. The file listing does not give the parent map, so that hypothesis stays open, and so does any claim that `P(T) ≤ B_sum`.

`B(152642) + B(76080) < B_sum`. The two published real orders do not, by themselves, exhibit a path heavier than the real-plus-complex sum.

## On-the-Fly Port Generator / Low-Rank Defect Bound

Let `A0` be symmetric with `x^T A0 x ≥ α ||x||^2`, proved by positive leading minors of `A0 - α I`. Let `E` be symmetric and suppose `ε I ± E` are sums of squares (the verifier builds those Grams explicitly). Then `|x^T E x| ≤ ε ||x||^2`. Whenever `ε < α`,

```text
x^T (A0 + E) x ≥ (α - ε) ||x||^2.
```

On the toy port, `α = 1/2`, `ε = 1/5`, `α - ε = 3/10`, and `A0 + E - (3/10) I` has positive leading minors. The generator that stores the single coupling `1 + 1/5` rebuilds that matrix entrywise. The defect `ε = 1` produces the negative value `-2` on `(2, 1, -2)`.

**Forcing payment.** Let `L(x) = x_1` be the cross pairing, so `|L(x)| ≤ ||x||` fails to be the right shape and the sharp form is the linear term itself. For `a = α - ε > 0` the identity

```text
a ||x||^2 - x_1 = (a/2) ||x||^2 - 1/(2a) + (a/2)(x_0^2 + x_2^2) + (a x_1 - 1)^2 / (2a)
```

holds on the whole 3-cube `{0,1,2}^3` by direct expansion, and the last two terms are sums of squares. The constant payment is `1/(2a)`. With `a = 3/10` that payment is `5/3`, and the quadratic coefficient that remains is `a/2 = 3/20 > 0`. One forcing direction spends a rank-one update. `RESULTS.md` records `k = 48` real parameters, with one force family beside the tangents. Carrying all 48 pairings spends rank at most 48. `SignedTree.PassesPivotCount` already bounds the column set by `card B`. The shape of the theorem can hold the payment. The numerical value of the published margin on the orthogonal of those columns is a fresh estimate; this audit does not recompute `⟨b_i, Mv⟩` on the certificate data.

### What that says about `75,799` port files

`checks/records/run_numbers_20261231.txt`: `2548` cell models, `1334` hold files, `75799` port files, `l_star = 78`, largest `J = 31`, and `23,727,300` product rows at cell `15_36_5`. `papers/hf_README.md`: the tar is `1,362,896,250,880` bytes and holds `80,670` data files.

```text
80670 - (75799 + 2548 + 1334) = 989
75799 / 80670 = 75799/80670
```

The `989` remainder counts files once those three published families are removed from the archive file count. Byte lengths of the port family are not in the local tree (`hf_tree.json` lists the outer parts only). A ratio `1.363 TB → 10–30 GB` needs those lengths, or a generator whose rank is proved and whose defect sits under the real gap `α`. Neither number is in the sources read here.

Holds are recomputed from `hold_splines.npz` and compared to the stored columns (`certificate/README.md` on the stage `holds`). Port matrices are inputs of the cell form. Recomputing them from a generator is sound when the rebuilt matrix equals the matrix the two sides hash, or when the certificate is re-run and the defect bound above is discharged against the real `α`. The second route is a new certificate.

Per-cell block-pair count, if a cell stopped at block `12` while another cell kept block `78`: `(79/13)^2 = 6241/169`. That ratio is the square of the block extents. `admissible_charge.py` currently forbids the premise. The mode-count ratio `(2*78+1)/(2*12+1) = 157/25` is the same arithmetic along one Fourier index (`24649/3925` on the full diamond, and again after cutting `|n| ≤ 31`). It counts modes. Port files are indexed by cell and block, and `free_count.py` still requires a port of a resolved mode to be present.

## Bounds that are safe to quote

| quantity | status | value |
|---|---|---|
| Real front, lower triangle, 16 B/entry | proved from `n = 152642` | `186397862448` bytes |
| Complex front, lower triangle, 32 B/entry | proved from `n = 79386` | `100835462112` bytes |
| Sum of those two fronts | arithmetic | `287233324560` bytes |
| `(80 × 10^12) /` that sum | exact reading of the README estimate | `1000000000000/3590416557` |
| `(80 × 10^12) /` the real front | same reading, sequential lower bound | `5000000000000/11649866403` |
| Path peak `P(T)` | proved formula, tree not in the repo | `max_v (W(v) + Σ ancestors)` |
| Archive | `hf_README.md` | `1362896250880` bytes, `80670` files |
| Port file fraction | run record inside that file count | `75799/80670` |
| Safe toy gap after a `1/5` port defect | proved | `3/10` |
| Young payment of one cross pairing at that gap | proved | `5/3`, half-gap `3/20` |
| `1.363 TB → 10–30 GB` | open | needs port byte lengths or a discharged rank |
| Multi-zone on this data | blocked by the three Python gates | new weight, new admissibility, explicit `⟨b_i, Mv⟩` |
| Full factor-of-two bands from 165 to 40960 | proved | `7`, outer ratio `64/33` |
| Routh enclosure width | proved arithmetic of the published ends | `9/200`, no form gap selected inside |
| Largest front order after streaming | unchanged | `152642`; gram cap `432000` |

## Support disjointness (Mechanism A)

Equation (B.14), as read from the paper extract on pp. 55–56, writes `⟨Mv, v'⟩_H` as the Laplacian pairing plus an integral whose skew summands contain `λ_p(y)` and `μ_p(y)` at the same point `y` as the curls and the velocities. `IsMultiplierField` in `CoerciveChallenge.lean:483-485` is the same shape: `m.epsW (m.classOf ι) y` and `m.muW (m.classOf ι) y` sit inside the `y` integral. The commutator rewrite `⟨b_i, χ M_skew v⟩ = ⟨b_i, [χ, M_skew] v⟩` assumes the second summand vanishes for every `v`, which is the global diamond exclusion. That rewrite is not the identity used here.

The identity that does follow is pointwise. Take the held radius `R = 165` from `LIMITS.md` §0 (all 6 parts; nearest of the 2,548 cell corners is 0.0758 away). Row 3 of that file is the trap a rounded radius can drop a cell whose corner sits on the rounding. The 0.0758 gap is the comparison that file records for this run. The numeral 165 is not a printed constant of the PDF; the paper’s `r_*` is the radius past which every forcing field of the form (B.6) vanishes. The square side `H0 = 40960` is the side condition `cellsH0_eq` in `checks/side_conditions.py:673-674`.

On the indicators `b = 1` for radius `< 165` and `b = 0` for radius `≥ 165`, and an exterior weight that is `0` for radius `≤ 165`, the product is `0` at the sample radii `0, 164, 165, 166, 21120, 40960`. The sphere itself has the weight and the force both zero under those two closed conventions. Whenever the weight vanishes on `supp b_i`, the skew integrand against `b_i` is identically zero, the Young payment of that pairing is `0`, and the form gap of the remaining terms is untouched by this pairing. Transport terms among the harmonics of `v`, and `mu_oneSided`, are separate. They are not discharged by this product.

Dyadic count from the same two integers:

```text
40960 / 165 = 8192 / 33
165 * 2^7 = 21120 <= 40960
165 * 2^8 = 42240 > 40960
40960 / 21120 = 64 / 33 < 2
```

Seven factor-of-two bands end at `21120`. The shell from `21120` to `40960` is one further band of ratio `64/33`. Eight marked radii `165 · 2^k` for `k = 0..7` lie in the square. The last of those radii is not the start of another full octave inside the square.

`tail.py:110` does not read that product. With `levels = (8, 78)` the mode `(0, 78)` lies in `D_78` and fails `D_8`. `functions.py:73` still requires `J == 1`. `admissible_charge.py:55-57` still requires one level, `zone == 1`, and `top_block == 78` on every cell. No table in the local tree counts how many of the 2,548 cells meet `|y| > 165`, so this identity has no tar factor. The size of `weights.npz` was not remeasured here.

## Payment guard, and the orders the Ozaki schedule still sees

The rank-one payment `1/(2a)` is formed only when a rational form gap `a > 0` is already known. At `a = 3/10` the reciprocal is `5/3`. At `a = 0` the reciprocal is not formed. A cross coefficient that is identically zero pays `0` and leaves the full gap.

The modified-SQG threshold enclosure is recomputed from the same ends the monodromy verifier uses. Fourth powers give `(19/8)^4 < 2^5 < (12/5)^4`, and `t ↦ t^4` is strictly increasing on the positive rationals, so `19/8 < 2^{5/4} < 12/5`. With layer rate `9/5`,

```text
beat interval = (127/40, 16/5)
threshold interval = (1143/200, 144/25)
width = 9/200
```

A sample strictly inside that open interval returns no gap. The width `9/200` is the length of the enclosure. It is not the toy defect `1/5` and it is not the toy margin `3/10`. The two closed sides have known positive separations: `6 - 144/25 = 6/25` and `1143/200 - 5 = 143/200`. Those separations are separations of a scalar threshold. They become an input `a` of the port lemma only after a quadratic-form gap of that size has been proved. This note does not make that substitution.

The Galerkin modes `(1, 0)`, `(1, 1)`, `(2, 1)` lie in `D_1` and in `D_78`, so `tail.py:110` accepts them for `levels[0] = 1` and for `levels[0] = 78`. The mode `(0, 79)` misses `D_78`.

Post-order streaming changes which fronts are live. It does not change the order of a front. The maxima that a 17-bit Ozaki slice and a 4-block schedule read from these sources stay

```text
n = 152642     (real front, LIMITS.md section 0)
n = 79386      (complex front)
n = 76080      (second real front, strictly smaller)
gram cap = 432000
```

`432000` is `gramCounts_le` in `checks/side_conditions.py:645` (`n_1 ≤ 432000`), a Gram-length ceiling, distinct from an elimination-front order. `bytes` of the real front, `186397862448`, is not equal to the order `152642`.

## What an exact integer buys at `equality_key`

`cells/cell_form.py:83-86` requires every hashed `K_0` matrix and every hashed closing matrix to be `complex128`, then replaces the tensor by `equality_key`. That function (`cells/band_closing.py:14-16`) is `sha256(M.cpu().numpy().tobytes()).hexdigest()[:16]`, sixteen hex characters, a 64-bit tag of one buffer. The integer `1` stored in 8 little-endian bytes and the same integer stored in 16 little-endian bytes produce two different tags. Agreement of a mathematical integer is the value of the product. The tag matches when both sides hash the same `complex128` buffer.

A split-modulus product of one common-scale integer, with every shifted-out bit equal to 0 and with a modulus large enough to recover that integer, is that integer on both sides. Writing it into the same `complex128` layout, the same contiguity, and the same endianness makes the tag agree. A positive tail is a ball around that integer. The ball is not yet a buffer.

On the even constant term the distance to zero is sharp. At `a = 9/5`, `b = 16/5`, and `σ^2 = 6`,

```text
ab - σ^2 = 144/25 - 6 = -6/25
```

A tail of radius `6/25` reaches 0. A tail of radius `6/25 - 1/25 = 1/5` leaves `-1/25`. A tail of radius `6/25 + 1/25 = 7/25` leaves `+1/25`. At the other end of the beat enclosure, `b = 127/40`, the constant is `1143/200 - 6 = -57/200`, and `-57/200 - (-6/25) = 9/200`, the width of the enclosure. The degree-4 constant `(144/25)^2 - 6^2 = -1764/625`. Adding `6/25` to `ab` sends that constant to 0 as well.

For the quadratic-form bound the thresholds are one step coarser. If `x^T A x ≥ α ||x||^2` and `|x^T E x| ≤ ε ||x||^2`, the proved lower bound is `(α - ε) ||x||^2`. At `ε = α` that bound is 0. At `ε = 1/5` and `α = 1/2` it is `3/10`. At `ε = 1 > 1/2` the toy witness `(2, 1, -2)` gives the value `-2`. A ball whose radius is strictly less than a known gap stays coercive under this inequality. A ball whose radius equals the gap leaves only the weak bound `≥ 0`. A ball whose radius is larger can change the sign.

None of these identities assigns byte lengths to the 75,799 port files, a parent map to the elimination tree, or an exterior-cell count. `1.363 TB → 10–30 GB` and `P(T) ≤ 287233324560` stay open. The three Python gates stay in force.

## Files

- `verify_port_compression_u1.py` — the checks above.
- Primary lines: `certificate/nsorbit/weights/functions.py:72-73`, `weights/tail.py:109-110`, `:151-157`, and `:283-285`, `plane/admissible_charge.py:55-57`, `checks/side_conditions.py:645` and `:673-674`, `cells/band_closing.py:14-16`, `elimination/symbolic.py` `_postorder`, `lean/CellLayerChallenge.lean` `SignedTree.nodeInput`, `lean/CoerciveChallenge.lean:483-485` `IsMultiplierField` and `multiplierGap`, `paper/finite-time-blow-up-navier-stokes.pdf` (B.14) and (B.20), `certificate/README.md` disk paragraph, `LIMITS.md` §0 and rows 3, 44–45, `checks/records/run_numbers_20261231.txt`, `papers/hf_README.md`.
