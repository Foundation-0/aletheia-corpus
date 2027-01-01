# LPI-485 · Phase 1 · Why-Peel · Foundation-0/math0#625

**HOLD_NO_PR.** Quadratic Theorem Q inside `n₁ ≤ m` is **ESCALATE_TO_PROVER**. Degree 3 is **RE_ENTER_PORTAL_CUBIC**. Stress rank `= m` is **RE_ENTER_PORTAL_STRESS**. AlphaTensor `null = 139` is an integer identity here, not a transported kernel.

Every integer is from one executed run of `oracle_math0_625_grok.py` (`rc=0`, `ELAPSED_S 13.758`, log `grok_math0_625_oracle_out.txt`, 105 lines). Field `P = 1000003`. Second prime `P2 = 1000033` only on the two Ahrazzle graphs. No second run. Peer file `MATH0_625_ASTRA_AUDIT_MAP.md` is used only for U-1, U-2, U-3.

Oracle labels, not renamed: `T(x) = x(x+1)/2` (`x>0`, else 0); `T3(x) = C(x+2,3)`; `μ = Σ C(nᵢ,2) − T(m)`; `σ` the best centre `−n_c + Σ_{j≠c} max(0, T(n_c+n_j−m)−n_j)`; `θ` the best triple `T(z_ab)+T(z_ac)+T(z_bc)−T(t_abc)−n_a−n_b−n_c`; `δ = max(0,μ,σ,θ)`. `w_formula` is that ceiling with `T` or `T3`, centre = largest part, triangle = top three. Gale `dep` is the kernel of within-part products in `Sym²(F_p^m)`, `m = N−d−1`. In scope means `n₁ ≤ m`; outside, `match` is `None` and the claim under test is `spanSym2` (stress 0, rank `= |E|`). `rankS` is the matrix rank of one random kernel vector. `drop` deletes within-part products (a brace), not a cross edge.

## T1–T2 · Why `S²` stops at three parts

Stage B: a part is vectors in `F^m`, a missing edge is `x⊙y ∈ Sym²`, and dependence of those products is the only invariant. Maxwell is `Σ T(nᵢ)−T(m)`. A star counts profitable intersections `z = n_c+n_j−m` at one centre. A triangle counts three pairwise intersections minus `t = n_a+n_b+n_c−2m`.

Four parts never open a new count, and the reason is quadratic (the manuscript’s). A quadric vanishing on a spanning pair vanishes on their intersection, because the polar form puts that intersection in the radical. Two planes kill the diagonal blocks, a third forces the cross block to be skew, and a fourth plane forces that skew operator to commute with a simple-spectrum diagonal, hence to vanish. After the radical is quotiented, three configurations remain:

1. **Maxwell.** Disjoint parts. Count `Σ T(nᵢ)−T(m)`.
2. **Star.** One centre, profitable leaves only. Count `σ`.
3. **Triangle.** Three complementary `h`-planes. The identity `T(2h)−3T(h) = C(h,2)` is exactly the triangle excess over Maxwell. Smaller tails interpolate and do not add a type.

No `K₄` term: the cokernel is the degree-2 piece of the ideal of the union, and the fourth plane kills it. The oracle does not replay polarization. It tests the count.

**Ceiling on every small 4-part type.** `THEOREM_Q_SPOT m<=6 k=4 checked=251 fail=0`. Each `m ∈ {2..6}`, every nonincreasing 4-tuple with entries in `1..m`, up to three seeds: `Sym²` kernel equals `w_formula(·,T)`.

**Fourth block, quadratic Schur residual** (`residual = rank4 − rank123` of concatenated `Sym²` row blocks):

| m | dims | rank123 | rank4 | residual | w4=pred4 | w3=pred3 | increment | T(last) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 8 | 6,5,5,4 | 36 | 36 | 0 | 25 | 15 | 10 | 10 |
| 7 | 5,4,4,3 | 28 | 28 | 0 | 13 | 7 | 6 | 6 |
| 6 | 4,4,3,3 | 21 | 21 | 0 | 11 | 5 | 6 | 6 |
| 9 | 6,5,4,4 | 42 | 45 | 3 | 11 | 4 | 7 | 10 |

`residual = 0`: the fourth `Sym²` lies in the first three, and the kernel grows by `T(n₄)`, already priced. `residual = 3` grows the kernel by `10−3 = 7` and still hits `pred4`. A fourth part changes the integer and adds no maximizer. This is a row-block rank difference, not a Gram inertia (Law 5).

**Ties hide nothing.** `NEAR_TIE_CANDIDATES 1319`. `NEAR_CHECKED 12 fail=0`, every printed row `gap12=0` and `dep=δ`. Ties are `μ=σ` with `θ` below: `d=17` `(4,4,4,4,4,2)` is `21,21,8` dep 21; `d=19` `(4×6)` is `26,26,8` dep 26. No fourth score.

## T3 · Degree 3 breaks the cap

Same `w_formula` with `T3`. Pairwise geometry survives. The global ceiling does not.

Indexing sanity: `SANITY_SYM3` coordinate subspaces have full rank (`m=4,a=3`: 10=10; `m=5,a=4`: 20=20; `m=6,a=2`: 4=4). Excess is not an off-by-one in `sym3`.

Pairwise span intersection equals `T3(a+b−m)` on all four probes: `(m,a,b,inter,T3(z))` = `(5,3,3,1,1)`, `(6,4,3,1,1)`, `(6,4,4,4,4)`, `(4,2,2,0,0)`, and `rankA=T3(a)` each time. The quadratic identity “intersection of squares is the square of the intersection” has a cubic analogue on these pairs. The peel does not fail at the pair.

`CUBIC_SUMMARY checked=257 equal=246 excess_count=11`. Every excess is 4-part. None under-shoot. Equal controls include 5-part and 6-part tuples: `(5|(3,3,3,3,2))` 9=9; `(6|(4,3,3,2))` 2=2; `(6|(2⁶))` 0=0; `(7|(5,4,3,3))` 6=6; `(5|(4,3,2,2))` 6=6. The eleven failures:

| m | dims | pred3 | ker | excess |
|---|---|---:|---:|---:|
| 5 | 4,4,2,2 | 13 | 14 | +1 |
| 5 | 4,3,3,2 | 9 | 10 | +1 |
| 5 | 3,3,3,3 | 5 | 6 | +1 |
| 6 | 5,5,3,2 | 28 | 29 | +1 |
| 6 | 5,5,2,2 | 22 | 24 | +2 |
| 6 | 5,4,4,2 | 23 | 24 | +1 |
| 6 | 5,4,3,3 | 19 | 20 | +1 |
| 6 | 5,4,3,2 | 15 | 16 | +1 |
| 6 | 4,4,4,3 | 14 | 15 | +1 |
| 6 | 4,4,3,3 | 6 | 8 | +2 |
| 7 | 4,4,4,4 | 3 | 6 | +3 |

Sharp row: four 3-planes in dimension 5, domain `4·T3(3)=40`, ambient `T3(5)=35`, Maxwell 5, kernel 6. Astra’s U-3, on primes `67108859` and `67108837`, reports the same 6. Two labs, disjoint primes, excess one. Mixed cubic slots are where the radical step stops classifying. The `≤ 3` cap is a degree-2 fact. **[FALSIFIED]** as a transplant of Q to `Sym³`. **[SURVIVED]** as evidence the cap is quadratic. Cofactor rigidity of a distance framework is a different operator and was not tested.

## T4 · The scope wall, and the stress samples

`GALE_SUMMARY checked=32 in_scope_fail=0`. Twenty-seven in-scope rows `match=True`. Five OUT rows: `match=None`, `spanSym2=True`, `outside_span_ok=True`. Applying `δ` past the guard fails on all five. The manuscript’s other clause holds on all five.

| parts | d | m | n₁ | μ,σ,θ | naive | dep |
|---|---:|---:|---:|---|---:|---:|
| 10,6,6,5 | 17 | 9 | 10 | 40, 50, 30 | 50 | 40 |
| 11,6,6,5 | 17 | 10 | 11 | 40, 49, 30 | 49 | 40 |
| 16,7,6,4 | 17 | 15 | 16 | 42, 46, 35 | 46 | 42 |
| 2,1,1 | 2 | 1 | 2 | 0, 2, 0 | 2 | 0 |
| 3,1,1,1 | 3 | 2 | 3 | 0, 3, 0 | 3 | 0 |

`K_{2,1,1}` at `d=2` is the manuscript’s poster child: extrapolated `σ=2`, actual dependence 0. `IDENTITY`: `edges=5 primal=5 dep=0 maxwell=5 identity=True formula_delta=None`. `K_{3,1,1,1}` at `d=3`: `edges=12 primal=12 dep=0`.

The wall is one step wide. At `d=17`, `(9,6,6,6)` has `m=n₁=9`, `dep=μ=σ=36`. The ray `(10,6,6,6)` through `(16,7,6,5)` stays on `n₁=m` with `dep=μ=σ` equal to 35, 34, 33, 32, 31 and, on `(·,7,6,5)`, 34 down to 30, every `match=True`. The next graphs, `(11,6,6,5)` and `(16,7,6,4)`, leave `δ` and land on a full span.

Ahrazzle, `m=18`, `d=17`, both primes `agree=True`: `(12,12,9,3)` has `δ=0` (`σ=−3`, `μ=θ=0`); `(13,12,7,4)` has `δ=3` from the star (`σ=3`, `μ=θ=0`).

Who wins inside scope, all `match=True`: triangle on `(13,12,10,2)`, `σ=−2`, `θ=2`, `dep=2`; Maxwell over the star on `(17,8,6,5)`, `μ=18`, `σ=17`, `θ=12`, `dep=18`, and `spanSym2=False`; large negative scores still rigid, `(7,7,7,7,6)` `μ=−37 dep=0`, `(6⁶)` at `d=17` `μ=−81 dep=0`. A star-only reading of #520 is already false on the triangle row.

**Primal = Maxwell − dep** on all eight `IDENTITY` rows (`identity=True`), both sides of the guard:

| parts | d | edges | primal | dep | Maxwell | formula δ |
|---|---:|---:|---:|---:|---:|---|
| 2,1,1 | 2 | 5 | 5 | 0 | 5 | None |
| 3,1,1,1 | 3 | 12 | 12 | 0 | 12 | None |
| 9,8,8,8 | 17 | 408 | 408 | 0 | 408 | 0 |
| 6,5,4,4 | 8 | 134 | 116 | 0 | 116 | 0 |
| 11,6,6,5 | 17 | 283 | 283 | 40 | 323 | None |
| 10,6,6,6 | 17 | 288 | 288 | 35 | 323 | 35 |
| 5,5,4,4,3 | 9 | 175 | 144 | 0 | 144 | 0 |
| 4,4,4,3,3,3 | 8 | 183 | 132 | 0 | 132 | 0 |

`(10,6,6,6)` and `(11,6,6,5)` share Maxwell 323. Inside, dep 35 and rank 288. Outside, dep 40 is the gap `323−283=|E|`, and `formula_delta` is withheld. Identity (3.1) does not need `n₁≤m`. The closed form `δ` does. `(6,5,4,4)` is rigid with slack: 134 edges, rank 116.

**Stress / global rigidity.** One random kernel matrix, one prime. Existence of rank `m` is not the generic-fibre statement Astra uses for Gortler–Healy–Thurston.

| name | scores | nullity | rankS | ambient `T(m)` | reading |
|---|---|---:|---:|---:|---|
| minimal `K_{9,8,8,8}` | `μ=0,σ=−8,θ=−18,δ=0` | 0 | 0 | 120 | infinitesimally rigid, no stress. **[FALSIFIED]** as global |
| `drop=1` brace | same `δ` | 1 | 15 | 120 | `rankS=m`, `zero_cross=0` of 408. **[PARTIAL/FRAGILE]** |
| `drop=2` | same | 2 | 15 | 120 | still one full-rank stress. **[PARTIAL/FRAGILE]** |
| `K_{7,7,7,7,6}` | `μ=−37,σ=−6,θ=−20` | 37 | 16 | 136 | nullity `= δ−μ = 37`, `rankS=m`, `zero_cross=0` of 462. **[PARTIAL/FRAGILE]** |
| `(13,12,10,2)` | `θ=2,δ=2` | 2 | 4 | 190 | short of `m=19`. Astra `S=4`. **[SURVIVED]** as not global |
| `(12,12,9,3)` | `δ=0` | 0 | 0 | 171 | Astra `S=0`. **[SURVIVED]** |
| `(13,12,7,4)` | `δ=3` | 3 | 10 | 171 | Astra `S=10`, `zero_cross=0` of 459. Short of `m=18` |

`μ=0` versus `μ<0` is the split between `rankS=0` on the minimal 4-part graph and `rankS=m` on the overbraced 5-part graph. That matches Astra’s strictness clause. It does not prove a generic stress has that rank.

## Scoreboard

| Claim | Verdict | Executed anchor |
|---|---|---|
| Degree-2 kernel, 4-part, `m≤6`, equals Maxwell/star/triangle | **[SURVIVED]** | `251` checked, `fail=0` |
| Gale `dep=δ` for `n₁≤m` on the 32-witness list | **[SURVIVED]** | `in_scope_fail=0` |
| Same formula at `n₁=m+1` | **[FALSIFIED]** | `(10,6,6,5)` naive 50 vs dep 40; `K_{2,1,1}` naive 2 vs dep 0 |
| Outside the guard, products span `Sym²` | **[SURVIVED]** | five OUT rows, `outside_span_ok=True` |
| Near-ties need a 4-part correction | **[FALSIFIED]** | `12/12`, `fail=0` |
| Ahrazzle rigid / defect 3 | **[SURVIVED]** | both primes, `agree=True` |
| Primal `= Maxwell − dep` | **[SURVIVED]** | `identity=True` on 8 frameworks |
| `Sym³` kernel equals the same ceiling | **[FALSIFIED]** | `246/257` equal, 11 excess; `(3³×4)` in `m=5` is 6 vs 5 |
| Pairwise `Sym³` intersection `= T3(z)` | **[SURVIVED]** on 4 probes | not a theorem |
| Minimal `K_{9,8,8,8}` has stress rank `m` | **[FALSIFIED]** | `rankS=0` |
| A brace, or strict negativity, yields some stress of rank `m` | **[PARTIAL/FRAGILE]** | `drop=1` rank 15; five-part rank 16. One vector, one prime |
| `(4,4,4)` AlphaTensor Jacobian nullity is 139 | **[NOT TESTED]** | only `(3·16−3)+2·47=139`, `equals_139=True` |
| Trilinear nullity equals the free-action count | **[FALSIFIED]** at `n=2,R=2` | `domain=12 target=8 rankJ=8 null=4`, `free_action_count=13`, `extra=−9` |

## Law 5 · Typed maps, and what is excluded

**AlphaTensor (`null=139`, PR K).** Both objects are kernels of a polynomial map into a tensor space. They are not the same map. Gale is linear: within-part pairs → `Sym²(F^m)`, kernel `δ` when `n₁≤m`. AlphaTensor is trilinear: `(U,V,W) ↦ Σ_r u_r⊗v_r⊗w_r`, Jacobian domain `3nR`, target `n³`, trivial-orbit count `(3n²−3)+2R`. The oracle checks that count at `(n,R)=(4,47)`: `45+94=139`. The source comment says this is arithmetic, not a Jacobian. At `(2,2)` the Jacobian is surjective (`rankJ=8`) with `null=4`, while the free-action counter says 13. Free-action arithmetic overcounts that tangent space. **Exclusion:** do not set `δ` equal to `null(J)−139`, and do not read “flip-escape blocked” off this log. A quadratic-symmetric linear map and a trilinear factor map do not share a kernel.

**`continuum` Taylor tower and arXiv:2605.23821v1.** The computed object is `rank(parts 1–3 plus part 4) − rank(parts 1–3)` on `Sym²` generators. Four rows, all with `w4=pred4`. **Exclusion:** that difference is not a Schur complement of a Gram matrix, not an inertia `(n₊,n₋,n₀)`, and not a pivot sequence from a Taylor jet or from 2605.23821v1. No sign was computed. The `≤ 3` ceiling is the radical argument above. The log’s word “Schur” means `rank4−rank123` only.

**#518 / #520 / #541.** #518 is `primal = Maxwell(d,N) − dep`, confirmed on eight frameworks on both sides of `n₁≤m`. Older than #625. #520 Conjecture C is star-dominated at high `d`. The stronger count is forced by `(13,12,10,2)` (`dep=2`, `σ=−2`) and `(17,8,6,5)` (`dep=18`, `σ=17`): a star-only formula fails both. #541 settles `k≤3`. The new load is `k≥4`, sampled by the 251 types and the `k=5,6` Gale rows, not proved by them.

**U-1, U-2, U-3 against Astra.**

- **U-1 (deletion).** Astra’s rule, `r(G−e)=r(G)` unless the whole bipartite block between two parts is a coloop, is not computed here. `STRESS drop` braces by deleting within-part products. It does not delete a cross edge, so it neither supports nor refutes U-1. Shared negative fact only: rank is not “clip `|E|`.” On `K_{9,8,8,8}`, `drop=1` moves `ncond` 120→119 and `nullity` 0→1 and creates `rankS=15`.
- **U-2 (stress rank).** Shared samples match Astra’s `S` column exactly: `0`, `10`, `4` on `(12,12,9,3)`, `(13,12,7,4)`, `(13,12,10,2)`. Strict negativity of `μ,σ,θ` lines up with the one full-rank stress on `K_{7,7,7,7,6}` (`rankS=16=m`), and `μ=0` lines up with `rankS=0` on the minimal four-part graph. Astra’s fibre claim (generic rank, and the formulas `4⌊h/2⌋` or `2b` on a nonempty maximizer) is stronger than one random vector and was not re-derived.
- **U-3 (cubic).** Both oracles find excess one for four 3-planes in dimension 5, on disjoint primes. Astra stops at that counterexample. This log adds ten further excesses, two of size `+2` and one of size `+3` (`(4,4,4,4)` in `m=7`: pred 3, ker 6). The failure is stable.

## Dispositions

**ESCALATE_TO_PROVER.** Degree 2, `N≥d+2`, `n₁≤m`: dependence equals `max(0,μ,σ₁,θ₁₂₃)`, triangle omitted for `k<3`. Cite `251/251`, `27/27` in-scope Gale rows, `12/12` ties, two-prime Ahrazzle controls, and the eight identities. The proof object stays the four-plane argument. The run is two odd primes and is silent on characteristic 2, which that argument uses.

**RE_ENTER_PORTAL_CUBIC.** Swapping `T` for `T3` is false. Eleven excesses, up to `+3`, while pairwise `T3(z)` still matches. A cubic formula has to name a real 4-part generator. First target: four 3-planes in dimension 5, kernel 6 against Maxwell 5, now seen twice. Leave framework cofactors out until that generator is named.

**RE_ENTER_PORTAL_STRESS.** Samples match Astra’s strict test and the published ranks `0, 10, 4`. The claim worth entering is the fibre: if `δ−μ>0`, generic stress rank is the rank of the maximizing support; if `μ,σ,θ` are strictly negative, generic stress rank equals `m`. `drop=1` attaining `rankS=15` on `K_{9,8,8,8}` shows minimal rigidity and global rigidity split where `μ` hits 0. One vector is not that proof.

**HOLD_NO_PR.** No Lean and no patch to #625. No numeric identification with AlphaTensor, with continuum Schur inertia, or with arXiv:2605.23821v1. U-1 stays Astra’s, untested here. Past `n₁≤m` the statement the five OUT rows satisfy is `spanSym2`, and the five naive-δ misses are why the guard stays in the theorem.
