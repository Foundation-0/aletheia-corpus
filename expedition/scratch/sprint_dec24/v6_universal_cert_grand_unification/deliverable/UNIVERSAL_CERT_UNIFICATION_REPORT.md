# One certificate interface for seven physical domains

## 1. What was asked and what was found

Seven earlier studies each proved a safety or performance bound: grid-forming inverters, lattice metamaterials, desalination, solid-state battery separators, dynamic catalysis, fusion divertors, and reachability in systems that combine friction with reversible motion. This study asks whether those proofs share one form, what can be proved once for all of them, and where the shared form stops being enough.

| Status | Statement |
|:--|:--|
| **PROVED** | All seven bounds are instances of one Lean structure, and each instance is sharp. |
| **PROVED** | Margins compose under a shared budget with an exact loss and a unique best split. |
| **PROVED** | On finitely many states, one strict linear barrier exists exactly when there is no positive circuit. The battery, divertor and rotation failures follow from the same lemma. |
| **PROVED** | An interval and affine interpreter for register programs is sound along all runs, over any linearly ordered field. |
| **CHECKED** | 25 genuine certificates pass and 32 tampered ones fail with the predicted tags, in exact arithmetic, in two implementations. |
| **ASSUMED** | The physical premises of each domain. They come from the earlier studies and are hypotheses here. |
| **NOT SHOWN** | That the Python checker equals the Lean model on every input, or that any machine behaves as modelled. |

`L` numbers refer to `lean/UniversalCertUnification.lean`. The variable `K` stands for any linearly ordered field, so each theorem covers rational data and real states.

## 2. The interface

A `UniversalCert` (L195) has an envelope of states, a margin, a reserve, a positive scale and a finite list of prices and slacks. On the envelope every price and slack is nonnegative, and

```
scale(x) * (margin(x) - reserve) = sum_j price_j(x) * slack_j(x)
```

Three consequences need no knowledge of the domain:

- The margin is at least the reserve (L217).
- The reserve is met exactly when every product `price * slack` is zero (L224).
- If one state meets it, no larger reserve is valid (L244).

A fourth theorem limits the claim. Any true bound can be written this way with a single term whose slack is the bound itself (L253). So fitting the interface is no achievement. What counts is that the prices and slacks below are simple quantities whose signs are known beforehand.

## 3. The seven instances

| Domain | Margin | Prices and slacks | Lean |
|:--|:--|:--|:--|
| Grid | `-rate V - V'` | supply balance, decrease form, and the saturation multiplier times the sector room | L321 |
| Lattice | `r/3 - E` | six rational weights times six loading tests | L389 |
| Desalination, work | `W - G` | `(1 - pump eff.) W`, `(1 - recovery eff.) X`, and the internal loss | L441 |
| Desalination, area | `P² A - 4 R G` | one square and the feasibility room | L465 |
| Battery, plate | force budget minus weighted load | depth weights times crack room, compressions times kernel room | L499 |
| Battery, pulse | `3 - rule`, reserve 3 | one product with factor `2 D - 1`, for duty `D` of at least one half | L570 |
| Catalysis, static | best flux minus flux | net drive times the square `(a - b)²` | L612 |
| Catalysis, slow switching | cap minus mean rate | time shares times room below the cap | L638 |
| Divertor | `rho - blend ratio` | species shares times each parent's room | L695 |
| Reachability | entropy production `F.s` | the positive semidefinite form `s.M s` | L824 |

`V` is storage, `r` relative density, `E` Young's modulus over that of the solid, `W` electric work, `G` reversible work or separation target, `X` recovered work, `P` pressure, `R` resistance and `A` area. The seventh domain also has a version of the parent framework, a residual interpolated along one time segment (L299).

Sharpness is proved by an explicit state for each row, L337 to L1036. Where the number of depths, phases or coordinates is free, the state uses one depth and one node, one phase, and three coordinates.

The lattice proof changed in one respect. The original averaging argument uses three directions 60 degrees apart and needs the square root of three. Six rational directions with weights `527/2304` (twice) and `625/4608` (four times) give the same average exactly (L371), so the bound holds over the rationals too. It covers any number of bars (L419).

### Where a domain needs more than the interface

**Battery.** At duty 1/10 and reverse ratio -1/2 the pulse rule is below 3 for argyrodite and above 3 for garnet (L593). No certificate with this margin and a nonnegative reserve covers both (L597).

**Catalysis.** Fast switching averages the rates of the cycle rather than its flux. The averaged state breaks `a b = k²`, so the static certificate says nothing about it, and its flux is strictly higher (L661).

**Reachability.** Take a velocity `F` with energy gradient `e` and entropy gradient `s`. It can be written `J e + M s`, with `J` skew, `M` positive semidefinite, `J s = 0` and `M e = 0`, exactly when (L864)

```
F.e = 0  and  ( F.s > 0,  or  F = 0,  or  F.s = 0 with e not a multiple of s )
```

The scalar test `F.e = 0`, `F.s >= 0` admits more. The excess is precisely the moving states with no production and `e` along `s` (L945), and such states exist (L961). `MetriplecticCert` (L970) therefore extends the interface with the realisation itself. That extension is strict.

## 4. Metatheorem A: composition and margin transfer

Let subsystem `i` have margin `r_i` and lose `L_i` per unit of a shared budget `B`. If no share needs to be negative, a common margin `t` can be guaranteed by some split exactly when

```
t <= T,    T = (sum_i r_i / L_i - B) / (sum_i 1 / L_i)
```

(L1089). The split that reaches `T` is unique (L1112). For every split the excesses over `T`, weighted by `1 / L_i`, add up to zero (L1063), so no slack is hidden: whatever one side gains the others lose at a fixed rate.

For two subsystems the loss is `L_1 L_2 / (L_1 + L_2) * B` (L1122). If an opponent picks the split, each side must survive the whole budget and loses `L_i B` (L1130). Coordination is worth the difference. `compose` (L1145) builds the joint certificate from the two parts, and sharp parts give a sharp whole (L1189).

Reversible coupling costs nothing. Adding a skew term that leaves the entropy gradient in its kernel changes no margin at any strength (L986). Only the dissipative share of a coupling draws on the budget.

*Example.* The three converters of the grid study have sector room 0.0637221, 0.0014642 and 0.0368621. With illustrative costs 1, 3/2 and 2 and a budget of 2/25, the common margin is `187757/130000000`, about 0.00144. The margin reaches zero at a budget of `4987757/60000000`, about 0.0831. None of 861 other splits does better.

## 5. Metatheorem B: exact obstruction

A positive circuit is a set of nonnegative weights, not all zero, under which every admissible multiplier averages to zero (L1210). If one exists, no multiplier is positive on all its states (L1220). For linear multipliers on finitely many states the converse also holds:

> A strict barrier exists if and only if there is no positive circuit (L1360).

The version for arbitrary state functions reads: some function strictly increases along every listed move exactly when no circulation uses those moves (L1388). A failure to find a barrier can thus be settled by exhibiting weights.

| Regime | Circuit | Lean |
|:--|:--|:--|
| Battery pulse | the two electrolytes, on opposite sides of the threshold | L1415 |
| Divertor field line | front requirement rises to the X-point and falls beyond it | L1422 |
| Divertor blend | the blend against its two parents, weights 1, `w`, `1 - w` | L1434 |
| Rotation | `x` and `A x` when `A A x = -omega x` | L1453 |

One theorem collects the four (L1535). Two corollaries are physical. Gradient flow has no rotating plane (L1464). A magnetic force `v x b` equals `-M H v` for all `v` only if `b = 0` (L1506).

The price of a sign change is also exact: in one feature two multipliers always suffice (L1551).

## 6. Metatheorem C: the interpreter is sound

The `blood-continuum-ai` study checks programs over real-valued registers by computing an interval and an affine form for every register. Section 6 of the Lean file models those rules: addition, scaling, products, reciprocals, guards, cell splits, loops and range claims.

**Along runs.** If `check C = true`, every state of a recorded box runs without a trap or a division by zero, satisfies each claim, and moves only into recorded boxes (L2886). By induction this holds for every reachable state at all times (L2903).

**Tampering.** A single reachable state that violates a claim forces rejection (L2916, L2924). On a box the converse can fail, because an enclosure may be too wide. On a single rational point it cannot: acceptance is equivalent to all claims being true (L3182), and a reported fault always has a concrete culprit (L4364).

**Back to the interface.** The checker supplies signs and algebra supplies the identity; together they form a `UniversalCert` whose envelope is the set of runs (L2945). For the physical domains the link is explicit. Each accepted box implies the envelope of the matching certificate:

| Domain | Theorem | Domain | Theorem |
|:--|:--|:--|:--|
| Grid | L4201 | Battery, pulse | L4262 |
| Lattice | L4210 | Catalysis | L4278 |
| Desalination | L4230, L4242 | Divertor | L4290 |
| Battery, plate | L4249 | Reachability (one point) | L4328 |

The short pulse and the divertor fold have no such certificate. Their boxes give the bounds directly (L4271, L4304).

Three loops give bounds for all time: a storage tube under arbitrary extra damping (L4339), a current guard for the battery (L4354), and an entropy that never falls (L4347).

### Executable cross-check

`verify_universal_unification.py` builds each certificate as a typed program and gives it to the unmodified checker of the earlier study. It uses integers and fractions only.

| Domain | Accepted | Rejected | Examples of tampering |
|:--|--:|--:|:--|
| Grid | 3 | 5 | leakage raised above the sector loss; damping allowed to turn negative |
| Lattice | 2 | 4 | 3r/8 entered where Young's modulus r/3 belongs; all volume on two axes, isotropic value kept |
| Desalination | 4 | 5 | work below the reversible minimum; membrane area cut by thirty per cent |
| Battery | 7 | 5 | garnet wave filed under the argyrodite sign; fallback removed behind the guard |
| Catalysis | 3 | 4 | pulsed rate filed as an average of static rates; reverse product above the forward product |
| Divertor | 3 | 4 | share of one species above one; one increasing rule along the whole field line |
| Reachability | 3 | 5 | damped oscillator run backwards; steady motion with parallel gradients |

For every tampered case the harness names the failing tags beforehand and requires exactly that set. It then runs a concrete state that makes each tagged statement false, so no rejection rests on lost precision. It replays 6240 concrete checks against the claimed ranges.

The harness also prints the same 57 programs as Lean terms. The Lean kernel evaluates its own checker on them and must reproduce the verdict and enclosures of each genuine case and the fault list of each tampered one.

### Where the numbers come from

| Domain | Source of the data | Chosen here |
|:--|:--|:--|
| Grid | tightest converter of the three-bus certificate | box around it, Euler step 1/100, extra damping |
| Lattice | the modulus `r/3` | six-family truss with rational directions |
| Desalination | revised hybrid plant, 3.2432 against a minimum of 1.8310; area floor 0.73965 | normalised pressure, resistance and area |
| Battery | bare garnet separator of 100 micrometres, currents 81.93 and 83.54 A/m²; two pulse waves | one-depth reduction; guard on the secant through both currents |
| Catalysis | two static rates, the static cap and the pulsed rate | the five rates of the two-state cycle |
| Divertor | nitrogen and neon thresholds at flux expansion 2, ITER-like case | blend shares, one per cent ranges |
| Reachability | reversed-motion control of the axiom-deletion study | friction 1/3, position 1, momentum 2 |

## 7. Why one form, and where it ends

Each answer below is questioned again until it rests on a proved statement. Four tests guard against stopping too early. **T1:** is it an artefact of the code? **T2:** of the representation? **T3:** does it survive a dual view? **T4:** which certificate ends the chain?

**Why do seven domains fit one structure?** Partly because anything does. T2 catches this at once: by L253 the interface is a format, and agreement on a format is not evidence of shared physics.

**What is shared beyond the format?** The terms fall into three kinds.

1. *Averaging.* Weights are the prices and individual limits are the slacks: lattice directions, battery depths, time shares, species shares.
2. *One square.* Desalination area, the catalytic volcano, and entropy production, which is a semidefinite form.
3. *A loss ledger.* Desalination work, grid storage and the long-duty pulse multiply known signs.

**Why these three?** Each bound says that an average cannot beat its best member, that a square is not negative, or that losses are not negative. T3: in the dual view the prices are multipliers and the bound is weak duality, which gives the same three kinds.

**Why do those facts hold?** Products of nonnegative numbers are nonnegative, and so are squares. T4: the chain ends at L30 and L33, which rest on the axioms of an ordered field. T1: the bounds are proved without the harness, and the harness reaches the same verdicts without those proofs. No further cause was found. The shared bedrock is order arithmetic, not a common physical law.

**Why does it break?** Because the interface asks for one sign per price over the whole envelope. Four regimes violate that.

| Break | What remains true | T4 certificate |
|:--|:--|:--|
| Sign change (battery pulse, divertor fold) | two certificates, one per side | L1220, L1551 |
| Convex blend | equality at best, never strict gain | L1441 |
| Rotation and reversible motion | conserved energy, zero production | L1453, L945 |
| Switching outside the envelope | the certificate is silent, not wrong | L661 |

**Could a cleverer barrier remove the break?** For linear multipliers on finitely many states, no: the circuit is an exact dual witness (L1269). T2 leaves one door open. More features or a larger class of functions may separate the states, as two pieces do in one feature. For arbitrary state functions the only remaining obstruction is a circulation, which no choice of coordinates removes (L1388).

## 8. Novelty

N0 marks known results restated and checked by machine. N1 marks a combination or form not found stated. N2 would mark a new result after a full prior-art review, and none is claimed. The review here was five short web searches plus general knowledge.

| Item | Tag | Prior work |
|:--|:--|:--|
| Linear alternative and positive circuits | N0 | Gordan (1873); Rockafellar on elementary vectors (1969) |
| Budget split with equal margins | N0 | Standard resource allocation by Lagrange multipliers |
| Sound abstract interpretation | N0 | Cousot and Cousot (1977); affine arithmetic, Comba and Stolfi (1993); a verified analyser in Coq, [Jourdan and colleagues](https://hal.archives-ouvertes.fr/hal-01078386) |
| `J e + M s` with two null conditions | N0 | Morrison (1986); Grmela and Öttinger (1997) |
| Stiffest isotropic networks | N0 | [Gurtner and Durand](https://arxiv.org/abs/0805.4712) |
| Barrier certificates checked with Lean | N0 | A [solver and Lean pipeline](https://arxiv.org/abs/2610.30524) for Lyapunov and barrier certificates |
| Exact reach and the scalar gap | N1 | Reach comes from the axiom-deletion study; the gap is stated here |
| One obstruction lemma for the battery, divertor and rotation cases | N1 | No direct statement found |
| Interpreter soundness tied to seven domain certificates over any ordered field | N1 | No direct statement found |

## 9. Limits

- **Premises.** The inverter decrease inequality, the loading tests, the plant balance, the kernel bound and the divertor thresholds are hypotheses. An error in a source study passes through unchanged.

- **Boxes.** Certified ranges are small and were chosen around the source data. They are not operating envelopes of real equipment.

- **Model of the checker.** The Lean model has no change of basis, no quadratic, slope or face claims, and no JSON parsing. Comparisons are folded into the branch. The cases use none of the omitted claim types.

- **Agreement.** Harness and Lean run the same programs, so an error in writing a program down would affect both. The theorems of section 6 that return to each domain guard against this for the accepted boxes.

- **Point case.** Friction is certified at one state by the program and for all states by L1018.

## 10. What would refute this

- A state inside a recorded box that breaks a claim accepted by `check`.
- A split of the budget with every margin above `T`.
- Finitely many states with neither a strict linear barrier nor a positive circuit.
- An axiom beyond the three standard ones in `lean_replay.txt`.
- A tampered certificate from the harness that passes, or fails with other tags.
