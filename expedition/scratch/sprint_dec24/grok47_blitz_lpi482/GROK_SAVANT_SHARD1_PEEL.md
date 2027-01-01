# G4 Savant Shard 1 — Phase-1 Layer-3 Why-Peel

Oracle: `savant_shard1_oracle_results.json`. `249668` checks, `1.7588641259935685` s. `check` raises on the first failure, so the file exists only if every identity held. Corpus actually executed: `U1` (carries `C1`, quadratic `C9`/`C10` box, norm `+1`), `U3` (`C4`, `37a1`/`37b1` half of `C11`), `U4`, `U5`, `U7` (`C12`), `side` (`C3` Gram split, `C5` ray, `C6` Jordan, `C7` order-3 zeros). `C2` five-domain Schur, `C8`, `U6` constants, `U8` fractional `α` are absent from `main`. Tag those `HOLD_NO_PR` (not run). No Lean, no PR.

## Scoreboard

| id | oracle fact | tag | route |
| --- | --- | --- | --- |
| C1 / U1 | kernel criterion on `1602` samples; `Z_5` exponents `(1,1,∞)` with kernels `1` vs `25` | `[SURVIVED]` | `ESCALATE_TO_PROVER` |
| C1 age recipe | level `35`: `F−K=−20`, `Δ=220` | `[FALSIFIED]` | doubled-age `= −I` dies |
| C1 cubic shortcut | `det/g = 529, 175` but last Smith factors `23, 35` | `[FALSIFIED]` | degree-2 formula does not lift |
| U2 | quadratic `g_n` for `m=1..7`, `n<37`; `γ_k`, growth exponent absent | `[PARTIAL/FRAGILE]` | `HOLD_NO_PR` |
| C2 | only `schur_linear_coeff=6` and frozen Stage-13 value `12` | not run | `HOLD_NO_PR` |
| C3 | mod `25`: both kernels `25`; mod `5`: `5I→25`, `rot→5` | `[SURVIVED]` | non-determination |
| C4 / U3 | two-sided linear budget forces `β=0`; Krein form indefinite | `[SURVIVED]` as T4 kill; evasion `[FALSIFIED]` | `HOLD_NO_PR` |
| C5 | `RᵀR(16,13)=(169/144)(16,13)` | `[PARTIAL/FRAGILE]` | growth witness only; shear `s=15` not re-run |
| C6 | power traces of `I` and the Jordan block: `(2,2,2,2,2,2,2)` | `[SURVIVED]` | trace blindness |
| C7 | `−3+3·2ᵏ−3ᵏ=0` only at `k∈{1,2}` for `k<16` | `[PARTIAL/FRAGILE]` | `{2,3}`-unit list and `n=12` not re-run |
| C8 / U6 | no `N_r`, no Laver truncation, no `#3519` | not run | `HOLD_NO_PR` |
| C9 | golden `n=24` Smith `(144,720)`, order `103680`; `λ_B`, dumbbell, Laver periods absent | `[PARTIAL/FRAGILE]` | `HOLD_NO_PR` |
| C10 | norm `+1` at `m∈{3,4,5}`: `Δ=1` and `F−K=1` for `q<5`, `n<9` | `[PARTIAL/FRAGILE]` | box only; uniformizer / discrepancy not re-run |
| C11 | `a_p(37a1)≠a_p(37b1)` at `2,3,5,11,13`; agree at `7` (`−1`) | `[PARTIAL/FRAGILE]` | separation holds; `Sym²` factor not checked |
| C12 / U7 | moments `(0,2)`; three scale/leg clashes; Frobenius `2↦6` | `[SURVIVED]` numerically | typed functor still open |
| U4 | vacuous complement, order `2>1`; `A(t)=t` indefinite | `[FALSIFIED]` | `HOLD_NO_PR` |
| U5 | histogram exact; all `12` tuples `g=1,D1=0,D2=2`; `Y⁴` quotient `(ℤ/p)¹²` | sandwich `[SURVIVED]` as open; `Y⁴` strictness `[SURVIVED]` as settled | `RE_ENTER_PORTAL_motives_LPI457` |
| U8 | no `α`, no viscosity ball | not run | `HOLD_NO_PR` |

## Exact U1 numbers

`E(n)`: `11↦0`, `12↦−4`, `22↦−44`, `24↦−20`.

Smith of multiplication-by-`v`:

- `11: (1,1,23)`, `12: (1,1,35)`, `22: (1,23,23)`, `24: (5,5,35)`.
- `det/g`: `22↦529=23²`, `24↦175=5·35`. Same level `q=23` at ages `11` and `22`, defects `0` and `−44`.

Census. `q=23`: `Δ=44`, fibres `{1: 12123, 2: 44}`. Doubled age `n=22`: `F=485`, `K=529`, `F−K=−44=−Δ`. Half age `n=11`: `F−K=0`. Extrema: max `44` at age `44`, min `−44` at age `22`; `6` divisors, `2` lengths.

`q=35`: `Δ=220`, fibres `{1: 42655, 2: 220}`. Doubled age `n=24`: `F=855`, `K=875`, `F−K=−20`, and `20<220`. Half age `n=12`: `F−K=−4`. Extrema: max `220` at age `96`, min `−164` at age `48`; `12` divisors, `5` lengths. Both levels have fibres in `{1,2}` only.

Kernel pair `p=5,k=2,r=3`. Reduced kernels `N=1`, `L=N−5e_{2,1}=25`. Integral Smith `N=(5,5,0)`, `L=(5,305,0)`, `305=5·61`, `61` a `5`-adic unit. `Z_5` exponents both `(1,1,∞)`. Traces `N=0`, `L=150`, both `0 mod 25`.

Permutation box: `1602` samples, criterion `|tr Uⁿ|=dim W` iff every fibre power is the identity, or a swap on a doubleton. A `3`-cycle and a transposition both have trace `−1`; dimensions `2` and `1`. A triple cannot hit the negative extreme (`|tr|=1<2`).

Golden `m=1,n=24`: matrix `[[28656,46368],[46368,75024]]`, Smith `(144,720)`, cardinality `144·720=103680`.

## Exact U3, U4, U5, U7, side

`37a1`: `Δ=37`, `j=110592/37` (numerator `110592`, `110592≡36 mod 37`). `E_5: y²=x³−25x` has `j=1728` and `rhs(−x)=−rhs(x)` on `x∈[−8,8]`.

`a_p(37a1)`: `2:−2, 3:−3, 5:−2, 7:−1, 11:−5, 13:−2`.

`a_p(37b1)`: `2:0, 3:1, 5:0, 7:−1, 11:3, 13:−4`.

Partial Euler ratio `∏_{p≤80, p≠37} (#37a1/#37b1) = 4198349155000/303350242887`.

Point: `2(0,0)=(1,0)`, `4(0,0)=(2,−3)` integral, `8(0,0)=(21/25,−69/125)` on the curve. Odd `3×3` skew determinants on `a,b,c∈[−3,3]` are `0`; `det[[0,5],[−5,0]]=25`. Krein template `det=t(t²+9)`. Form of `[[t,3],[−3,t]]` equals `t(x²+y²)`: value `−1` at `(t,x,y)=(−1,1,0)`, value `25` at `(1,3,4)`. `det(I+skew([[0,4],[−4,0]]))=17`. Every `β∈{±1,±4}` fails two-sided nonnegativity of `βt`.

U4: `diag(t²,1)` has order `2` and kernel dimension `1`, while a one-point complement makes `P1–P4` vacuous (`0` distinct pairs). `A(t)=t` is indefinite and nonsingular. Classical Schur on `b,c,d₀,e=3,1,2,5` has linear coefficient `d₀b=6≠0` with `P124` unused. Two-sided budget on `βt+γt²` holds for `(β,γ)=(0,1)` and fails for `(1,0)`. Frozen Stage-13 Schur `(z+y)²+(4/3)y²` at `(y,z)=(3,−3)` equals `12`.

U5: `952` sorted `6`-tuples mod `13`. Histogram `{(0,0):56, (0,1):836, (0,2):48, (1,2):12}`. All `12` defect tuples have `g=1`, `D1=0`, `D2=2`, so `p T_A ⊆ C_A(1) ⊆ T_A`. Tuples: `(1,1,1,1,1,8)`, `(1,5,5,5,5,5)`, `(2,2,2,2,2,3)`, `(2,10×5)`, `(3,3,3,3,3,11)`, `(4,4,4,4,4,6)`, `(4,7×5)`, `(5,12×5)`, `(6,6,6,6,6,9)`, `(7,9×5)`, `(8,8,8,8,8,12)`, `(10,11×5)`. Separate `Y⁴` witness `(1,1,1,3,3,4)` with tree `((1,1,11),(1,2,10),(3,3,7),(3,4,6))`: costs `[(2,2),(0,2),(0,2)]`, `B_n=(0,2,4,6,8,10)`, `D=(0,1,3,5,7,9)`, gaps `(0,1,1,1,1,1)`. Quotient `(ℤ/p)¹²` for `n≥2`.

U7 clashes `(ε,δ,t,a,μ,μ/t)`:

- `(1/5,1/5,11/10,10,21/2,105/11)`
- `(1/8,1/7,17/16,16,33/2,264/17)`
- `(1/20,1/20,41/40,40,81/2,1620/41)`

Each has `0<t−1<ε`, `|1/t−1|<δ`, `μ∈(a,ta]`, `μ/t≤a`. Moments of `(−1,1)` and `(1,−1)` are both `(0,2)`; only `(1,−1)` is a nonnegative closed prefix. Discrete powers of `2` miss `(1,2)`. Support `(1,5]`, sample `2`, Frobenius image `3·2=6`. Monoid: `1+1=2` against `2·2=4`.

Side: Gram of `[[3,−4],[4,3]]` is `25I`, `det=25`. Order-3 zeros `{1,2}`.

## T1–T4

### F1. Doubled-age scalar recipe at level 35 `[FALSIFIED]`

T1. Saturation at `2n` with `e_n|q` was read as `U^{2n}|_W=−I` and `|E(2n)|=Δ(q)`. Level `23` matches: `F−K=−44=−Δ`.

T2. Change the modulus. At `q=35` the same recipe gives `−20` against `Δ=220`. The trace still attains `Δ`, but at age `96`, not at the doubled age `24`. Fibre type is unchanged (only `1` and `2`), so the failure is which permutation power is scalar, not a new fibre size.

T3. Negating "max lives at saturation" does not negate `|F−K|≤Δ`. Both tested ages obey the inequality. The dual statement that survives is the permutation criterion, not a formula in `n` and `e_n`.

T4. Bedrock: `Δ(q)=max|tr Uⁿ|_W|` on the tested windows, with equality to `|E(n)|` only when the action is scalar. False bedrock: "the saturated age is the argmax."

### F2. Degree-2 Smith shortcut on the plastic cubic `[FALSIFIED]`

T1. For quadratics, last factor `=|det|/g`. The golden row obeys it: `720=103680/144`.

T2. On the plastic cubic the middle factor appears. Age `22`: factors `(1,23,23)`, `|det|/g=529`. Age `24`: `(5,5,35)` against `175`. Last factor is still the level `q`. The shortcut drops the repeated middle invariant.

T3. Inverting "Smith is two numbers" shows the quadratic closed form (`g` equals the even/odd formula for `m<8`, `n<37`) is degree-specific. It does not migrate to `X³−X²−X−1`.

T4. Bedrock: report the full invariant-factor list. False bedrock: `e_n=|det|/g_n` as a degree-free identity. U2's cubic bridge stays open; only the quadratic box ran.

### F3. Dynamic P124 unifies Stage 13 with Fredholm order `[FALSIFIED]`

T1. Add `t` and a derivative `B` and hope `P1+P2+P4` bounds `ord det`.

T2. `A(t)=diag(t²,1)` has order `2` and a `1`-dimensional kernel. The complement is a point, so `P1–P4` hold vacuously and do not see the order. Classical Schur produces linear coefficient `6` from `d₀b≠0` alone.

T3. Impose both signs on `βt+γt²`. Then `β=0`. The derivative observable is set to zero. That is Herbert's T4 kill, reproduced, not escaped. The frozen Stage-13 form equals `12` at one point and supplies no `d/dt`.

T4. Bedrock: `P124` is a uniqueness test on the complement. False bedrock FB-1 and FB-7: the skeleton does not create a kernel derivative, and uniqueness is not existence. Route `HOLD_NO_PR`.

### F4. Krein / indefinite pencil evades two-sided T4 `[FALSIFIED]` as an evasion; T4 `[SURVIVED]`

T1. Odd rank wants `det~ct` with `c≠0`. The template `t(t²+9)` has order `1` and positive linear coefficient `9`.

T2. Expand the symmetric part. The skew entries cancel and the form is `t(x²+y²)`, negative at `t=−1`. A two-sided PSD hypothesis is not satisfied, so the template is not a counterexample to T4. The `1×1` budget `βt≥0` on both signs forces `β=0` for each tested `β≠0`.

T3. Odd skew dimension kills the determinant (`3×3` skew det `0` on the box; `2×2` need not: `25`). `I` plus skew can have positive det `17` without being a two-sided PSD family. Dualizing to `A'(0)` still yields `B=0` once both signs are imposed.

T4. Bedrock: no symmetric two-sided PSD family has simple-zero determinant. False bedrock: "drop positive-definiteness, keep a Krein sign, and the odd zero appears inside the same theorem." `37a1` is present (`Δ=37`, non-integral `j`, non-torsion via the octuple). `4(0,0)=(2,−3)` is integral, so it is not the Nagell–Lutz witness. No Euler-factor pencil was built. `37a1` vs `37b1` separate at `p=2` (`−2` vs `0`). Route for a new global operator: `HOLD_NO_PR`.

### F5. "Smith data" without a ring `[PARTIAL/FRAGILE]`

T1. Blindness was stated as: Smith lists do not determine `min ker`.

T2. Over `ℤ`, the lists differ: `(5,5,0)` vs `(5,305,0)`. Over `ℤ₅` the unit `61` drops and both exponent lists are `(1,1,∞)`, while kernels are `1` and `25`. Traces `0` and `150` agree mod `25`. The valuation formula returns the same split: `5^{min(k+δ,s+2α)}` equals `1` and `25`.

T3. A formula of the integral Smith list can see `L`. A formula of the `ℤ₅` exponents cannot. The collision survives only after the ring is named.

T4. Bedrock: non-determination is `ℤ_p`-exponent blindness plus the kernel action. False bedrock: every Smith list is blind, or every Smith list determines the kernel.

### S1. Permutation criterion and the forgotten subgroup `[SURVIVED]`

T1. `F−K=tr(Uⁿ|_W)` and `Δ=max|tr|`.

T2. Extremal absolute trace equals dimension iff the power is scalar on fibres (`I`, or `−I` on doubletons). Same trace `−1` sits on a `3`-cycle (dim `2`) and a transposition (dim `1`). `1602` block-permutations, parts of size `≤5`, ages `<7`, zero criterion failures.

T3. Knowing `Δ` does not recover the subgroup. Level `23` age `11` has trace `0` while `Δ=44`.

T4. This is the finite layer of FB-3. It is small enough to formalize. It does not classify scalar ages for every plastic modulus: level `35` attains `220` at age `96` and only `−164` at age `48`.

### S2. Twelve `d=13` sandwiches; `Y⁴` strictness `[SURVIVED]` in two different senses

T1. The unlock asked whether any of the `12` tuples collapses `C_A(1)` onto `T_A` or onto `pT_A`.

T2. Every tuple has gap `1` and `D1=0`, `D2=2`. The histogram matches `56+836+48+12=952`. The sandwich stays `pT ⊆ C ⊆ T`. Nothing in the tree computes the quotient between the ends.

T3. On a different variety the gap is computed. Witness `(1,1,1,3,3,4)` has `B_n−D_n=1` for `n≥2` on a rank-`12` lattice, which is the stated `(ℤ/p)¹²`. Settling `Y⁴` does not move the Fermat sixfold.

T4. False bedrock FB-5: finite walk data were expected to decide strictness. They reconfirm the open arrow. The colength needs the motive files.

### S3. Scale window versus leg window `[SURVIVED]` as a numerical obstruction

T1. A bridge would send leg modifications `pos(P,Q)` to a scale family `Z` and preserve both jump splits and scale identifications.

T2. The uniform point `t=1+min(ε,δ)/2`, `a=1/(t−1)`, `μ=a(1+t)/2` lies in the leg `(a,ta]` while `μ/t` does not, and `|μ/(μ/t)−1|=|t−1|` sits inside the scale tolerance. Three rational windows all clash. No flag was evaluated; the demands disagree before a functor is chosen.

T3. First moment and total sum see neither order nor the transverse pair: both orders have moments `(0,2)`. Second moment sees the pair and still misses order. Additive leg degree `1+1` is not Gaussian rank `2·2`. A sample in `(1,5]` leaves the interval under `×3`. Cyclic dilations by `2` miss `(1,2)`.

T4. False bedrock FB-5 in finite form. The oracle does not instantiate `ShtukaOf` or `ShtukaCondition` from the source files. Gate (iv) still stands: three windows are a schema, not a reading of the definitions. Route is re-entry, then a prover, not a PR now.

### S4. Side collisions that the five unlocks do not decide

C3 `[SURVIVED]`. Same Gram `25I` and same det `25`. Kernel orders agree mod `25` (`25=25`) and split mod `5` (`25` vs `5`). Finite determinant data miss depth `1` after reduction. T4: the observation quotient changed with the modulus; the integral Gram did not.

C6 `[SURVIVED]`. Seven power traces equal `2` while the Jordan block is not `I`. T1 trace calculus identifies them. T2 the nilpotent part is invisible to `tr(Uⁿ)`. T4 restates FB-3 on `2×2` matrices.

C5 `[PARTIAL/FRAGILE]`. Factor `169/144>1` on the ray of `(16,13)` shows this non-normal retracing amplifies. The falsifier of "every non-normal `D` amplifies" (shear `s=15`) was not re-run. Do not promote the witness to the full collision.

C7 `[PARTIAL/FRAGILE]`. Closed form has no extra zero before `k=16`. That does not touch the `7+21` `S`-unit list or a Skolem cutoff `N_r`.

## Ranked Top 3 surviving blind spots

1. **Kernel action past Smith exponents (C1/U1), including the dead doubled-age recipe.** Proved in the oracle: `1602`-sample criterion; `Z_5` pair kernels `1` vs `25`; level `23` scalar at age `22`; level `35` not scalar at age `24`, with `Δ` attained at age `96`. Unproved: the scalar-age law for general `q`, and the growth of `Δ(q)`. Disposition: **`ESCALATE_TO_PROVER`** for the finite criterion and the explicit pair only. Do not attach a growth-exponent claim.

2. **Integral-motive colength on the twelve `d=13` tuples (U5).** Oracle locks `g=1`, `D1=0`, `D2=2` on all `12` and the histogram. `C_A(1)` is still an unknown step between `pT_A` and `T_A`. `Y⁴` is already strict of rank `12` and is not this question. Disposition: **`RE_ENTER_PORTAL_motives_LPI457`**.

3. **Typed `ShtukaCondition` ↔ `ShtukaOf` bridge (U7).** Uniform clash schema, moments `(0,2)`, Frobenius escape `2↦6`, monoid `2≠4`. Flags were not read off the `gln` / leg definitions. Disposition: **`RE_ENTER_PORTAL_constantterm_gln`**. After the definitions match the schema, the obstruction can move to the prover. Until then **`HOLD_NO_PR`**.

Not in the top 3, and not open in the way the shard hoped: U4 is falsified (`β=0`, order `2>1`). U3's two-sided PSD evasion is falsified; a global non-CM pencil was not constructed (`HOLD_NO_PR`). U2, U6, U8, C2, C8 were not decided by this JSON (`HOLD_NO_PR`).
