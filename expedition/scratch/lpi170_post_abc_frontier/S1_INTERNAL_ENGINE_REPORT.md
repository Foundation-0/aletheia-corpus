# S1 | What the logarithmic tail saves

**Result.** There are two separate gains. The rational proof reduces the inner exponent of the triple exponential for every precision. The many-term proof changes the fixed-arity exponent controlling the minimum admissible κ to order $q\log(q+1)$. Neither removes an exponential level. The lower bounds below concern a specified counting certificate and threshold formula. They say nothing about the smallest mathematically possible abc constant.

**Verification.** Both Lean files compile and replay, as do the eight cached imports on individual replay. All 23 theorem queries return exactly the three standard axioms. **The literal proper-subset requirement fails** even though there are no additional dependencies outside the list. The complete outputs, signatures and dependency paths follow the mathematical audit.

## Rational result and exact tower accounting

Use $t\ge0$ integral and $\epsilon=1/(t+1)$. Write
$$
l=\left\lceil2874(t+2)/512\right\rceil-3,\quad m=2^l,\quad
e=\min(\lfloor23t/2\rfloor+82,\lfloor91t/8\rfloor+84).
$$
For $x\in\mathbb Q\setminus\{0,1\}$, `rational_height` yields
$h(x)\le(1+\epsilon)\operatorname{logRadical}(x)+2^{2^e}$.
For coprime positive integers $a+b=c$, the reduced denominator of $x=a/c$ is $c$. Outside the primes of $abc$, both $x$ and $x-1=-b/c$ are units. Hence `log_le_of_add_eq` and `abc_explicit` give
$$
c\le \exp(2^{2^e})\,\operatorname{rad}(abc)^{1+\epsilon}.
$$
The upstream exponent is $12t+89$ and the local #199 snapshot uses $e_0=\lfloor23t/2\rfloor+84$. The exact saving is
$\max(2,\lfloor23t/2\rfloor-\lfloor91t/8\rfloor)$, asymptotically $t/8+O(1)$. At $t=0,1,32$ the old and new exponents are respectively $84\to82$, $95\to93$, $452\to448$. The theorem `strict` compares the resulting constants directly. These are units in the innermost exponent.

| Source relative to `studies/abc-improved/lean/AbcImproved` | Contribution |
|---|---|
| `Count.lean`, `exists_aux` and `auxiliary2868` | Two translates, $d=32$, increment $u=2611$, margin $8d=256$, so $u+8d=2867<j=2868$. |
| `Slope.lean`, `formBounds` and `excess` | $D=512(l+3)$, $r=8192(l+3)=16D$, chart parameter 1. The chart error contributes $96D/r=6$, giving $D(h-N)<2874h$ above threshold. Thus $D\ge2874(t+2)$ suffices. |
| `OnLine.lean` lines 79, 167, 173 | $X=64(r+m+D+j)$, $Y=X^{2m+7}$, width $160r$. |
| `Range.lean` lines 111–112 and `OnLine.lean` lines 284–291 | Chain length 2, Witt length $m+1$. The field-degree multiplier becomes 1 over the rationals. The threshold is $T=Y^{211815584\cdot25\cdot160r(m+1)}$. |
| `S1Rational.lean` lines 25–95 | $l\ge9$, $X\le2^{l+18}$. Bound the exact power of 2 in this majorant by $2^e$ to obtain $T\le2^{2^e}$. |
| `S1Rational.lean` lines 96–147 | Use the excess inequality at large height, accommodate smaller heights by adding the threshold, then exponentiate to recover $c$. |

Here is the arithmetic saving in the fifth row. Since $m\ge512$, $50(2m+7)(m+1)\le101m^2$. It suffices to prove
$$
101\cdot211815584\cdot4000\cdot8192(l+18)(l+3)\le50\cdot2^{e-2l}.
$$
`factor_le` handles $0\le t<32$ by finite kernel reduction. From $t-16$ to $t$ the depth grows by at most 90 and at most doubles. The two affine floors increase by exactly 184 and 182. Thus the left side grows by at most four and the right by at least four. `power_le` and `threshold` use this estimate directly, avoiding the coarser $2^{41}$ bound and the extra auxiliary rounding in the old `threshold_le`. The repaired proof isolates the two floor equalities and explicitly simplifies the natural-number factors before applying `power_le`.

## What prevents a level collapse in this calculation

For the prime $p$ put $A_0=p^m$, $L=(D+i)A_0+1$, $U=cA_0$, $\beta=\log(2)/B$. Here $c$ denotes a cutoff. Write $E$ for the Gibbs mean deficit and $P=4B\,\mathrm{tailBound}(m,\beta,DA_0)$. The certificate assumes
$$
2(E(L)+P)<E(U),\qquad B\le2iA_0,\qquad c+i<D+j.
$$
The deficit grows at most one per unit, so `window_cost` gives $U>L$ and $E(L)+2P<U-L$. In particular $D+i<c$, hence $2i<j$. With $y=U-L$, the first dyadic increment estimate forces $L<(l+1)B+2y$ since otherwise $E(L)\ge y$. This gives $3(D+i)<2(l+1)i+2c$. Eliminating $i,c$ gives `twoCentre_obstruction`,
$$
2D<\max(4,2l+1)j.
$$
Even ignoring the nonnegative pole term at this step, the slope condition $j(t+2)\le D$ forces $l\ge t+2$ by `jet_depth_required`.

For $B=16dA_0$, $D=16d(l+3)$ and $d>0$, set $b=dA_0$. The margin ensures $L\ge(l+3)B+8b$. Successive intervals contribute $8b,12b,7b$, giving $E(L)\ge27b$. At $DA_0=(l+3)B$, $m\exp(-\beta DA_0)=1/8$, so the charged majorant has $2P=B=16b$. The window therefore costs more than $43b$ in length. With $i\ge8d$ and the degree constraint this forces $j>59d$. The shared slope now requires $16(l+3)>59(t+2)$. At $d=32$ this only forces $j>1888$, leaving slack below 2868.

Finally `raw_threshold_floor` proves for $X\ge2$, $R\ge1$,
$$
(X^{2m+7})^{R(m+1)}\ge2^{2^{2l+1}}.
$$
The factor $2m+7$ comes from the size bound and $m+1$ from the vanishing range. With the slope this already gives $2^{2^{2t+5}}$ for the raw height threshold. Exponentiating this threshold to get an ordinary multiplicative constant costs the third level. A different count, a different range or another treatment of the small-height branch lies outside this obstruction. The two modules use separate declarations with matching numerical formulas. The identification across snapshots is an arithmetic comparison in this report.

## Lean verification record


```
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
```

Both S1 compilations exited 0 without warnings. The eight imported AbcImproved oleans came from the existing scratch cache. Each line below is the complete combined output of a separate `leanchecker -v MODULE` invocation, each with status 0. No whole-library replay is claimed.

```
replaying AbcImproved.Range
replaying AbcImproved.Defs
replaying AbcImproved.GluedSystem
replaying AbcImproved.Pullback
replaying AbcImproved.Vanishing
replaying AbcImproved.OnLine
replaying AbcImproved.Count
replaying AbcImproved.Slope
replaying InternalEngineBeyondAbc
replaying S1Rational
```

**Axiom verdict.** All 23 results equal the permitted set. Zero contain any extra axiom. Zero are proper subsets. A literal strict-subset gate therefore fails. Even the constants occurring in the theorem types carry all three dependencies, as these separate diagnostic queries show. Changing proof tactics alone cannot remove dependencies from the statements.

```
'Real.exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'NumberField.absLogHeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Real.log' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogTangent.hasBoundedHeightRelation_or_hasShortFamily_of_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NumberField.absLogHeight₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'JetCount.meanDeficit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### InternalEngineBeyondAbc.lean

SHA-256 `d3fafa8a5ea28dcadd89d24eb26b3790891b2e6c30a8e2d662ea78dc4c1dc171`. All 16 public theorems matched their queries by name. The whole-word scan found zero occurrences of `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

Verbatim source headers through the result type, with surrounding binders and definitions. Proof bodies and documentation are omitted.

```lean
import New.Corollaries.ManyTermAbc.Enlarge

import New.Vojta.Abc.WittVanishingOnLine

import New.Vojta.AuxiliaryPolynomial.Main

noncomputable section

namespace InternalEngine

open Real Module Submodule NumberField IsDedekindDomain AdelicNorm LogTangent Function
  VanishingSum

def loss (n : ℕ) := n.choose 2 * (n + 3) + n

def budget (n q : ℕ) := loss n * (1 + (n.choose 2 + 1) * q)

def entryBound (n t : ℕ) := (n + 1) ^ 2 * (t + (n + 3))

def relationSize (n : ℕ) := (n + 5) ^ (n + 5)

def tailBits (k : ℕ) := 5 * (k.log2 + 1) + 11

def jetLog (r k : ℕ) := 100 * k * (r * (r * tailBits k + 5))

theorem parameters {ι : Type} [Fintype ι] {k H : ℕ} (hH : 0 < H) (le : H ≤ k)
    (hk : 3 * (Fintype.card ι + 1) ≤ k) :
    ∃ P : ShortTangentParameters ι, P.H = H ∧ P.precision = k ∧
      P.logJetOrder = jetLog (Fintype.card ι + 1) k ∧
      P.tailExponent = (Fintype.card ι + 1) * tailBits k

def precision (B g : ℕ) := 8 * B * (g + 1) ^ 5

def shortExponent (B g : ℕ) :=
  2 ^ 120 * ((2 * g + 1) * jetLog (2 * g + 1) (precision B g))

open Fintype Size in

theorem short_vector {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    {B g κ : ℕ} {x : ι → F} {ℓ : ℝ} (card_le : card ι ≤ g)
    (hκ : 2 ^ shortExponent B g ≤ κ) (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ)
    (hJ : 2 ^ κ * degreeDiscrError F κ ≤ B * ℓ) {l : ι} (lt_height : ℓ < absLogHeight₁ (x l)) :
    ∃ u ∈ relationTangentSpace g x, u ≠ 0 ∧ IsShort x ℓ u

def tangentExponent (n q : ℕ) := shortExponent (entryBound n (budget n q)) (relationSize n)

variable {F : Type} [Field F] [NumberField F] {n κ : ℕ} {x : Fin (n + 1) → F}
  {S : Set (HeightOneSpectrum (𝓞 F))}

theorem osculating_of_budget {t : ℕ} {ℓ : ℝ}
    (hκ : 2 ^ shortExponent (entryBound n t) (relationSize n) ≤ κ)
    (sum : ∑ i, x i = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0)
    (hx : ∀ i, x i ≠ 0)
    (finite : S.Finite) (equal : ∀ v ∉ S, ∀ i j, v.valuation F (x i) = v.valuation F (x j))
    (one_le : 1 ≤ ℓ) (height_le : absLogHeight x + truncatedCount S ≤ t * ℓ)
    (large : 2 ^ κ * degreeDiscrError F κ ≤ entryBound n t * ℓ) :
    IsOsculating x (truncatedCount S + (n + 2) * ℓ) (sumZero F _)

theorem height_of_osculating {ℓ N : ℝ} (hx : ∀ i, x i ≠ 0) (one_le : 1 ≤ ℓ)
    (flag : IsOsculating x (N + (n + 2) * ℓ) (sumZero F _)) :
    absLogHeight x ≤ n.choose 2 * N + loss n * ℓ

theorem solve_budget {h N : ℝ} {q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (ineq : h ≤ n.choose 2 * N + loss n * ((h + N) / budget n q)) :
    h ≤ (n.choose 2 + 1 / (q : ℝ)) * N

theorem sUnit_height {q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ)
    (sum : ∑ i, x i = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0)
    (finite : S.Finite) (equal : ∀ v ∉ S, ∀ i j, v.valuation F (x i) = v.valuation F (x j)) :
    absLogHeight x ≤ max
      ((n.choose 2 + 1 / (q : ℝ)) * truncatedCount S)
      (n.choose 2 * truncatedCount S + loss n *
        max 1 (2 ^ κ * degreeDiscrError F κ / entryBound n (budget n q)))

theorem power_sum_index {q m : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ) {a b : Fin (n + 1) → F}
    (ha : ∀ i, a i ≠ 0) (hb : 0 < absLogHeight b)
    (sum : ∑ i, a i * b i ^ m = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ →
      ∑ i ∈ I, a i * b i ^ m ≠ 0)
    (finite : S.Finite)
    (ea : ∀ v ∉ S, ∀ i j, v.valuation F (a i) = v.valuation F (a j))
    (eb : ∀ v ∉ S, ∀ i j, v.valuation F (b i) = v.valuation F (b j)) :
    (m : ℝ) ≤ (max
      ((n.choose 2 + 1 / (q : ℝ)) * truncatedCount S)
      (n.choose 2 * truncatedCount S + loss n *
        max 1 (2 ^ κ * degreeDiscrError F κ / entryBound n (budget n q))) +
          absLogHeight (fun i ↦ (a i)⁻¹)) / absLogHeight b

open UniqueFactorizationMonoid

theorem integer_height {q R : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ) {z : Fin (n + 1) → ℤ}
    (coprime : Finset.univ.gcd z = 1) (sum_eq : ∑ i, z i = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, z i ≠ 0)
    (hR : R ≠ 0) (rad : radical (∏ j, z j).natAbs ∣ R) (i : Fin (n + 1)) :
    log |(z i : ℝ)| ≤ max
      ((n.choose 2 + 1 / (q : ℝ)) * log R)
      (n.choose 2 * log R + loss n *
        max 1 ((2 : ℝ) ^ κ / entryBound n (budget n q)))

end InternalEngine

namespace InternalEngine

open Real WittJet JetCount

open scoped ENNReal

variable {p m l B D j i c : ℕ} [Fact p.Prime]

theorem window_cost {β : ℝ} (hβ : 0 < β) {L U : ℕ} {P : ℝ≥0∞}
    (few : 2 * (meanDeficit p m β L + P) < meanDeficit p m β U) :
    L < U ∧ meanDeficit p m β L + 2 * P < ((U - L : ℕ) : ℝ≥0∞)

theorem twoCentre_obstruction (hm : m = 2 ^ l) (hB : 0 < B)
    (margin : B ≤ 2 * (i * p ^ m)) (deg : c + i < D + j)
    (few : 2 * (meanDeficit p m (log 2 / B) ((D + i) * p ^ m + 1) +
      4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) <
        meanDeficit p m (log 2 / B) (c * p ^ m)) :
    2 * i < j ∧ 2 * D < max 4 (2 * l + 1) * j

theorem jet_depth_required {n : ℕ} (hm : m = 2 ^ l) (hB : 0 < B)
    (margin : B ≤ 2 * (i * p ^ m)) (deg : c + i < D + j)
    (few : 2 * (meanDeficit p m (log 2 / B) ((D + i) * p ^ m + 1) +
      4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) <
        meanDeficit p m (log 2 / B) (c * p ^ m))
    (slope : j * (n + 2) ≤ D) : 2 ^ (n + 2) ≤ m

end InternalEngine

namespace InternalEngine

open Real WittJet JetCount

open scoped ENNReal

variable {p m l B D j i c : ℕ} [Fact p.Prime]

theorem three_interval_gain {b L : ℕ} (hm : m = 2 ^ l) (hB : 0 < B)
    (unit : B = 16 * b) (hL : (l + 3) * B + 8 * b ≤ L) :
    ((27 * b : ℕ) : ℝ≥0∞) ≤ meanDeficit p m (log 2 / B) L

theorem pole_charge (hm : m = 2 ^ l) (hB : 0 < B) {g : ℕ} (hg : g = (l + 3) * B) :
    2 * (4 * B * tailBound m (log 2 / B) g) = B

theorem shifted_count_obstruction {d : ℕ} (hm : m = 2 ^ l) (hd : 0 < d)
    (hB : B = 16 * d * p ^ m) (hD : D = 16 * d * (l + 3))
    (margin : B ≤ 2 * (i * p ^ m)) (deg : c + i < D + j)
    (few : 2 * (meanDeficit p m (log 2 / B) ((D + i) * p ^ m + 1) +
      4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) <
        meanDeficit p m (log 2 / B) (c * p ^ m)) : 59 * d < j

theorem shifted_depth {d n : ℕ} (cost : 59 * d < j)
    (slope : j * (n + 2) ≤ 16 * d * (l + 3)) : 59 * (n + 2) < 16 * (l + 3)

theorem raw_threshold_floor {X R : ℕ} (hX : 2 ≤ X) (hR : 1 ≤ R)
    (hm : m = 2 ^ l) :
    2 ^ 2 ^ (2 * l + 1) ≤ (X ^ (2 * m + 7)) ^ (R * (m + 1))

end InternalEngine
```

Queries in source order and exact compiler output follow.

```lean
#print axioms power_sum_index
#print axioms parameters
#print axioms short_vector
#print axioms osculating_of_budget
#print axioms height_of_osculating
#print axioms solve_budget
#print axioms sUnit_height
#print axioms integer_height
#print axioms window_cost
#print axioms twoCentre_obstruction
#print axioms jet_depth_required
#print axioms three_interval_gain
#print axioms pole_charge
#print axioms shifted_count_obstruction
#print axioms shifted_depth
#print axioms raw_threshold_floor
```


```
'InternalEngine.power_sum_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.short_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.osculating_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.height_of_osculating' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.solve_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.sUnit_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.integer_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.window_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.twoCentre_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.jet_depth_required' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.three_interval_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.pole_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.shifted_count_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.shifted_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'InternalEngine.raw_threshold_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### S1Rational.lean

SHA-256 `d72593b95cf1512a70a6fb888b7f9f817ba1fd85f1bc07c362d339d0d0bc38c1`. All 7 public theorems matched their queries by name. The whole-word scan found zero occurrences of `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`.

Verbatim source headers through the result type, with surrounding binders and definitions. Proof bodies and documentation are omitted.

```lean
import AbcImproved.Slope

noncomputable section

open Real NumberField UniqueFactorizationMonoid Abc Abc.SlopeOne

namespace S1Rational

def depth (n : ℕ) := (2874 * (n + 2) + 511) / 512 - 3

def exponent (n : ℕ) := min (23 * n / 2 + 82) (91 * n / 8 + 84)

def factor (l : ℕ) := 101 * 211815584 * 4000 * 8192 * (l + 18) * (l + 3)

theorem factor_le (n : ℕ) :
    factor (depth n) ≤ 50 * 2 ^ (exponent n - 2 * depth n)

theorem power_le (n : ℕ) :
    (depth n + 18) * (2 * 2 ^ depth n + 7) *
      (211815584 * (25 * (160 * (8192 * (depth n + 3))) * (2 ^ depth n + 1))) ≤
        2 ^ exponent n

theorem threshold (n : ℕ) : (formBounds (depth n)).threshold ℚ ≤ 2 ^ 2 ^ exponent n

theorem rational_height (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ exponent t

theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ exponent n

theorem abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ exponent n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

theorem strict (n : ℕ) :
    Real.exp ((2 ^ 2 ^ exponent n : ℕ) : ℝ) <
      Real.exp ((2 ^ 2 ^ (23 * n / 2 + 84) : ℕ) : ℝ)

end S1Rational
```

Queries in source order and exact compiler output follow.

```lean
#print axioms factor_le
#print axioms power_le
#print axioms threshold
#print axioms rational_height
#print axioms log_le_of_add_eq
#print axioms abc_explicit
#print axioms strict
```


```
'S1Rational.factor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'S1Rational.power_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'S1Rational.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'S1Rational.rational_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'S1Rational.log_le_of_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'S1Rational.abc_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'S1Rational.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Dependency evidence

An auxiliary Lean traversal followed used constants in declaration values via `info.value? true` and `getUsedConstants`, marking the first predecessor of each name. The counts include transitive dependencies. Each path witnesses reachability, and “absent” concerns the exact queried name in this traversal only. The two modules were loaded separately.

```
InternalEngine.integer_height: 109929
[InternalEngine.integer_height, InternalEngine.sUnit_height, InternalEngine.osculating_of_budget, InternalEngine.short_vector, LogTangent.hasBoundedHeightRelation_or_hasShortFamily_of_parameters, LogTangent.LargeMinimaBasis.hasBoundedHeightRelation, WittVanishing.Atlas.hasBoundedHeightRelation, WittVanishing.Atlas.exists_vanishingChain, WittVanishing.Gluing.hasVanishingChain, WittVanishing.Gluing.hasVanishing, WittVanishing.InVanishingRange.exists_hasVanishing, WittVanishing.InVanishingRange.exists_heightScales, DigitHeight.exists_heightScales, AdelicModel.nonempty, Gaussian.LocalLogVolumeFamily.nonempty, Gaussian.RankFamily.exists_isGeneralizedLimit_weightedLoss_le, Gaussian.RankFamily.frequently_le_slack, Gaussian.RankFamily.frequently_weightedLoss_le, Tensor.exists_obeysLiouville, Tensor.Functional.IsMinimal.obeysLiouville, Tensor.GeodesicFunctional.isLong_adelicLogBounds, Tensor.rel_of_forall_lt]
[InternalEngine.integer_height, InternalEngine.sUnit_height, InternalEngine.osculating_of_budget, InternalEngine.short_vector, LogTangent.hasBoundedHeightRelation_or_hasShortFamily_of_parameters, LogTangent.LargeMinimaBasis.hasBoundedHeightRelation, WittVanishing.Atlas.hasBoundedHeightRelation, WittVanishing.Atlas.exists_vanishingChain, WittVanishing.Gluing.hasVanishingChain, WittVanishing.Gluing.hasVanishing, WittVanishing.InVanishingRange.exists_hasVanishing, WittVanishing.InVanishingRange.exists_heightScales, DigitHeight.exists_heightScales, AdelicModel.nonempty, Gaussian.LocalLogVolumeFamily.nonempty, Gaussian.RankFamily.exists_isGeneralizedLimit_weightedLoss_le, Gaussian.RankFamily.frequently_le_slack, Gaussian.RankFamily.frequently_weightedLoss_le, Tensor.exists_obeysLiouville, PlaneNet.hasNonTreeFunctional, PlaneNet.exists_not_reducesVertices, PlaneNet.not_reducesVertices_twice, PlaneNet.not_near_add_quarter]
[InternalEngine.integer_height, InternalEngine.sUnit_height, InternalEngine.osculating_of_budget, InternalEngine.short_vector, LogTangent.hasBoundedHeightRelation_or_hasShortFamily_of_parameters, LogTangent.LargeMinimaBasis.hasBoundedHeightRelation, WittVanishing.Atlas.hasBoundedHeightRelation, WittVanishing.Atlas.exists_vanishingChain, WittVanishing.Gluing.hasVanishingChain, WittVanishing.Gluing.hasVanishing, WittVanishing.InVanishingRange.exists_hasVanishing, WittVanishing.hasVanishing_of_smallInterpolants, WittVanishing.PolynomialSystem.ScaledSolution.hasVanishingChain, WittVanishing.PolynomialSystem.ScaledSolution.eventually_exists_solutionWithDuality, WittVanishing.JetScales.eventually_jetDuality, WittVanishing.JetScales.exists_corner_eventually_jetDuality, DigitHeight.HeightScales.eventually_hasStandardDigit, DigitHeight.HeightScales.DigitUniformTuple.reducesWithNoise_point, FiltrationCone.HasFullNorm.reduce_digitPoint, FiltrationCone.HasFullNorm.lifts_of_cut, FiltrationCone.HasFullNorm.lifts_and_coneAdd_info_eq, FiltrationCone.HasFullNorm.inner_digitPoint_info]
absent Abc.abc_inequality_slope_one
absent ManyTermAbc.logHeight_le_of_sum_eq_zero
absent Abc.sharp_rat
[InternalEngine.integer_height, InternalEngine.sUnit_height, InternalEngine.osculating_of_budget, InternalEngine.short_vector, LogTangent.hasBoundedHeightRelation_or_hasShortFamily_of_parameters, LogTangent.LargeMinimaBasis.hasBoundedHeightRelation, LogTangent.hasIntegralPolynomial_tangentAtlas, LogTangent.ShortTangentParameters.exists_isAuxiliary, WittJet.exists_isAuxiliary]
[InternalEngine.integer_height, InternalEngine.sUnit_height, InternalEngine.osculating_of_budget, InternalEngine.short_vector, LogTangent.hasBoundedHeightRelation_or_hasShortFamily_of_parameters, LogTangent.LargeMinimaBasis.hasBoundedHeightRelation, WittVanishing.Atlas.hasBoundedHeightRelation, WittVanishing.Atlas.exists_vanishingChain]
```


```
S1Rational.abc_explicit: 107567
[S1Rational.abc_explicit, S1Rational.log_le_of_add_eq, S1Rational.rational_height, Abc.SlopeOne.excess, Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add, Abc.FormBounds.mul_absLogHeight₁_lt, WittVanishing.Atlas.affineAbsLogHeight_lt, WittVanishing.Atlas.exists_vanishingChain, WittVanishing.Gluing.hasVanishingChain, WittVanishing.Gluing.hasVanishing, WittVanishing.InVanishingRange.exists_hasVanishing, WittVanishing.InVanishingRange.exists_heightScales, DigitHeight.exists_heightScales, AdelicModel.nonempty, Gaussian.LocalLogVolumeFamily.nonempty, Gaussian.RankFamily.exists_isGeneralizedLimit_weightedLoss_le, Gaussian.RankFamily.frequently_le_slack, Gaussian.RankFamily.frequently_weightedLoss_le, Tensor.exists_obeysLiouville, Tensor.Functional.IsMinimal.obeysLiouville, Tensor.GeodesicFunctional.isLong_adelicLogBounds, Tensor.rel_of_forall_lt]
[S1Rational.abc_explicit, S1Rational.log_le_of_add_eq, S1Rational.rational_height, Abc.SlopeOne.excess, Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add, Abc.FormBounds.mul_absLogHeight₁_lt, WittVanishing.Atlas.affineAbsLogHeight_lt, WittVanishing.Atlas.exists_vanishingChain, WittVanishing.Gluing.hasVanishingChain, WittVanishing.Gluing.hasVanishing, WittVanishing.InVanishingRange.exists_hasVanishing, WittVanishing.InVanishingRange.exists_heightScales, DigitHeight.exists_heightScales, AdelicModel.nonempty, Gaussian.LocalLogVolumeFamily.nonempty, Gaussian.RankFamily.exists_isGeneralizedLimit_weightedLoss_le, Gaussian.RankFamily.frequently_le_slack, Gaussian.RankFamily.frequently_weightedLoss_le, Tensor.exists_obeysLiouville, PlaneNet.hasNonTreeFunctional, PlaneNet.exists_not_reducesVertices, PlaneNet.not_reducesVertices_twice, PlaneNet.not_near_add_quarter]
[S1Rational.abc_explicit, S1Rational.log_le_of_add_eq, S1Rational.rational_height, Abc.SlopeOne.excess, Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add, Abc.FormBounds.mul_absLogHeight₁_lt, WittVanishing.Atlas.affineAbsLogHeight_lt, WittVanishing.Atlas.exists_vanishingChain, WittVanishing.Gluing.hasVanishingChain, WittVanishing.Gluing.hasVanishing, WittVanishing.InVanishingRange.exists_hasVanishing, WittVanishing.hasVanishing_of_smallInterpolants, WittVanishing.PolynomialSystem.ScaledSolution.hasVanishingChain, WittVanishing.PolynomialSystem.ScaledSolution.eventually_exists_solutionWithDuality, WittVanishing.JetScales.eventually_jetDuality, WittVanishing.JetScales.exists_corner_eventually_jetDuality, DigitHeight.HeightScales.eventually_hasStandardDigit, DigitHeight.HeightScales.DigitUniformTuple.reducesWithNoise_point, FiltrationCone.HasFullNorm.reduce_digitPoint, FiltrationCone.HasFullNorm.lifts_of_cut, FiltrationCone.HasFullNorm.lifts_and_coneAdd_info_eq, FiltrationCone.HasFullNorm.inner_digitPoint_info]
absent Abc.abc_inequality_slope_one
absent ManyTermAbc.logHeight_le_of_sum_eq_zero
absent Abc.sharp_rat
[S1Rational.abc_explicit, S1Rational.log_le_of_add_eq, S1Rational.rational_height, Abc.SlopeOne.excess, Abc.SlopeOne.exists_imitatesDifferential, Abc.auxiliary2868, Abc.exists_aux, WittJet.exists_isAuxiliary]
[S1Rational.abc_explicit, S1Rational.log_le_of_add_eq, S1Rational.rational_height, Abc.SlopeOne.excess, Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add, Abc.FormBounds.mul_absLogHeight₁_lt, WittVanishing.Atlas.affineAbsLogHeight_lt, WittVanishing.Atlas.exists_vanishingChain]
```


## SOP-27 and scope
T1 replaces upstream b=5k+10 at L=0 by 5(log₂ k floored +1)+11. For H≤k and 3r≤k, J=100kr(rb+5)≤2000k⁴ gives 3r(k+J)≤2001k⁵≤2^b, paying both tails. T2 separates arity from accuracy. The singleton alternative forces a short vector and maximality gives the sum hyperplane. Taking length max((h+N)/budget,1,E/B) in h≤CN+A length yields the summary bound. No finished abc premise or pairwise coprimality is needed.
T3 retains all three seed mechanisms traced above. Multiplying the power tuple by inverse coefficients gives m h(b)≤M+h(a⁻¹). This covers restricted Skolem zeros only. The Vojta method retains a large discriminant coefficient. T4 stops at the conditional obstruction above.
N0 pending priority review. N1 candidates are local improvements over abc-lean 6b1a33c and math0 cf04df1. No N2 claim. Target #199 follow-up as detailed in the summary.
