# LPI-355 · What improves, and where the improvement stops

The [Dec 23–25 survey](../portal_1337_dec25/SOLVED_CONJECTURES_DEC25_DELTA.md) of `1337isnot1337/solved-conjectures` gave us two useful ideas. We can use distance from uniformity to guarantee a better result, and we can make a second change where the first one stalled. We also found the exact stopping point for a separate routing problem.

**A larger guaranteed minimum.** Imagine assigning each person a different job. A table gives the weight of each person–job pairing. Multiply the weights in each complete assignment, then add over assignments. That sum is the permanent. Suppose the table is square, its weights are nonnegative and each row and column totals one. The uniform table gives the minimum permanent. Let $V$ be the sum of squared differences from uniform. Our bound multiplies that minimum by a factor that grows with $V$.

The [upstream proof](../portal_1337_dec25/T0_SOURCES/results/bapat-gurvits-stability/FORMALIZATION.md) kept a coefficient of at least $1/48$ as it removed one variable at a time and ended with $e^{V/50}$. The local proof keeps at least $1/38$ and ends with **$e^{V/40}$ for general positive semidefinite matrix tuples**. For diagonal tuples, each column can be compared separately, giving **$e^{V/39}$ for diagonal tuples and permanents**. For positive $V$, dividing by 39 gives a larger exponent than dividing by 48 or 50, and the exponential increases with its input. At uniformity the factors agree.

**A faster drop in overlap.** Slide a red and blue strip past a copy of itself. We want the largest red-on-blue overlap, over every slide, to fall. On the restricted 34-cell word in [PR #2929](https://github.com/1337isnot1337/solved-conjectures/pull/2929), the overlap at one of the worst shifts can drop only when two particular red cells change together. The upstream move pairs a change of size $t$ with one of size $t^3$. Their product starts at $t^4$. Our correction starts at $t^2$, so their product starts at **$t^3$**. For small positive $t$, that extra factor of $t$ in the old drop makes it much smaller. At the same $t=1/8192$, the new drop is **more than 12288 times** the old one. This comparison holds on the prescribed support. It leaves the general Erdős 36 problem open.

**Why the routing total is tight.** Give each of 32 states a number estimating its remaining cost to a goal. The goal gets zero. Along each allowed move, the estimate may fall by at most the move cost. The old estimates totalled $203/2$. Raising states with room to spare gave $106$, then **$217/2$**. From every state there is now a route to the goal that spends exactly its estimate. Any legal estimate must fit within the cost of that route. Sending one unit along each such route gives a matching upper bound, called a dual flow. This proves optimality even state by state.

**Other results.** If a prediction must always be low, it can cost more than an ordinary average even when the data are identical. The file bounds that extra error and a sharp bound for using a noisy measurement in a fitted rule. It bounds the contribution of the distant terms in a prime sequence, shows how a single sign flip makes hidden frequency components visible, and bounds how often the largest signed sum can be large. Finally, it separates the part of a marked measurement that ordinary measurements already explain and finds the best possible score in the resulting quadratic model.

## Exact statements and evidence

The Lean excerpts below reproduce declaration heads through the result type from [Unlocks1337.lean](Unlocks1337.lean). Namespace headings give the full names. Section variables and selected definitions are included where needed. The [verifier](verify_1337_unlocks.py) checks finite data and exact arithmetic. Lines in `text` blocks are copied from its stdout. The [supplement](#supplementary-lean-replay) checks concrete numbers separately. It is outside the original module and its theorem count.

### Stability · `BapatGurvitsStability`

Here `mixed` takes the coefficient of the product of all variables in the determinant of the matrix pencil. The sum of squared distances uses every matrix entry. Trace one and sum equal to the identity are both essential.

```lean
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def mixed {n : ℕ} (A : Fin n → Mat n) : ℂ :=
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i j k)
  M.det.coeff (∑ i : Fin n, Finsupp.single i 1)

noncomputable def varianceSum {n : ℕ} (A : Fin n → Mat n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖A i j k - (1 : Mat n) j k / (n : ℂ)‖ ^ 2

noncomputable def cc : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => 1 / 8
  | 3 => 537 / 10000
  | 4 => 419 / 10000
  | 5 => 374 / 10000
  | k + 6 => (20 * (k : ℝ) + 118) / (38 * (20 * k + 89))
```

```lean
theorem cc_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 38 ≤ cc n

theorem exponential_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 40) ≤ (mixed A).re

theorem exponential_diagonal39 (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 39) ≤ (mixed A).re

theorem permanent_bound39 (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 39) ≤
      A.permanent
```
```text
A budgets n=2..6 and polynomial ray n>=7: c>=1/38; PSD 1/40, permanent 1/39
```

<details>
<summary>How the two comparison constants enter</summary>

`cc_ge` controls the loss as variables are eliminated. The general comparison diagonalizes a weighted sum. The sharper comparison requires each input to be diagonal. In that case `column_pinsker` bounds the squared change in a column by its logarithmic cost. The positive definite estimates pass to singular inputs by a limit.

```lean
variable {n : ℕ}
```

```lean
theorem log_barrier {z : ℝ} (hz1 : -1 < z) : 3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z)

theorem column_pinsker (p d : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h1 : ∑ i, p i = 1) (h2 : ∑ i, p i * d i = 1) :
    ∑ i, (p i * d i - p i)^2 ≤ ∑ i, p i * (d i - 1 - Real.log (d i))

theorem compare_diag (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 38 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      40 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1))

theorem compare_diagonal39 (hn : 0 < n) (A : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1)
    (hoff : ∀ i j k, j ≠ k → A i j k = 0)
    (y ρ : Fin n → ℝ) (hy : ∀ i, 0 < y i) (hρ : ∀ j, 0 < ρ j)
    (hR : ∑ i, ((y i : ℝ) : ℂ) • A i = diagonal fun j => ((ρ j : ℝ) : ℂ)) {c : ℝ}
    (hc : 1 / 38 ≤ c) :
    ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 ≤
      39 * (∑ j, Real.log (ρ j) - ∑ i, Real.log (y i) +
        c * (∑ i, y i ^ 2 * ∑ j, ∑ k, ‖A i j k‖ ^ 2 / (ρ j * ρ k) - 1))

theorem permanent_bound (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 40) ≤
      A.permanent
```

</details>

### Restricted overlap · `Overlap355`

For a required peak drop $d$, let $e$ bound how much any point changes. Take $g,l,u,v,w,h$ to be mean inward changes in cells $6,30,15,18,19,28$, respectively, with indexing from zero. $A$ and $B$ integrate the aligned products for cell pairs $(15,18)$ and $(15,19)$. The contact rows in `verify_overlap` give the slope and pair terms. The pointwise box gives $A\ge e(u+v-e)$ by integrating the product of the two unused margins. Balance combines the rows for shifts 4 and 6. At shift $-10$ only the pair $(28,18)$ can help, so $d\le eh$.

```lean
theorem cubic (e d g l u v w h A B : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hg : 0 ≤ g) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (k10 : d ≤ e*h) (k46 : g+h+3*l+2*d ≤ B)
    (k12 : g-u+v-h+d ≤ e*(g+l)) (k8 : u-w-l+d ≤ 0)
    (k3 : w+h+A+d ≤ v)
    (hu : B ≤ e*u) (hw : B ≤ e*w) (hbox : e*(u+v-e) ≤ A) :
    (2 + 14*e + e^2)*d ≤ e^3
```

Thus the drop is at most $e^3/(2+14e+e^2)$ under these hypotheses. The construction reaches cubic order because the largest pointwise change is proportional to $t$ near zero. The best leading constant remains undetermined.

The verifier splits each cell of `1111101000010000001010001111111100` into thirds and sets `prof = orig + t*w + t*t*y`. The following signed rows come from `verify_overlap`. Unlisted cells stay fixed. Here `w` denotes the whole first direction, separate from the scalar mean in `cubic`.

| Cell | $w$ on thirds | $y$ on thirds |
|---|---|---|
| 4 | $(-1,-2,0)$ | $(-6,-6,-6)/100$ |
| 6 | $(0,0,0)$ | $(0,0,0)$ |
| 15 | $(1,2,0)$ | $(2,2,2)/100$ |
| 17 | $(0,0,0)$ | $(208,58,58)/100$ |
| 18 | $(0,0,-3)$ | $(-51,-51,-51)/100$ |
| 19 | $(2,0,1)$ | $(0,0,0)$ |
| 28 | $(0,0,0)$ | $(0,0,-150)/100$ |
| 30 | $(0,0,0)$ | $(-3,-3,-3)/100$ |

At shift $-10$ the last thirds of cells 18 and 28 contribute
$$
\frac{(3t+51t^2/100)(3t^2/2)}{3}
= \frac32 t^3+\frac{51}{200}t^4.
$$
The [upstream example](https://github.com/1337isnot1337/solved-conjectures/blob/96964779233da8d4304de5b910a1bb21a2cd504f/research/erdos-36-minimum-overlap/successive-moves.md) gives $t^4+3t^6$. Both drops are in native cell units before dividing by 17. The verifier solves for positive exchange weights yielding the complement, which reverses shifts and preserves the peak. Between adjacent third-grid knots the overlap is linear, so the signed knot check covers **all real shifts**.

```text
A 34-cell restricted real peak=7205759403790335949/900719925474099200, drop=2457651/900719925474099200, ratio drop=2457651/15312238733059686400
A 34-cell exchange ranks=33/33/99; full 203 knots; drop factor >12288
```

A separate rational interval check used the same `orig,w,y`. For every other knot, subtract its overlap polynomial from the one at $-10$. If the first nonzero coefficient is $c_j$, the test was $c_j>\sum_{i>j}|c_i|(1/8192)^{i-j}$. All passed. Solve the distance equations for $-w$ and $-y$ separately, using the first available pivot in each column and setting free corrections to zero. This gave coefficients $r,s$ with $|r|/8192+|s|/8192^2<1/51$ at each distance. Adding these corrections to the uniform reserve preserves positivity, since the weight at each distance is $1/51+tr+t^2s$. Both directions balance and point inward, so the endpoint box check suffices throughout $0<t\le1/8192$. The interval check extends the single parameter tested by the supplied verifier.

### Routing and prediction · `Fiber355`

The [asymmetric graph](../../../repos/quotient-lp-bounds/studies/expedition-farkas-peeling/tropical_quotient_sheaf_bridge.py) comes from Foundation-0. The starting value is the pointwise maximum of the two coordinate orders. Lock states already connected to the goal by edges with equality. Raising every other state by the smallest unused margin on an edge into the locked set preserves every constraint. The two increases affect nine and then five states, each by a half. The goal is $(0,0,0)$. An independent all-pairs shortest-path calculation reproduced every final estimate.

For any feasible estimate $f$, summing the edge inequalities against the nonnegative flow $y$ yields
$$
\sum_s f(s)=\sum_{(s,t)}y_{st}(f(s)-f(t))
\le\sum_{(s,t)}y_{st}c_{st}=217/2.
$$
Flow conservation and the goal value give the equality on the left. The final estimates attain the right side because the flow uses only edges with equality. This is the full asymmetric graph optimum. The original `lossGap` concerns a **different objective**, squared error with caps.

```text
A quotient 203/2 -> 106 -> 217/2, tight dual; 9-state residual MSE=5/36 vs 5/81
```

On the states whose estimates rose, the residual takes just the two endpoints of its range. Predicting its mean minimizes unconstrained squared error. A constant that never overestimates must use at most the lower endpoint, so the squared bias is unavoidable. `oneSided` is tight here.

```lean
theorem oneSided {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (m l u : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hx : ∑ i ∈ s, p i * x i = m)
    (h : ∀ i ∈ s, l ≤ x i ∧ x i ≤ u) (hu : m < u) :
    let V := ∑ i ∈ s, p i * (x i - m)^2
    V + (V / (u-m))^2 ≤ ∑ i ∈ s, p i * (x i - l)^2

theorem lossGap {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (cost y : E → ℝ) (mass mean var cap h r z : V → ℝ)
    (flow : ∀ f : V → ℝ, (∑ i, mass i * r i * f i) =
      (∑ e, y e * (f (src e) - f (dst e))) + ∑ i, z i * f i) :
    (∑ i, mass i * (var i + (mean i - h i)^2)) -
      ((∑ i, mass i * (var i + 2*r i*mean i - (r i)^2)) -
        2*((∑ e, y e * cost e) + ∑ i, z i * cap i)) =
      (∑ i, mass i * (mean i - h i - r i)^2) +
        2*((∑ e, y e * (cost e - (h (src e) - h (dst e)))) +
          ∑ i, z i * (cap i - h i))
```

<details>
<summary>Fitted-rule loss and the sharp capped expectation</summary>

The cross term `C` uses the negative signal–error convention. `plugInLoss` separates the cost of perturbing it from a fixed multiplier. `cappedTax` bounds the remaining term for a centered error with an upper cap under the variance or zero-price condition. `attained` supplies the two-point equality law. For the tested variance schedule, the sharper estimate guarantees the target after two independent samples. Using the worst possible denominator alone needs three. This is a model guarantee.

```lean
def tax (D x : ℝ) := (x / (D - 2*x))^2

def price (D a b : ℝ) :=
  D * (D*(D+2*a) - 4*a*(D-2*b)) / ((D+2*a)^3*(D-2*b)^2)

def slope (D a b : ℝ) := -2*a*D/(D+2*a)^3 + 2*a*price D a b

def budget (D a b : ℝ) := a*b*(D^2+4*a*b)/((D-2*b)^2*(D+2*a)^2)
```

```lean
theorem plugInLoss (A B C x : ℝ) (D : ℝ) (he : D = A+B-2*C)
    (hd : 0 < D) (hx : 0 < D-2*x) :
    let R := fun g : ℝ => A - 2*(A-C)*g + D*g^2
    R ((A-(C+x))/(D-2*x)) - R ((A-C)/D) =
      (A-B)^2 / D * tax D x

theorem majorant (D a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 2*b < D) (hx : x ≤ b) (hc : 4*a*(D-2*b) ≤ D*(D+2*a)) :
    tax D x ≤ budget D a b + slope D a b * x + price D a b * (x^2 - a*b)

theorem cappedTax {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (D a b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (h0 : ∑ i ∈ s, p i * x i = 0) (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 2*b < D) (hx : ∀ i ∈ s, x i ≤ b) (hc : 4*a*(D-2*b) ≤ D*(D+2*a))
    (hv : (∑ i ∈ s, p i * (x i)^2) ≤ a*b ∨ D*(D+2*a) = 4*a*(D-2*b)) :
    (∑ i ∈ s, p i * tax D (x i)) ≤ budget D a b

theorem attained (D a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hD : 2*b < D) :
    a/(a+b)*tax D b + b/(a+b)*tax D (-a) = budget D a b
```
```text
C capped tax v=1/24: sharp=245/107648 < 1/400 < 1/384; iid guarantee n=2 vs 3
```

</details>

### Prime tails and sign changes · `Spectral1337`

Completing squares and cancelling consecutive boundary terms bounds a whole prime tail. Flipping the origin changes how a sum probes a matrix while preserving the eigenvalues under sign conjugation. For a real sign character, the switched probe has nonzero overlap under the size condition below. The prime estimate leaves only a boundary penalty to pay on a finite initial segment. `verify_b` bounds its smallest eigenvalue using reciprocal pivots and a fourth moment. In the Jacobi problem, keeping the fourth moment distinguishes endpoint counts that the second moment leaves ambiguous. These numerical enclosures, cyclic probes and Boolean counts are separate computations. The module proves the following tail and switching statements.

```lean
theorem prime_step (a p q : ℕ) (ha : a.Prime) (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 < a) (hap : a < p) (hpq : p < q) (x y : ℝ) :
    (7 + (p : ℝ)) * x^2 ≤ ((q : ℝ) * x - a * y)^2 + a * y^2

theorem prime_tail (p : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (h3 : 3 < p 0)
    (hinc : StrictMono p) (x : ℕ → ℝ) (m : ℕ) :
    7 * (∑ i ∈ range m, (x (i+1))^2) + (p m : ℝ) * (x m)^2 ≤
      (p 0 : ℝ) * (x 0)^2 +
      ∑ i ∈ range m, ((p (i+2) : ℝ) * x (i+1) - p i * x i)^2
```

```lean
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def signAtOrigin (x : G) : ℝ := 1 - if x = 0 then 2 else 0
```

```lean
theorem switch_moment (f : G → ℝ) :
    (∑ i, ∑ j, signAtOrigin i * (signAtOrigin j * f (i+j))) =
      ((Fintype.card G : ℝ) - 4) * (∑ i, f i) + 4 * f 0

theorem switch_main (f χ : G → ℝ) (h0 : χ 0 = 1)
    (hc : ∀ x y, χ (x+y) = χ x * χ y) (hs : ∀ i, χ i * χ i = 1)
    (hn : 2 < Fintype.card G) :
    (∑ i, signAtOrigin i * χ i) ≠ 0 ∧
    ∀ i, ∑ j, (signAtOrigin i * f (i+j) * signAtOrigin j) * (signAtOrigin j * χ j) =
      (∑ j, f j * χ j) * (signAtOrigin i * χ i)
```

### Signed sums · `WalshPeak.Exchange` and `WalshPeak`

The trace adds contributions from every direction. A largest coefficient only counts the biggest one. The trace exchange proof writes the slack as a sum of squared matrix entries. Counting how many coefficients cross a level then gives bounds for the maximum. For the unnormalized convolution with independent uniform signs, `verify_c` combines the two parity classes to obtain the following exact tail. The supplementary Lean calculation checks the conversion of those counts to a probability. The combinatorial enumeration is separate from the general moment theorems.

```text
C W64 Pr(peak>=22)=15852649790246719/36028797018963968
```

<details>
<summary>WalshPeak.Exchange · exact remainder and finite moment bound</summary>

```lean
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X Y D : Matrix ι ι ℚ}

def t (X Y D : Matrix ι ι ℚ) (k j : ℕ) : ℚ :=
  trace (D * X^j * D * Y^(2*k-j))

def V (X Y D : Matrix ι ι ℚ) (k r : ℕ) : Matrix ι ι ℚ :=
  X^r * D * Y^(k-r)

def gap (A B : Matrix ι ι ℚ) : ℚ := trace ((A-B)ᵀ * (A-B))

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
```

```lean
theorem sumSquares (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D) (k : ℕ) :
    (2*(k:ℚ)+1) * (t X Y D k 0 + t X Y D k (2*k)) -
       2 * (∑ j ∈ range (2*k+1), t X Y D k j) =
    ∑ r ∈ range k, (gap (V X Y D k r) (V X Y D k (r+1)) +
      2 * ((r:ℚ)+1) * (k-r-1:ℚ) * gap (V X Y D k r) (V X Y D k (r+2)))

theorem traceExchange (hX : Xᵀ = X) (hY : Yᵀ = Y) (hD : Dᵀ = D) (k : ℕ) :
    2 * (∑ j ∈ range (2*k+1), t X Y D k j) ≤
      (2*(k:ℚ)+1) * (t X Y D k 0 + t X Y D k (2*k))

theorem finiteMomentBound (R : Ω → Matrix ι ι ℚ) (D : Γ → Ω → Matrix ι ι ℚ)
    (flip : Γ → Equiv.Perm Ω) (v : ℚ) (hv : 0 ≤ v)
    (hd : ∀ i w, (D i w)ᵀ = D i w) (hr : ∀ w, ∑ i, D i w = R w)
    (hflip : ∀ i w, D i (flip i w) = -D i w)
    (hstep : ∀ i w, R w - R (flip i w) = D i w + D i w)
    (hsq : ∀ w, ∑ i, D i w * D i w = v • (1 : Matrix ι ι ℚ)) (k : ℕ) :
    ∑ w, trace (R w ^ (2*k)) ≤
      (∏ j ∈ range k, (2*(j:ℚ)+1)*v) * (Fintype.card Ω * Fintype.card ι : ℚ)
```

</details>

<details>
<summary>WalshPeak · level counts, operator bound and plane obstruction</summary>

```lean
def hits {ι : Type*} (I : Finset ι) (s : ι → ℕ) (j : ℕ) : ℕ :=
  (I.filter fun i => j < s i).card

def pair (a n : ℕ) : ℚ :=
  ((a : ℚ) - n) * ((a : ℚ) + 1 - n) / (a * ((a : ℚ) + 1))

def upper (a L n : ℕ) : ℚ :=
  1 + (n - 1 : ℚ) * pair a n * ((L : ℚ) - n) / L

def lower (a b n : ℕ) : ℚ := 1 - pair a n * pair b n

variable {ι Ω : Type*}

def transform (I : Finset ι) (H : ι → ι → ℚ) (x : ι → ℚ) (i : ι) : ℚ :=
  ∑ j ∈ I, H i j * x j
```

```lean
lemma upper_valid {a L n : ℕ} (ha : 0 < a) (hL : 0 < L) (hn : n ≤ L) :
    (if 0 < n then (1 : ℚ) else 0) ≤ upper a L n

lemma lower_valid {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    lower a b n ≤ (if 0 < n then (1 : ℚ) else 0)

theorem parseval [DecidableEq ι] (I : Finset ι) (H : ι → ι → ℚ) (N : ℚ)
    (hh : ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ I, H i j * H i k = if j = k then N else 0)
    (x : ι → ℚ) : ∑ i ∈ I, (transform I H x i) ^ 2 = N * ∑ i ∈ I, x i ^ 2

theorem peakMoment (S : Finset Ω) (I : Finset ι) (s : Ω → ι → ℕ) (f : ℕ → ℚ)
    (hf : f 0 = 0) (hm : Monotone f) (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d)
    (a L : ℕ → ℕ) (ha : ∀ j ∈ range d, 0 < a j) (hL : ∀ j ∈ range d, 0 < L j)
    (hcap : ∀ j ∈ range d, ∀ w ∈ S, hits I (s w) j ≤ L j) :
    ∑ w ∈ S, f (I.sup (s w)) ≤
      ∑ j ∈ range d, (f (j + 1) - f j) *
        ∑ w ∈ S, upper (a j) (L j) (hits I (s w) j)

theorem operatorMoment [DecidableEq ι] (S : Finset Ω) (I : Finset ι) (H : ι → ι → ℚ)
    (N : ℚ) (hN : 0 < N)
    (hh : ∀ j ∈ I, ∀ l ∈ I, ∑ i ∈ I, H i j * H i l = if j = l then N else 0)
    (x y lam : Ω → ι → ℚ)
    (hdiag : ∀ w ∈ S, ∀ i ∈ I, transform I H (y w) i = lam w i * transform I H (x w) i)
    (s : Ω → ι → ℕ) (v : ℕ → ℚ) (h0 : v 0 = 0) (hm : Monotone v)
    (hv : ∀ w ∈ S, ∀ i ∈ I, lam w i ^ 2 ≤ v (s w i))
    (d : ℕ) (hd : ∀ w ∈ S, I.sup (s w) ≤ d)
    (a L : ℕ → ℕ) (ha : ∀ j ∈ range d, 0 < a j) (hL : ∀ j ∈ range d, 0 < L j)
    (hcap : ∀ j ∈ range d, ∀ w ∈ S, hits I (s w) j ≤ L j)
    (k : ℕ) (hk : k ≠ 0) :
    ∑ w ∈ S, ((∑ i ∈ I, y w i ^ 2) / (∑ i ∈ I, x w i ^ 2)) ^ k ≤
      ∑ j ∈ range d, (v (j + 1) ^ k - v j ^ k) *
        ∑ w ∈ S, upper (a j) (L j) (hits I (s w) j)

theorem planeObstruction (I : Finset ι) (u z : ι → ℚ) (N : ℚ) (hN : 0 ≤ N)
    (hsize : (I.card : ℚ) = N)
    (hn : ∑ i ∈ I, u i ^ 2 = 4 * N) (ho : ∑ i ∈ I, u i * z i = 0)
    (hz : ∀ i ∈ I, z i ^ 2 = 1)
    (hp : (∀ i ∈ I, u i ^ 2 = 0 ∨ u i ^ 2 = 16) ∨ (∀ i ∈ I, u i ^ 2 = 4)) :
    (∑ i ∈ I, u i) ≤ 4 * N / 3 ∨ (∑ i ∈ I, z i) ≤ N / 3
```

</details>

### A marked measurement · `Mark13`

The same linear combination of ordinary columns represents the marked column against **every positive ordinary degree**. Subtracting it leaves a residual whose norm and response enter a quadratic score. The gap is a sum of squares, and both squares vanish at the exhibited pair. This settles the displayed score for the single mark. The larger fixed list and the Boolean repair tests in `verify_d` are finite checks. No analytic limit follows from this score.

```text
D Gram std+mk1(1,3) s=4426027/619934515200 r/t=-41/7372800 max=128987643609263/132052724446327
```

```lean
def score (t z : ℝ) : ℝ :=
  19/27 + 991*t/3240 - 1864813*t^2/21772800 -
    2*41*t*z/7372800 - 4426027*z^2/619934515200
```

```lean
theorem score_gap (t z : ℝ) :
    128987643609263/132052724446327 - score t z =
      4426027/619934515200 * (z + 3447444*t/4426027)^2 +
      132052724446327/1541872010649600 *
        (t - 235801722616320/132052724446327)^2

theorem score_max :
    (∀ t z : ℝ, score t z ≤ 128987643609263/132052724446327) ∧
    score (235801722616320/132052724446327) (-183666578135040/132052724446327) =
      128987643609263/132052724446327 ∧
    (4061265542324/4157771773255 : ℝ) < 128987643609263/132052724446327
```

<details>
<summary>Mark13 · column identity, response and integrals</summary>

```lean
def A (x : ℝ) : ℝ := (x + 2) / (2 * (x + 1))
def B (x : ℝ) : ℝ :=
  1/24 - 1/(12*(x+1)) - 1/(8*(x+1)*(x+3))
def response (t x : ℝ) : ℝ := (1-t)*A x - t*B x
def D (x y : ℝ) : ℝ := 1/12 + A x * A y + x*y/(6*(x+(y-1)))
def mixed (x : ℝ) : ℝ :=
  -53/53760 - 57/(5120*(x+1)) + 1/(48*(x+3)) +
    1/(128*(x+4)) - 1/(128*(x+5)) - 1/(960*(x+6))
def projection (f : ℝ → ℝ) : ℝ :=
  -f 1/48 + f 2/32 - f 4/96 - 3*f 5/1280 + f 6/640 + f 7/6720
```

```lean
theorem all_rows (x : ℝ) (hx : 0 < x) : mixed x = projection (D x)

theorem ordinary_rows (t x : ℝ) (hx : 0 < x) :
    response t x = (4/3-349*t/360)*D x 1 + (181*t/4320-4/9)*D x 2 +
      t/32*D x 4

theorem norm_residual :
    529/25804800 - projection mixed = 4426027/619934515200

theorem response_residual (t : ℝ) :
    (1-t)*(-11/7680) - t*(31/114688) - projection (response t) =
      -41*t/7372800
```

```lean
def first (a : ℝ) := ∫ v in 0..a, v^3 * (a-v)
def second (a : ℝ) := ∫ v in 0..a, v^4 * (a-v)
def shift (a : ℝ) := second a / 2 - ∫ z in 0..a, first z
```

```lean
theorem first_eval (a : ℝ) : first a = a^5/20

theorem second_eval (a : ℝ) : second a = a^6/30

theorem shift_eval (a : ℝ) : shift a = a^6/120

theorem constant_integral : shift (1/2) - first (1/2) = -11/7680

theorem hat_integral :
    (∫ x in (0:ℝ)..1, (1-x)*((x-1)*first (1/2)+shift (1/2))) +
    (∫ x in (0:ℝ)..1/2, (1-x)*(x^3*((1/2-x)/2+(1/2-x)^2/2)
      + first (1/2-x) - shift (1/2-x))) = 31/114688
```

</details>

## SOP-27 Why-Peel

| Test | What changes when we test the explanation? | Where the evidence stops |
|---|---|---|
| **T1 · Implementation and selection** | The earlier timeout interrupted verification. Recompile in isolation, run with Python optimizations and warnings as errors, then reconstruct shortest paths independently. The same answers survive. | These examples were selected because exact checks were available. Their frequency says little about arbitrary problems. |
| **T2 · Representation** | In the matrix proof, retaining column information reduces the comparison cost. In the word, splitting cells into thirds lets the two changing regions line up. In routing, the maximum of projected estimates loses available increases on the full graph. | Row sums alone allow a zero permanent. A single fixed direction misses the stubborn contact. A projected estimate can be feasible and still leave slack. |
| **T3 · Reverse the bound** | A legal move gives a lower bound on the possible drop. Combining contact inequalities gives an upper bound. For routes, sum edge inequalities against flow. For prediction, place all probability on the endpoints. For the marked score, make both squares vanish. | The first pair matches in order. The last three comparisons attain equality in their stated models. Sign conjugation changes the probe but cannot move an eigenvalue. |
| **T4 · Exact limit** | A larger routing total violates the flow bound. A better order of local descent contradicts `cubic` for the same contacts and box. A larger marked score would make a sum of squares negative. | Optimal exponential constants, a sharp cubic coefficient, unrestricted overlap and optimality across other mark lists remain open here. |

## Law 4 · Attribution and scope

**N0** covers inherited results, standard methods and replays. **N1 candidate** identifies a local difference against a pinned baseline. These labels make no claim of worldwide priority. The [source survey](../portal_1337_dec25/WEAVER_1337_DEC25_BRAID.md) records the related projects. The Lean header retains the upstream MIT notice.

| Topic | N0 input and owner | LPI-355 contribution and status |
|---|---|---|
| Stability | `1337isnot1337/solved-conjectures` at `e0a95d728c13`, [PR #2800](https://github.com/1337isnot1337/solved-conjectures/pull/2800). The formalization credits FarzanAhmedHossain with Claude Opus 5.6. The induction, mixed theorem and permanent reduction are inherited. | **N1 candidate** for the revised induction budgets, general comparison, singular limit with the improved bound, and stronger diagonal comparison. Toolchain compatibility is N0. |
| Overlap | [PR #2929 at the recorded revision](../portal_1337_dec25/PR2929_PR2924_DELTA.md) supplies the word, support, successive tests and quartic example. | **N1 candidate** for the new second direction, positive complementary exchange, cubic drop and conditional upper certificate. |
| Routing and loss | Foundation-0 supplies the asymmetric graph, projected baseline and flow methodology. The [earlier fiber study](../fiber_unidentifiability/FIBER_UNIDENTIFIABILITY_WHY_PEEL.md) supplies the observation model. Neither originated in PR #2929. | **N1 candidate** for closing that instance with successive increases and identifying the attaining residual law. The flow inequality, variance decomposition and completing squares are N0. |
| Capped estimation | The upstream Erdős 901 work motivates a capped moment comparison. The local fitted-rule loss comes from the fiber study. | **N1 candidate** for the explicit majorant, equality law and improved sample guarantee in this model. |
| Spectra and Walsh sums | Upstream `Green12Spectral`, `SwitchingMainEigenvalues` and `RandomCayleyIndependence` supply fourth-moment, switching and trace methods. Orthogonality is N0. | **N1 candidates** for the prime boundary estimate, common sign probe, explicit square remainder and finite peak calculation. The Jacobi enclosure and Boolean tables are verifier results. |
| Marked score | The [local detector study](../../strike_b_zeta_delsarte/SOP27_WHY_PEEL_RIEMANNZETA_RECORD.md) supplies the model. Projection and elimination are N0. Upstream `QuadraticTriplicate` supplies context for separate Boolean tests. | **N1 candidate** for the all-degree column identity and attained single-mark score. The larger Gram comparison checks fixed finite lists. The Boolean tests do not extend the triplicate theorem. |

## Recommended destinations

* **[Foundation-0/quotient-lp-bounds](https://github.com/Foundation-0/quotient-lp-bounds)** · Add the asymmetric case beside `studies/expedition-farkas-peeling/tropical_quotient_sheaf_bridge.py`. Export edge costs, both estimates and the terminal flow for `verify_independent.py`. Preserve the distinct symmetric benchmark. Document `lossGap` separately as a squared-loss identity.
* **[Foundation-0/math0](https://github.com/Foundation-0/math0)** · Stage the stability changes under `lean/Math0/Frontier/` with a focused study in `studies/`. Keep the MIT notice, source revision and contributor credit. Review the overlap example with its support and exact verifier as a separate partial result. Split the spectral, prediction and marked-score results into independent review units.
* **[1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures)** · **Share after PI sign-off.** Offer a focused stability diff against `lean/Conjectures/BapatGurvitsStability/` and its main file, then a separate note for `research/erdos-36-minimum-overlap/successive-moves.md` with the exact witness. Keep Foundation-0’s routing instance local. No upstream message, push or PR was made.

## Verification boundary

The original module was built with warnings as errors using the toolchain and Mathlib revision from `repos/math0/lean`. Every named theorem and lemma was queried with `#print axioms`, including private helpers in a source copy with the queries appended. An import-based pass checked the transitive dependencies of **every** module declaration. The receipt records the counts, tool versions and digests.

Each quoted stdout line is byte-identical to the corresponding line in every run. The routing total and the word-specific drop are absent as literal statements in the original Lean module. In particular, `Overlap355.cubic` gives an upper bound conditional on the rows, and `Fiber355.lossGap` does not certify the routing total. The supplement checks those finite data directly. Historical constants come from the cited upstream record. Definitions and hypotheses remain visible in the Lean excerpts even when the verifier does not print them.

## Supplementary Lean replay

<details>
<summary>Independent checks on the exported data · save this block as Supplement.lean beside the compiled module</summary>

The state index follows `product(range(4), range(4), range(2))`. Each edge lists source, destination, doubled cost and flow. Estimates use doubled units too. `red` lists the fine heights multiplied by `scale`. The two correlation orders cover both signs of the lag. The checks use the arrays from `verify_quotient` and `verify_overlap`. Python constructs the legal moves and exchange weights. Lean checks feasibility, conservation, totals and the peak on the supplied arrays. The remaining equalities check arithmetic only. The two Walsh summands are the verifier’s parity counts at thresholds 22 and 24.

Run `lean -DwarningAsError=true Supplement.lean` with the same `LEAN_PATH` as the module audit.

```lean
import Unlocks1337
namespace Supplement
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def base : List Nat :=
  [0, 2, 3, 4, 6, 6, 9, 8, 2, 4, 3, 5,
   6, 6, 9, 8, 4, 6, 5, 7, 6, 8, 9, 9,
   6, 8, 7, 9, 8, 10, 9, 11]
def H : List Nat :=
  [0, 2, 5, 4, 8, 6, 10, 8, 2, 4, 3, 5,
   8, 7, 11, 9, 4, 6, 5, 7, 6, 8, 11, 10,
   6, 8, 7, 9, 8, 10, 9, 11]
def edges : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 0), (0, 8, 2, 0), (1, 0, 2, 7), (1, 3, 2, 0),
   (2, 3, 2, 0), (2, 10, 2, 3), (3, 2, 2, 0), (3, 1, 2, 6),
   (3, 5, 2, 0), (4, 5, 2, 2), (4, 12, 2, 0), (5, 4, 2, 0),
   (5, 3, 2, 5), (5, 7, 2, 0), (6, 7, 2, 1), (6, 14, 2, 0),
   (7, 6, 2, 0), (7, 5, 2, 2), (8, 9, 2, 0), (8, 0, 2, 12),
   (8, 16, 2, 0), (9, 8, 2, 1), (9, 11, 2, 0), (9, 1, 4, 0),
   (10, 11, 2, 0), (10, 2, 2, 0), (10, 18, 2, 0), (10, 0, 3, 12),
   (11, 10, 2, 3), (11, 9, 2, 0), (11, 13, 2, 0), (11, 3, 4, 0),
   (12, 13, 2, 0), (12, 4, 2, 0), (12, 20, 2, 0), (12, 2, 3, 2),
   (13, 12, 2, 0), (13, 11, 2, 2), (13, 15, 2, 0), (13, 5, 4, 0),
   (14, 15, 2, 0), (14, 6, 2, 0), (14, 22, 2, 0), (14, 4, 3, 1),
   (15, 14, 2, 0), (15, 13, 2, 1), (15, 7, 4, 0), (16, 17, 2, 0),
   (16, 8, 2, 6), (16, 24, 2, 0), (17, 16, 2, 1), (17, 19, 2, 0),
   (17, 9, 4, 0), (18, 19, 2, 0), (18, 10, 2, 0), (18, 26, 2, 0),
   (18, 8, 3, 4), (19, 18, 2, 1), (19, 17, 2, 0), (19, 21, 2, 0),
   (19, 11, 4, 0), (20, 21, 2, 0), (20, 12, 2, 0), (20, 28, 2, 0),
   (20, 10, 3, 5), (21, 20, 2, 2), (21, 19, 2, 0), (21, 23, 2, 0),
   (21, 13, 4, 0), (22, 23, 2, 0), (22, 14, 2, 0), (22, 30, 2, 0),
   (22, 12, 3, 1), (23, 22, 2, 0), (23, 21, 2, 1), (23, 15, 4, 0),
   (24, 25, 2, 0), (24, 16, 2, 2), (25, 24, 2, 1), (25, 27, 2, 0),
   (25, 17, 4, 0), (26, 27, 2, 0), (26, 18, 2, 0), (26, 16, 3, 2),
   (27, 26, 2, 1), (27, 25, 2, 0), (27, 29, 2, 0), (27, 19, 4, 0),
   (28, 29, 2, 0), (28, 20, 2, 0), (28, 18, 3, 2), (29, 28, 2, 1),
   (29, 27, 2, 0), (29, 31, 2, 0), (29, 21, 4, 0), (30, 31, 2, 0),
   (30, 22, 2, 0), (30, 20, 3, 2), (31, 30, 2, 1), (31, 29, 2, 0),
   (31, 23, 4, 0)]

def outflow (u : Nat) := (edges.map fun (s,_,_,f) => if s == u then f else 0).sum
def inflow (u : Nat) := (edges.map fun (_,s,_,f) => if s == u then f else 0).sum
def feasible (h : List Nat) := h[0]? == some 0 && h.length == 32 &&
  edges.all fun (s,t,c,_) => s < 32 && t < 32 && h[s]! ≤ h[t]! + c
theorem flow_certificate :
    feasible base = true ∧ feasible H = true ∧ base.sum = 203 ∧ H.sum = 217 ∧
    ((List.range 32).all (fun i => outflow i + (if i == 0 then 31 else 0) ==
      inflow i + (if i == 0 then 0 else 1))) = true ∧
    (edges.map fun (_,_,c,f) => c*f).sum = 217 := by decide +kernel
theorem cuts : (203/2 : ℚ) + 9/2 = 106 ∧ (106 : ℚ) + 5/2 = 217/2 := by norm_num
theorem cubic_values :
    let t : ℚ := 1/8192
    let d := 3/2*t^3 + 51/200*t^4
    d = 2457651/900719925474099200 ∧
    8-d = 7205759403790335949/900719925474099200 ∧
    d/17 = 2457651/15312238733059686400 ∧
    12288*(t^4+3*t^6) < d := by norm_num
theorem tax_values :
    Fiber355.budget (9/2) (1/6) (1/4) = 245/107648 ∧
    (245/107648 : ℝ) < 1/400 ∧ (1/400 : ℝ) < 1/384 := by norm_num [Fiber355.budget]
theorem residual : (5/81 : ℚ) + ((5/81)/(1-7/9))^2 = 5/36 := by norm_num
theorem walsh_ratio : (5297569030671400960 + 2818987661934919168 : ℚ)/2^64 =
    15852649790246719/36028797018963968 := by norm_num
def scale : Nat := 6710886400
def red : List Nat :=
  [6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400,
   6710067194, 6709247994, 6710886394, 0, 0, 0, 6710886400, 6710886400, 6710886400, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 6710886400, 6710886400, 6710886400,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 819202, 1638402, 2,
   0, 0, 0, 208, 58, 58, 6710886349, 6710886349, 6708428749, 1638400, 0, 819200,
   6710886400, 6710886400, 6710886400, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400, 6710886400,
   6710886400, 6710886400, 6710886250, 6710886400, 6710886400, 6710886400, 6710886397, 6710886397, 6710886397, 6710886400, 6710886400, 6710886400,
   0, 0, 0, 0, 0, 0]
def blue := red.map fun x => scale - x
def corr (a b : List Nat) (k : Nat) : Nat :=
  (List.zipWith (· * ·) a (b.drop k)).sum
def atMostPeak (v : Nat) : Bool :=
  v * 900719925474099200 ≤ 7205759403790335949 * (3 * scale^2)
theorem peak_certificate :
    red.length = 102 ∧ red.sum = 51 * scale ∧ (red.all (· ≤ scale)) = true ∧
    ((List.range 102).all fun k => atMostPeak (corr red blue k) &&
      atMostPeak (corr blue red k)) = true ∧
    corr blue red 30 * 900719925474099200 = 7205759403790335949 * (3 * scale^2) := by
  decide +kernel
end Supplement

#print axioms Supplement.flow_certificate
#print axioms Supplement.cuts
#print axioms Supplement.cubic_values
#print axioms Supplement.tax_values
#print axioms Supplement.residual
#print axioms Supplement.walsh_ratio
#print axioms Supplement.peak_certificate
```

</details>
