import Mathlib

/-!
# Paper II · An exact solution to the three-dimensional Ising model
## The arithmetic construction

Start with C13 for the pressure formula. To see where its coefficients come from,
follow C9 from spins to a finite polynomial, then use C8 for exact division.

    Spins  →  Q_V(t,y)  →  G_m(y)  →  C_n(y)  →  B_n(y)  →  pressure
                                                   ↑           │
                                                   └── C16 ────┘

* **C8, C9** construct the integer rows. Row `n` contains `[y^k] B_n` for `0 ≤ k ≤ 2n`.
* **C13, C16** pass from rows to pressure and recover the rows from exact data.
* **C69** separates formal differential transcendence from real specializations.
* **C18, C65** pass from magnetization to critical-temperature bounds.
* **C67, C110, C106** use finite differences. Recovery of `α` assumes (8.10).

The ten theorem declarations are in Part II. Each placeholder corresponds to a
proof in `Verification.Proofs.PaperII`. This specification imports only Mathlib.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! # Part I. Definitions -/

/-! ## 1. From spins to pressure · C9, C13, C18

The cube has side `L` and volume `V = L³`. We write `K` for the coupling and `h`
for the field. The corresponding variables are `y = exp(−4K)` and `t = exp(−2h)`.
The pressure uses `0 < y ≤ 1` and any real field.
Positive fields trace the segment `0 < t < 1` inside the unit disk.
-/

/-- The field `K(x)`. The base field determines which variable `x` represents. -/
abbrev RatFn (K : Type*) [Field K] : Type _ := FractionRing K[X]

/-- The variable `x` of `K(x)`. -/
def ratVar (K : Type*) [Field K] : RatFn K := algebraMap K[X] (RatFn K) X

/-! ### Spins and bonds -/

/-- A site in the periodic cube `Λ_L = (ℤ/Lℤ)³` has three coordinates modulo `L`. -/
abbrev Torus (L : ℕ) : Type := Fin 3 → ZMod L

/-- The nearest-neighbour graph `G = (Λ_L, E_G)`: `{i, j} ∈ E_G` when `i` and `j` agree in two
coordinates and differ by `±1` modulo `L` in the third. `fromRel` supplies both orientations.
C9 proves that the graph has degree six for every `L ≥ 3`. -/
def torusGraph (L : ℕ) : SimpleGraph (Torus L) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, (∀ j, j ≠ i → x j = y j) ∧ y i = x i + 1

-- The finite sum over edges needs a decision procedure for adjacency.
instance (L : ℕ) : DecidableRel (torusGraph L).Adj := fun x y ↦ by
  dsimp [torusGraph, SimpleGraph.fromRel]
  infer_instance

/-- Sum the Boltzmann weights over all spin configurations on the periodic cube.
The units `ℤˣ` are exactly `±1`. Each unordered edge contributes its spin product once. -/
def torusPartitionFn (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  ∑ σ : Torus L → ℤˣ, Real.exp (K * ∑ e ∈ (torusGraph L).edgeFinset,
      Sym2.lift ⟨fun i j ↦ ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e +
    h * ∑ i, ((σ i : ℤ) : ℝ))

/-- The finite-volume pressure `ψ_V = V⁻¹ log Z_V`, `V = L³` (eq:model-pressure). -/
def finitePressure (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  Real.log (torusPartitionFn L K h) / (L : ℝ) ^ 3

/-- The coupling `K = -¼ log y` with `y = e^{-4K}` (eq:physicalcoords). -/
def couplingOf (y : ℝ) : ℝ := -(1 / 4) * Real.log y

/-! ### Infinite volume and the limit from positive fields -/

/-- Infinite-volume pressure at fixed `y` and `h`. C13 proves the limit exists.
Indexing by `L + 1` avoids a zero volume. The first two side lengths do not affect the limit. -/
def pressure3D (y h : ℝ) : ℝ :=
  limUnder atTop fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) h

/-- Field derivative at fixed temperature. C18 proves it exists for `h ≠ 0`. -/
def magnetization (y h : ℝ) : ℝ := deriv (fun h' ↦ pressure3D y h') h

/-- Spontaneous magnetization. Take the infinite-volume limit first, then let `h ↓ 0`.
C18 proves this right limit exists, allowing a possible cusp at zero. -/
def spontaneousMag (y : ℝ) : ℝ := limUnder (𝓝[>] 0) (magnetization y)

/-! ## 2. From a set of minus spins to a coefficient row · C8, C9

In `(ℤ[X])[X]` the inner variable is `y` and the outer one is `t`. A set `S` of
minus spins contributes `t^|S| y^(3|S| − e(S))` after removing the all-plus weight.
For `L ≥ 3`, a single flipped spin breaks six bonds and contributes `t y³`.
-/

section Graphs

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Count the edges whose two endpoints lie in `S`. -/
def edgesIn (G : SimpleGraph Λ) [DecidableRel G.Adj] (S : Finset Λ) : ℕ :=
  (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card

/-- Sum the normalized weights over all choices of `S`.
The subtraction in the exponent takes place in `ℕ`. C9 proves `e(S) ≤ 3|S|`
on the intended cubes, so this is the ordinary integer difference. -/
def Qpoly (G : SimpleGraph Λ) [DecidableRel G.Adj] : (ℤ[X])[X] :=
  ∑ S : Finset Λ,
    (C ((X : ℤ[X]) ^ (3 * S.card - edgesIn G S)) : (ℤ[X])[X]) * (X : (ℤ[X])[X]) ^ S.card

end Graphs

/-- `Q_V(t, y)` on the periodic cube `Λ_L`. -/
def QV (L : ℕ) [NeZero L] : (ℤ[X])[X] := Qpoly (torusGraph L)

/-! ### Logarithmic derivative and Newton sums -/

/-- For `Q(0) = 1` this extracts `[t^m](t Q′/Q)` by formal division with unit `1`.
C9 verifies the constant term for `QV L` on every periodic cube of side at least three. -/
def logDerivCoeff {R : Type*} [CommRing R] (Q : R[X]) (m : ℕ) : R :=
  PowerSeries.coeff m (((X * derivative Q : R[X]) : R⟦X⟧) *
    PowerSeries.invOfUnit (Q : R⟦X⟧) 1)

/-- The normalized Newton sum on the cube of side `L`, `-V⁻¹ H_m[Q_V] ∈ ℚ[y]` (eq:newton). -/
def newtonSum (L : ℕ) [NeZero L] (m : ℕ) : ℚ[X] :=
  -(((L : ℚ) ^ 3)⁻¹ • (logDerivCoeff (QV L) m).map (Int.castRingHom ℚ))

/-- Canonical order-`m` Newton sum on side `2m + 1`. C9 lets one larger cube
compute all the required Newton sums at once. -/
def G (m : ℕ) : ℚ[X] := newtonSum (2 * m + 1) m

/-- The formal series `f(t,y) = −Σ_{m≥1} G_m(y) t^m/m`. Its constant term is zero.
The analytic function obtained at a real `y` is `fy` below. -/
def fSeries : (ℚ[X])⟦X⟧ := PowerSeries.mk fun m ↦ -(((m : ℚ)⁻¹) • G m)

/-! ### The numerator, the integer row and its two generating functions -/

/-- Combine the first `n` Newton sums to obtain the numerator `C_n(y)`.
Its central binomial coefficient has the factor `1/2`. -/
def Cpoly (n : ℕ) : ℚ[X] :=
  C ((Nat.choose (2 * n) n : ℚ) / 2) +
    ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : ℚ) • G m

/-- Row polynomial `B_n = C_n/(1−y)^n`. Lean divides by the monic polynomial
`(y−1)^n`, hence the sign. C8 proves zero remainder, integrality and the degree bound. -/
def Bpoly (n : ℕ) : ℚ[X] := (-1) ^ n * (Cpoly n /ₘ (X - 1) ^ n)

/-- The generating function `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` (eq:Bndef). -/
def calF : (ℚ[X])⟦X⟧ := PowerSeries.mk fun n ↦ ((n : ℚ)⁻¹) • Bpoly n

/-- The generating function `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` (eq:Bndef). -/
def calB : (ℚ[X])⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else Bpoly n

/-! ## 3. Kummer trace on the cube · C9

Assign one variable `z_v` to each vertex. The trace over the subfield generated by
the seventh powers filters the product of vertex and edge factors. C9 identifies
the normalized trace with the spin polynomial `Q_V`.
-/

/-- `k₀ = ℚ(ζ₇)(t, y)` (eq:kummer-fields), the fraction field of `(ℚ(ζ₇)[y])[t]`. -/
abbrev KummerBase : Type := FractionRing ((CyclotomicField 7 ℚ)[X][X])

/-- The parameter `t ∈ k₀`. -/
def kT : KummerBase := algebraMap ((CyclotomicField 7 ℚ)[X][X]) KummerBase X

/-- The parameter `y ∈ k₀`. -/
def kY : KummerBase := algebraMap ((CyclotomicField 7 ℚ)[X][X]) KummerBase (C X)

/-- Evaluation of a polynomial in `t` with coefficients in `ℤ[y]` at `(t, y) ∈ k₀²`. -/
def evalTY : (ℤ[X])[X] →+* KummerBase :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom KummerBase) kY) kT

section Kummer

variable (k : Type*) [Field k] (Λ : Type*)

/-- Adjoin the independent vertex variables to `k`. For C9 we take `k = KummerBase`. -/
abbrev KummerField : Type _ := FractionRing (MvPolynomial Λ k)

variable {Λ}

/-- The generator `z_v` of `L_G`. -/
def zVar (v : Λ) : KummerField k Λ :=
  algebraMap (MvPolynomial Λ k) (KummerField k Λ) (MvPolynomial.X v)

variable (Λ) in
/-- `E_G^* = k(u_v : v ∈ Λ)`, `u_v = z_v⁷` (eq:kummer-fields). -/
def KummerBaseField : IntermediateField k (KummerField k Λ) :=
  IntermediateField.adjoin k (Set.range fun v : Λ ↦ zVar k v ^ 7)

variable [Fintype Λ] [DecidableEq Λ]

/-- The incidence product Φ has one factor per vertex and one per undirected edge.
The vertex factor uses the negative degree. The edge factor is symmetric in its endpoints. -/
def incidenceProduct (G : SimpleGraph Λ) [DecidableRel G.Adj] (t y : k) : KummerField k Λ :=
  (∏ v, (1 + algebraMap k (KummerField k Λ) (t * y ^ 3) * zVar k v ^ (-(G.degree v : ℤ)))) *
    ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun v w ↦ 1 + zVar k v + zVar k w +
      algebraMap k (KummerField k Λ) y⁻¹ * zVar k v * zVar k w, fun _ _ ↦ by ring⟩ e

end Kummer

/-! ## 4. Cyclic norms and coefficient extraction · C9

The construction uses two variables in succession. Rotate `t` to extract the
Newton sums. After obtaining `B_n`, rotate `y` to read off its coefficients.
The second operation uses roots of order `2n + 1`.
-/

/-- `E = ℚ(y)`. -/
abbrev Ey : Type := RatFn ℚ

/-- The formal variable `y` in `E`. It is used only in the folded-zero notation below. -/
def yE : Ey := ratVar ℚ

/-- The coefficient map `ℤ[y] → E`. -/
def intToE : ℤ[X] →+* Ey :=
  (algebraMap ℚ[X] Ey).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- `Q_V` as a polynomial in `t` over `E`. -/
def QE (L : ℕ) [NeZero L] : Ey[X] := (QV L).map intToE

/-- `Q(ζ t)` for `Q ∈ E[t]` and `ζ` in an extension `M` of `E(t)`. -/
def evalRot {M : Type*} [Field M] [Algebra (RatFn Ey) M] (Q : Ey[X]) (ζ : M) : M :=
  Q.eval₂ ((algebraMap (RatFn Ey) M).comp (algebraMap Ey (RatFn Ey)))
    (ζ * algebraMap (RatFn Ey) M (ratVar Ey))

/-- `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)`, computed in `CyclotomicField d E(t)` with its primitive
`d`-th root of unity (the value `1` for `d = 0`). -/
def cycFactor (Q : Ey[X]) (d : ℕ) : RatFn Ey :=
  if h : d = 0 then 1 else
    haveI : NeZero d := ⟨h⟩
    Algebra.norm (RatFn Ey) (evalRot Q
      (IsCyclotomicExtension.zeta d (RatFn Ey) (CyclotomicField d (RatFn Ey))))

/-- Multiply the cyclotomic norm factors over the divisors of `m`. C9 represents
the result by a polynomial whose coefficient at degree `m` is `−L³ G_m`. -/
def cycNorm (Q : Ey[X]) (m : ℕ) : RatFn Ey := ∏ d ∈ m.divisors, cycFactor Q d

/-! ### Background · Folded zeros

`yE`, `AV` and `alphaV` give the notation for a separate construction in the paper.
The ten statements do not depend on them. The later exponent `α` is unrelated.
-/

/-- The finite `E`-algebra `A_V = E[Z]/(Q_V(Z, y))`. -/
abbrev AV (L : ℕ) [NeZero L] : Type := AdjoinRoot (QE L)

/-- `α = (2 + Z + Z⁻¹)/(1 - y) ∈ A_V` (`Z⁻¹` is the inverse of the class of `Z`). -/
def alphaV (L : ℕ) [NeZero L] : AV L :=
  algebraMap Ey (AV L) (1 - yE)⁻¹ *
    (2 + AdjoinRoot.root (QE L) + Ring.inverse (AdjoinRoot.root (QE L)))

/-! ## 5. Evaluate the rows and recover them from pressure · C13, C16, C18

The real series uses `ξ = (1−y)/(4 cosh² h)`. The holomorphic function `fy y`
uses `t`. They are related by `ξ = (1−y)t/(1+t)²` on the physical path.
C16 inverts this change of variable near zero when `0 < y < 1`.
-/

/-- Evaluate the polynomial `Bpoly n` at a real temperature coordinate. -/
def Bval (n : ℕ) (y : ℝ) : ℝ := aeval y (Bpoly n)

/-- `ξ = (1 - y)/(4 cosh² h)` (eq:physxi). -/
def xiOf (y h : ℝ) : ℝ := (1 - y) / (4 * Real.cosh h ^ 2)

/-- Pressure using rows `1,…,N`. The correction series is subtracted.
C13 bounds the excess of this truncation over the limiting pressure. -/
def truncatedPressure (N : ℕ) (y h : ℝ) : ℝ :=
  Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
    ∑ n ∈ Finset.Icc 1 N, Bval n y / n * xiOf y h ^ n

/-- The moment `m_n = 2 ((1−y)/4)^n B_n(y)`. C18 relates its large-order behavior
to spontaneous magnetization. C65 sums the moments to approximate the critical point. -/
def moment (n : ℕ) (y : ℝ) : ℝ := 2 * ((1 - y) / 4) ^ n * Bval n y

/-! ### High fields and the pressure germ at t = 0 -/

/-- Sum the Newton series in the complex variable `t`. C16 proves convergence
on `|t| < 1` and identifies its values on the positive-field path. -/
def fy (y : ℝ) (t : ℂ) : ℂ := ∑' m : ℕ, -((aeval y (G (m + 1)) : ℝ) : ℂ) / (m + 1) * t ^ (m + 1)

/-- The Taylor series at `0` of a function `F : ℂ → ℂ`. -/
def taylorAtZero (F : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ iteratedDeriv m F 0 / (m.factorial : ℂ)

/-- A germ records behavior near `t = 0`. Here `∃ᶠ h in atTop` means agreement at
arbitrarily large positive fields. C16 proves equivalence to equality near zero.
Equality on the whole disk requires holomorphy there. -/
def IsExactPressureGerm (y : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F 0 ∧ ∃ᶠ h : ℝ in atTop,
    F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)

/-! ## 6. Differential transcendence · C69

The derivative acts on the outer series variable. For `fSeries` that variable is
`t`. For `calF` and `calB` it is `ξ`. The parameter `y` stays in the coefficient field
until specialization. C69 rules out differential equations for each series separately.
-/

/-- `E₀ = ℂ((y))`. -/
abbrev E0 : Type := LaurentSeries ℂ

/-- The coefficient map `ℚ[y] → ℂ((y))`. -/
def toE0 : ℚ[X] →+* E0 :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp
    ((Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ)))

/-- Differential algebraicity over `E₀(x)`, where `x` is the outer variable.
A nonzero polynomial in the series and finitely many derivatives vanishes. -/
def IsDiffAlgebraic (Gs : E0⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ E0[X], P ≠ 0 ∧
    MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
      (fun k ↦ (⇑(PowerSeries.derivative (R := E0)))^[k] Gs) P = 0

/-- The same condition over an arbitrary field `K`, with denominators cleared.
The specialized claims in C69 take `K = ℂ`. -/
def IsDiffAlgebraicOver {K : Type*} [Field K] (Gs : K⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ K[X], P ≠ 0 ∧
    MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
      (fun k ↦ (⇑(PowerSeries.derivative (R := K)))^[k] Gs) P = 0

/-- The specialization `ℚ[y] → K`, `y ↦ y₀`. -/
def specAt {K : Type*} [Field K] [Algebra ℚ K] (y₀ : K) : ℚ[X] →+* K :=
  (Polynomial.aeval y₀ : ℚ[X] →ₐ[ℚ] K).toRingHom

/-! ## 7. What the lattice contributes beyond the tree · C69

Both graphs have degree six. The correction subtracts their rooted block sums
at the same pair weight. Here `β` denotes that weight, written `q` in the paper.
-/

/-- Sites of the cubic lattice `ℤ³`. -/
abbrev CubicSite : Type := Fin 3 → ℤ

/-- The unit vector `e_d` of `ℤ³`. -/
def cubicUnit (d : Fin 3) : CubicSite := Pi.single d 1

section BlockSums

open Classical

/-- The nearest-neighbour graph of `ℤ³`. -/
def cubicLattice : SimpleGraph CubicSite :=
  SimpleGraph.fromRel fun x y ↦ ∃ d : Fin 3, y = x + cubicUnit d

/-- The regular tree `T₆` of degree six: the Cayley graph of the free group on three generators
with respect to `{a^{±1}, b^{±1}, c^{±1}}`. -/
def regularTree6 : SimpleGraph (FreeGroup (Fin 3)) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, y = x * FreeGroup.of i

/-! ### Rooted block sums -/

/-- The Mayer factor is `−1` for coinciding sites, `β−1` for neighbors and zero otherwise. -/
def mayerFactor {V : Type*} (G : SimpleGraph V) (β : ℝ) (x y : V) : ℝ :=
  if x = y then -1 else if G.Adj x y then β - 1 else 0

/-- `𝒟_n`: the labelled graphs on `Fin n` that are connected and remain connected after the
deletion of any one vertex (the two-connected graphs, and the single edge for `n = 2`). -/
def blockGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun H ↦ H.Connected ∧ ∀ v : Fin n, (H.induce ({v}ᶜ : Set (Fin n))).Connected

/-- Multiply the pair factors over the edges of the labelled graph `H`.
The test `i < j` makes each edge contribute once. -/
def mayerWeight {V : Type*} {n : ℕ} (G : SimpleGraph V) (β : ℝ) (H : SimpleGraph (Fin n))
    (x : Fin n → V) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ H.Adj i j then mayerFactor G β (x i) (x j) else 1

/-- The rooted block sum `S_{m+1,G}` (eq:density-blocks): the root label at `o` and `m` further
labels at arbitrary vertices. On a locally finite graph the summand has finite support.
C69 verifies this on both graphs used in the lattice correction. -/
def blockSum {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) : ℝ :=
  ∑' y : Fin m → V, ∑ H ∈ blockGraphs (m + 1), mayerWeight G β H (Fin.cons o y : Fin (m + 1) → V)

/-- The pair weight `q = e^{4K}` (`= y⁻¹`). -/
def pairWeight (K : ℝ) : ℝ := Real.exp (4 * K)

/-- `S_{m+1,ℤ³}` at coupling `K`. -/
def blockSumCubic (K : ℝ) (m : ℕ) : ℝ := blockSum cubicLattice 0 (pairWeight K) m

/-- `S_{m+1,T₆}` at coupling `K`. -/
def blockSumTree (K : ℝ) (m : ℕ) : ℝ := blockSum regularTree6 1 (pairWeight K) m

/-- The coefficient `(S_{m+1,ℤ³} - S_{m+1,T₆})/m!` of `r^m` in `𝓘_y(r)`. -/
def latticeCorrCoeff (K : ℝ) (m : ℕ) : ℝ := (blockSumCubic K m - blockSumTree K m) / m.factorial

end BlockSums

/-- Density of minus spins in the Lee–Yang disk. -/
def minusDensity (y : ℝ) (t : ℂ) : ℂ := t * deriv (fy y) t

/-! ## 8. Approximate the critical temperature · C65

`critCoupling` is defined by spontaneous magnetization. The finite approximation
`critK N` is obtained independently from the first `N` rows via a polynomial root.
C65 connects these two constructions.
-/

/-- `X_N(y) = 1 + Σ_{n=1}^N m_n(y) = 1 + 2 Σ_{n=1}^N ((1 - y)/4)^n B_n(y)`
(eq:critical-polynomial). -/
def critX (N : ℕ) (y : ℝ) : ℝ := 1 + ∑ n ∈ Finset.Icc 1 N, moment n y

/-- `4^N X_N(y)` as a polynomial in `ℚ[y]` (it has integer coefficients). -/
def critXPoly (N : ℕ) : ℚ[X] :=
  C ((4 : ℚ) ^ N) + ∑ n ∈ Finset.Icc 1 N, C (2 * (4 : ℚ) ^ (N - n)) * (1 - X) ^ n * Bpoly n

/-! ### The physical threshold and the finite root -/

/-- `K_c = J/(k_B T_c)`: the infimum of the couplings at which the spontaneous magnetization is
positive (section 8.1, first sentence). -/
def critCoupling : ℝ := sInf {K : ℝ | 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))}

/-- The roots in `(0, 1)` of `[4^N X_N(y)]^4 = (N + 1) 4^{4N}` (eq:critical-root). -/
def critRoots (N : ℕ) : Set ℝ :=
  {y | y ∈ Set.Ioo 0 1 ∧ (aeval y (critXPoly N)) ^ 4 = ((N : ℝ) + 1) * 4 ^ (4 * N)}

/-- Largest admissible root `y_N`. C65 proves that the supremum belongs to
the root set for every `N ≥ 1`. -/
def critY (N : ℕ) : ℝ := sSup (critRoots N)

/-- `K_N = -¼ log y_N`. -/
def critK (N : ℕ) : ℝ := couplingOf (critY N)

/-- `min_{1 ≤ n ≤ N} 1/(K_n √(1 - (n + 1)^{-1/2}))`, the upper bound on `k_B T_c/J` of
(eq:critical-limit); the index `n : Fin N` stands for the order `n + 1`. -/
def critTBound (N : ℕ) : ℝ :=
  ⨅ n : Fin N, 1 / (critK ((n : ℕ) + 1) * Real.sqrt (1 - 1 / Real.sqrt (((n : ℕ) : ℝ) + 2)))

/-! ## 9. Finite differences of the zero-field pressure · C67, C110, C106

`τ = 1 − K/K_c` approaches zero from the high-temperature side. The exact pressure
uses `K_c`. Its finite approximation uses only the first `N` rows and their root `y_N`.
-/

/-- `p(τ) = ψ_3D(e^{-4K_c(1 - τ)}, 0)`, `τ = 1 - K/K_c`. -/
def heatP (τ : ℝ) : ℝ := pressure3D (Real.exp (-4 * critCoupling * (1 - τ))) 0

/-- `p_N(τ) = ψ^{[N]}(y_N^{1 - τ}, 0)`. -/
def heatPN (N : ℕ) (τ : ℝ) : ℝ := truncatedPressure N (critY N ^ (1 - τ)) 0

/-- The second difference `(p(d) - 2p(2d) + p(3d))/d²` of (eq:critical-difference). -/
def secondDiff (p : ℝ → ℝ) (d : ℝ) : ℝ := (p d - 2 * p (2 * d) + p (3 * d)) / d ^ 2

/-! ## Three consecutive terms

### Background · The separate single-row construction

`critRowBracket` and `critRowY` belong to Theorem 8.2. For C106 skip to `heatD`.
C106 uses `critY N`, the root determined by the first `N` rows.
-/

/-- The bracket of (eq:critical-row):
`8(n + 1)(n + 2) 4^{-n²} Σ_{k=0}^{2n²} a_{n²,k} / binom(n² + n + k + 1, n² + 1)`, with
`a_{n²,k} = [y^k] B_{n²}(y)`. It uses the single row `n²` of the integers. -/
def critRowBracket (n : ℕ) : ℚ :=
  8 * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 4 ^ (n ^ 2) *
    ∑ k ∈ Finset.range (2 * n ^ 2 + 1),
      (Bpoly (n ^ 2)).coeff k / (Nat.choose (n ^ 2 + n + k + 1) (n ^ 2 + 1) : ℚ)

/-- `ŷ_n` of (eq:critical-row): the `(n + 2)`-th root of the bracket. -/
def critRowY (n : ℕ) : ℝ := (critRowBracket n : ℝ) ^ (1 / ((n : ℝ) + 2))

/-! ### The limiting sequence and its finite approximations -/

/-- `D(d) = p(d) - 2p(2d) + p(3d)`, so that `secondDiff heatP d = D(d)/d²`. -/
def heatD (d : ℝ) : ℝ := heatP d - 2 * heatP (2 * d) + heatP (3 * d)

/-- `b_j = j D(1/j)`. C106 proves `b_j = j⁻¹ lim_N H_N(1/j)` for `j ≥ 4`. -/
def heatB (j : ℕ) : ℝ := (j : ℝ) * heatD (1 / (j : ℝ))

/-- `b_{N,j} = H_N(1/j)/j` for `j ≥ 4`. Each value uses the first `N` coefficient
rows and the largest root at order `N`. Neither `K_c` nor `α` is an input. -/
def heatBN (N j : ℕ) : ℝ := secondDiff (heatPN N) (1 / (j : ℝ)) / j

/-- Denominator in (8.13). Under (8.10), C106 checks both denominators before
interpreting the quotient as an estimator. -/
def heatThreeDenom (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (b (j - 1) * b (j + 1)) - (j : ℝ) * b j ^ 2

/-- Three-term quotient `A_j(b)` in (8.13). Use `b = heatBN N` for the finite data
and `b = heatB` in the inner limit. In both cases the indices are `j−1, j, j+1`. -/
def heatThree (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 * b j ^ 2 - ((j : ℝ) ^ 2 - 1) * (b (j - 1) * b (j + 1))) /
    (((j : ℝ) + 1) * (b (j - 1) * b (j + 1)) - (j : ℝ) * b j ^ 2)

/-! # Part II. Selected theorems

## A. Construct the coefficient rows · C8, C9
-/

/-- **C8 (Theorem 4.4).**
Exact divisibility gives a polynomial over the integers of degree at most 2n. -/
theorem divisibility_and_degree (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℤ[X], Cpoly n = (1 - X) ^ n * P.map (Int.castRingHom ℚ) ∧
      Bpoly n = P.map (Int.castRingHom ℚ) ∧ P.natDegree ≤ 2 * n := by
  sorry

/-- **C9 (Sections 2–3, Theorem 4.5 and equation (1.6)).**
Normalize the spin sum, reconstruct an entire row on one cube and extract any
coefficient in two ways. The spin identity holds for `L ≥ 3`. -/
theorem partition_function_and_coefficient_traces :
    -- 1. For L ≥ 3, prove degree six and rule out truncation in the natural exponent.
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      (∀ v : Torus L, (torusGraph L).degree v = 6) ∧
      (∀ S : Finset (Torus L), edgesIn (torusGraph L) S ≤ 3 * S.card ∧
        ((3 * S.card - edgesIn (torusGraph L) S : ℕ) : ℤ) =
          3 * (S.card : ℤ) - (edgesIn (torusGraph L) S : ℤ)) ∧
      -- The constant term allows formal division. The all-plus factor restores Z.
      (QV L).coeff 0 = 1 ∧
      ∀ K h : ℝ, 0 < torusPartitionFn L K h ∧
        torusPartitionFn L K h =
          Real.exp ((3 * K + h) * (L : ℝ) ^ 3) *
            ((QV L).map (eval₂RingHom (Int.castRingHom ℝ) (Real.exp (-4 * K)))).eval
              (Real.exp (-2 * h))) ∧

    -- 2. Fix n. One cube of side L > 2n suffices for every order 1 ≤ m ≤ n.
    ∀ n : ℕ, 1 ≤ n →
      (∀ (L : ℕ) [NeZero L], 2 * n < L →
        -- The normalized Kummer trace is the full polynomial evaluated at (t,y).
        ((7 : KummerBaseField KummerBase (Torus L))⁻¹) ^ Fintype.card (Torus L) *
          Algebra.trace (KummerBaseField KummerBase (Torus L)) (KummerField KummerBase (Torus L))
            (incidenceProduct KummerBase (torusGraph L) kT kY) =
          algebraMap KummerBase (KummerBaseField KummerBase (Torus L)) (evalTY (QV L)) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ n → newtonSum L m = G m) ∧
        -- The cyclic norms are polynomials. Their diagonal coefficients give C_n.
        ∃ P : ℕ → Ey[X],
          (∀ m, 1 ≤ m → m ≤ n →
            algebraMap Ey[X] (RatFn Ey) (P m) = cycNorm (QE L) m ∧
            (P m).coeff 0 = 1 ∧ (P m).coeff m = -((L : Ey) ^ 3 * algebraMap ℚ[X] Ey (G m))) ∧
          algebraMap ℚ[X] Ey (Cpoly n) = ((Nat.choose (2 * n) n : ℕ) : Ey) / 2 -
            ((L : Ey) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
              ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * (P m).coeff m) ∧

      -- 3. Put q = 2n+1. The coefficient of y^k is Tr(B_n/y^k)/q over the field of y^q.
      ∀ k : ℕ, k ≤ 2 * n →
        ((2 * n + 1 : ℕ) : RatFn (CyclotomicField (2 * n + 1) ℚ))⁻¹ *
            (Algebra.trace
              (IntermediateField.adjoin (CyclotomicField (2 * n + 1) ℚ)
                {ratVar (CyclotomicField (2 * n + 1) ℚ) ^ (2 * n + 1)})
              (RatFn (CyclotomicField (2 * n + 1) ℚ))
              (algebraMap (CyclotomicField (2 * n + 1) ℚ)[X] (RatFn (CyclotomicField (2 * n + 1) ℚ))
                  ((Cpoly n).map (algebraMap ℚ (CyclotomicField (2 * n + 1) ℚ))) /
                (ratVar (CyclotomicField (2 * n + 1) ℚ) ^ k *
                  (1 - ratVar (CyclotomicField (2 * n + 1) ℚ)) ^ n)) :
              RatFn (CyclotomicField (2 * n + 1) ℚ)) =
          algebraMap ℚ (RatFn (CyclotomicField (2 * n + 1) ℚ)) ((Bpoly n).coeff k) ∧
        -- The equivalent finite average evaluates B_n directly, including at y = 1.
        ∀ ω : ℂ, IsPrimitiveRoot ω (2 * n + 1) →
          (((Bpoly n).coeff k : ℚ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ)⁻¹ *
            ∑ j ∈ Finset.range (2 * n + 1), ((ω ^ j)⁻¹) ^ k * aeval (ω ^ j) (Bpoly n) := by
  sorry

/-! ## B. Pressure and its inverse problem · C13, C16 -/

/-- **C13 (Theorem 6.1).**
Thermodynamic limit, pressure expansion, absolute and uniform convergence, and a one-sided
truncation bound for all real fields. -/
theorem pressure_in_magnetic_field :
    -- 1. Take the limit over increasing cubes at fixed y and h.
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      Tendsto (fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) h) atTop
        (𝓝 (pressure3D y h))) ∧

    -- 2. Evaluate the limit by the row series for all real fields.
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      pressure3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
        ∑' n : ℕ, Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)) ∧

    -- 3. Absolute convergence holds at each point.
    (∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ, Summable fun n : ℕ ↦
      |Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1)|) ∧

    -- 4. Convergence is uniform on the full product (0,1] × ℝ.
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) ↦ ∑ n ∈ Finset.range N,
        Bval (n + 1) p.1 / ((n : ℝ) + 1) * xiOf p.1 p.2 ^ (n + 1))
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, Bval (n + 1) p.1 / ((n : ℝ) + 1) * xiOf p.1 p.2 ^ (n + 1))
      atTop (Set.Ioc 0 1 ×ˢ Set.univ) ∧

    -- 5. The finite truncation is an upper bound, with an explicit error.
    ∀ N : ℕ, 1 ≤ N → ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ h : ℝ,
      0 ≤ truncatedPressure N y h - pressure3D y h ∧
        truncatedPressure N y h - pressure3D y h ≤
          (1 / Real.cosh h ^ 2) ^ (N + 1) / Real.sqrt N := by
  sorry

/-- **C16 (Theorem 6.2).**
The pressure determines its germ, the germ determines row values and sufficiently
rich data determine the coefficients. The converse reconstructs the pressure.
Each of the seven steps below specifies its own domain. -/
theorem pressure_germ_and_recovery :
    -- 1. Sum the series and characterize its germ for 0 < y ≤ 1.
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (∀ t : ℂ, ‖t‖ < 1 →
        HasSum (fun m : ℕ ↦ -((aeval y (G (m + 1)) : ℝ) : ℂ) / (m + 1) * t ^ (m + 1))
          (fy y t)) ∧
      (∀ F : ℂ → ℂ, IsExactPressureGerm y F ↔ F =ᶠ[𝓝 0] fy y) ∧
      -- A holomorphic candidate extends this equality across the open disk.
      ∀ F : ℂ → ℂ, IsExactPressureGerm y F → DifferentiableOn ℂ F (ball 0 1) →
        Set.EqOn F (fy y) (ball 0 1)) ∧

    -- 2. Taylor data or pressure on a positive-field interval determine all fields.
    (∀ y : ℝ, 0 < y → y ≤ 1 →
      (AnalyticOnNhd ℂ (fy y) (ball 0 1) ∧ fy y 0 = 0 ∧
        ∀ h : ℝ, 0 < h → fy y ((Real.exp (-2 * h) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) ∧
      IsExactPressureGerm y (fy y) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
        (taylorAtZero F = taylorAtZero (fy y) ∨
          ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ h ∈ Set.Ioo a b,
            F ((Real.exp (-2 * h) : ℝ) : ℂ) =
              ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)) →
        Set.EqOn F (fy y) (ball 0 1) ∧
        -- Use spin reversal for h < 0 and the radial limit t ↑ 1 for h = 0.
        (∀ h : ℝ, h ≠ 0 → F ((Real.exp (-2 * |h|) : ℝ) : ℂ) =
          ((pressure3D y h - 3 * couplingOf y - |h| : ℝ) : ℂ)) ∧
        Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1)
          (𝓝 ((pressure3D y 0 - 3 * couplingOf y : ℝ) : ℂ))) ∧

    -- 3. Formal inversion gives B_n(y). From here through clause 6, y < 1.
    (∀ y : ℝ, 0 < y → y < 1 →
      (∃! T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2) ∧
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
        ∀ F : ℂ → ℂ, IsExactPressureGerm y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T) =
            ((Bval n y : ℝ) : ℂ)) ∧

    -- 4. Local analytic inversion gives the same value B_n(y).
    (∀ y : ℝ, 0 < y → y < 1 →
      ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧
        (∀ᶠ ξ in 𝓝 (0 : ℂ), ((1 - y : ℝ) : ℂ) * τ ξ / (1 + τ ξ) ^ 2 = ξ) ∧
        ∀ F : ℂ → ℂ, IsExactPressureGerm y F → ∀ n : ℕ, 1 ≤ n →
          (n : ℂ) * PowerSeries.coeff n (taylorAtZero fun ξ ↦ Complex.log (1 + τ ξ) - F (τ ξ)) =
            (Bval n y : ℂ)) ∧

    -- 5. Infinitely many y values determine real coefficients.
    (∀ S : Set ℝ, S.Infinite → S ⊆ Set.Ioo 0 1 →
      ∀ F : ℝ → ℂ → ℂ, (∀ y ∈ S, IsExactPressureGerm y (F y)) →
      ∀ T : ℝ → ℂ⟦X⟧, (∀ y ∈ S, PowerSeries.constantCoeff (T y) = 0 ∧
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T y = PowerSeries.X * (1 + T y) ^ 2) →
      ∀ a : ℕ → ℕ → ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ y ∈ S,
          ((∑ k ∈ Finset.range (2 * n + 1), a n k * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T y) - (taylorAtZero (F y)).subst (T y))) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → a n k = ((Bpoly n).coeff k : ℝ)) ∧

    -- 6. A single transcendental y determines integer coefficients.
    (∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ∀ F : ℂ → ℂ, IsExactPressureGerm y F →
      ∀ T : ℂ⟦X⟧, PowerSeries.constantCoeff T = 0 →
        PowerSeries.C ((1 - y : ℝ) : ℂ) * T = PowerSeries.X * (1 + T) ^ 2 →
      ∀ a : ℕ → ℕ → ℤ,
        (∀ n : ℕ, 1 ≤ n →
          ((∑ k ∈ Finset.range (2 * n + 1), (a n k : ℝ) * y ^ k : ℝ) : ℂ) =
            (n : ℂ) * PowerSeries.coeff n
              (PowerSeries.logOf (1 + T) - (taylorAtZero F).subst T)) →
        ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ 2 * n → ((a n k : ℤ) : ℚ) = (Bpoly n).coeff k) ∧

    -- 7. Conversely the full array recovers the pressure, including at y = 1.
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ h : ℝ,
      HasSum (fun n : ℕ ↦
          (∑ k ∈ Finset.range (2 * (n + 1) + 1), ((Bpoly (n + 1)).coeff k : ℝ) * y ^ k) /
            ((n : ℝ) + 1) * xiOf y h ^ (n + 1))
        (Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y - pressure3D y h) := by
  sorry

/-! ## C. Magnetic series and magnetization · C69, C18 -/

/-- **C69 (Theorem 6.6).**
Both rooted sums have finite support at every order. The three formal conclusions
for an indeterminate `y` have no real-parameter hypothesis. Only the five specialized
conclusions require a transcendental real `y` in `(0,1)`. -/
theorem magnetic_transcendence_and_block_support :
    -- 1. At each order only finitely many placements have nonzero total block weight.
    (∀ (β : ℝ) (m : ℕ),
      (Function.support fun x : Fin m → CubicSite ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight cubicLattice β H (Fin.cons 0 x : Fin (m + 1) → CubicSite)).Finite ∧
      (Function.support fun x : Fin m → FreeGroup (Fin 3) ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight regularTree6 β H (Fin.cons 1 x : Fin (m + 1) → FreeGroup (Fin 3))).Finite) ∧

    -- 2. Formal series with y indeterminate. No real parameter is required.
    ¬ IsDiffAlgebraic (fSeries.map toE0) ∧
    ¬ IsDiffAlgebraic (calF.map toE0) ∧
    ¬ IsDiffAlgebraic (calB.map toE0) ∧

    -- 3. Specialize at a transcendental real y for the five remaining assertions.
    ∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ¬ IsDiffAlgebraicOver (PowerSeries.mk fun m ↦ (latticeCorrCoeff (couplingOf y) m : ℂ)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (fy y)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (minusDensity y)) ∧
      ¬ IsDiffAlgebraicOver (calF.map (specAt (y : ℂ))) ∧
      ¬ IsDiffAlgebraicOver (calB.map (specAt (y : ℂ))) := by
  sorry

/-- **C18 (Corollary 7.2).**
Magnetization is the field derivative at every nonzero field. Its right limit at
zero determines the asymptotics of the moments and the zero-field remainder. -/
theorem magnetization_and_zero_field_remainder (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    -- At h ≠ 0 the derivative exists. At h = 0 take the right limit.
    (∀ h : ℝ, h ≠ 0 → HasDerivAt (pressure3D y) (magnetization y h) h) ∧
    Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) ∧

    -- The moment and the truncation error have the same scaled limit.
    Tendsto (fun n : ℕ ↦ Real.sqrt n * moment n y) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (truncatedPressure N y 0 - pressure3D y 0)) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) := by
  sorry

/-! ## D. The critical temperature and fixed-step error · C65, C67 -/

/-- **C65 (Theorem 8.1, equation (1.10)).**
The upper bounds on the reduced critical temperature are nonincreasing and tend to `1/K_c`. -/
theorem critical_temperature_bounds :
    -- 1. The integral polynomial represents the scaled partial sum.
    (∀ N k : ℕ, ∃ z : ℤ, (critXPoly N).coeff k = z) ∧
    (∀ (N : ℕ) (y : ℝ), aeval y (critXPoly N) = 4 ^ N * critX N y) ∧

    -- 2. The critical threshold is positive, and the finite root is attained.
    (0 < critCoupling ∧ ∃ K : ℝ, 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))) ∧
    (∀ N : ℕ, 1 ≤ N → (critRoots N).Nonempty ∧ critY N ∈ critRoots N) ∧

    -- 3. The finite couplings give a lower bound after rescaling and tend to K_c.
    (∀ N : ℕ, 1 ≤ N →
      critK N * Real.sqrt (1 - 1 / Real.sqrt ((N : ℝ) + 1)) ≤ critCoupling) ∧
    Tendsto critK atTop (𝓝 critCoupling) ∧

    -- 4. The upper bounds are nonincreasing and converge to the reduced critical temperature.
    (∀ N : ℕ, 1 ≤ N → 1 / critCoupling ≤ critTBound N ∧ critTBound (N + 1) ≤ critTBound N) ∧
    Tendsto critTBound atTop (𝓝 (1 / critCoupling)) := by
  sorry

/-- **C67 (Section 8.2, after (8.11)).**
The error bound for the second difference at each fixed step uses no power-law assumption. -/
theorem heat_difference_error (N : ℕ) (hN : 1 ≤ N) (d : ℝ) (hd0 : 0 < d) (hd : d < 1 / 3) :
    |secondDiff (heatPN N) d - secondDiff heatP d| ≤
      (2 / Real.sqrt N + 12 * |critK N - critCoupling|) / d ^ 2 := by
  sorry

/-! ## E. Recover the specific-heat exponent · C110, C106

Both formulas assume the high-temperature power law (8.10).

    (1 − τ)² p″(τ) ∼ A τ^(−α)    as τ ↓ 0,   with A > 0 and α > 0.

In C110 it is a hypothesis on the whole theorem. In C106 it appears only after
the two unconditional claims. Each formula takes `N → ∞` before the outer limit.
Neither formula proves the power law or gives a numerical value for `α`.
-/

/-- **C110 (Equation (8.12), conditional on (8.10)).**
The log ratio of second differences recovers α. Take N to infinity first at each sufficiently
large fixed q. -/
theorem critical_exponent_from_differences_power_law (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∃ Lq : ℕ → ℝ,
      -- Both differences are positive on the relevant tails.
      (∀ᶠ q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        0 < secondDiff (heatPN N) (1 / q) ∧ 0 < secondDiff (heatPN N) (2 / q)) ∧

      -- Inner limit. Fix a sufficiently large q and let N tend to infinity.
      (∀ᶠ q : ℕ in atTop, Tendsto (fun N : ℕ ↦
          Real.log (secondDiff (heatPN N) (1 / q) / secondDiff (heatPN N) (2 / q)) / Real.log 2)
        atTop (𝓝 (Lq q))) ∧

      -- Outer limit. Now let q tend to infinity.
      Tendsto Lq atTop (𝓝 α) := by
  sorry

/-- **C106 (Equation (8.13) and its finite-row approximation).**
The first two conclusions hold without (8.10). Under (8.10), positivity makes
the two quotient limits meaningful, and their iterated limit is `α`. -/
theorem heat_three_terms_from_finite_rows :
    -- 1. Unconditional. The pressure is C² on the open high-temperature interval.
    ContDiffOn ℝ 2 heatP (Set.Ioo 0 1) ∧

    -- 2. Unconditional. Fix j ≥ 4. The approximations b_{N,j} converge to b_j as N grows.
    (∀ j : ℕ, 4 ≤ j → Tendsto (fun N : ℕ ↦ heatBN N j) atTop (𝓝 (heatB j))) ∧

    -- 3. Conditional. Assume the one-sided power law (8.10) only from here on.
    ∀ A α : ℝ, 0 < A → 0 < α →
      Asymptotics.IsEquivalent (𝓝[>] 0)
        (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α)) →
      α < 1 ∧
      -- At large j the limiting denominator exceeds b_j².
      (∀ᶠ j : ℕ in atTop, 0 < heatB j ∧ heatB j ^ 2 < heatThreeDenom heatB j ∧
        -- For this j the finite denominator is eventually positive as N grows.
        (∀ᶠ N : ℕ in atTop, 0 < heatThreeDenom (heatBN N) j) ∧
        Tendsto (fun N : ℕ ↦ heatThree (heatBN N) j) atTop (𝓝 (heatThree heatB j))) ∧
      -- Only after taking the inner limit do we send j to infinity.
      Tendsto (heatThree heatB) atTop (𝓝 α) := by
  sorry

end IsingGalois

end
