import Verification.Statements.Prelude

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

end IsingGalois
