import Ising.Shared.Foundations.Prelude

set_option autoImplicit false

/-!
# The definitions of the challenge file `IsingGaloisPressure/Challenge.lean`, verbatim

This file is Part I of the challenge file, copied without change (namespace `IsingGalois`; Mathlib
is imported through `Prelude`, as everywhere in the library), so that
the files `P2CH*` can prove the theorems of Part II from the library. A script compares the two
copies (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`).
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! # Part I. Definitions -/

/-! ## 1. Rational function fields and their derivations (copied from `P2ADefs`) -/

section FracDer

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]

/-- The value of the quotient rule `(D a · b - a · D b) / b²` on a chosen representation
`x = a / b` of an element of the fraction field. -/
def fracDerFun (D : Derivation R A A) (x : FractionRing A) : FractionRing A :=
  let a := Classical.choose (IsFractionRing.div_surjective A x)
  let b := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective A x))
  (algebraMap A (FractionRing A) (D a) * algebraMap A (FractionRing A) b -
    algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (D b)) /
      algebraMap A (FractionRing A) b ^ 2

/-- The quotient rule does not depend on the representation of the fraction. -/
theorem fracDerFun_div (D : Derivation R A A) (a b : A) (hb : b ≠ 0) :
    fracDerFun D (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
      (algebraMap A (FractionRing A) (D a) * algebraMap A (FractionRing A) b -
        algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (D b)) /
          algebraMap A (FractionRing A) b ^ 2 := by
  set x : FractionRing A := algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b
    with hx
  obtain ⟨hd, hcd⟩ := Classical.choose_spec
    (Classical.choose_spec (IsFractionRing.div_surjective A x))
  set c := Classical.choose (IsFractionRing.div_surjective A x) with hc
  set d := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective A x)) with hdd
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hd0 : algebraMap A (FractionRing A) d ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact nonZeroDivisors.ne_zero hd
  have hb0 : algebraMap A (FractionRing A) b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact hb
  have h1 : algebraMap A (FractionRing A) c * algebraMap A (FractionRing A) b =
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) d := by
    have := hcd
    rw [hx, div_eq_div_iff hd0 hb0] at this
    exact this
  have h1A : c * b = a * d := by
    apply hinj
    rw [map_mul, map_mul, h1]
  have h2 := congrArg (fun p => algebraMap A (FractionRing A) (D p)) h1A
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at h2
  change (algebraMap A (FractionRing A) (D c) * algebraMap A (FractionRing A) d -
    algebraMap A (FractionRing A) c * algebraMap A (FractionRing A) (D d)) /
      algebraMap A (FractionRing A) d ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hd0) (pow_ne_zero 2 hb0)]
  linear_combination (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) d) * h2 -
    (algebraMap A (FractionRing A) (D b) * algebraMap A (FractionRing A) d +
      algebraMap A (FractionRing A) (D d) * algebraMap A (FractionRing A) b) * h1

/-- The extension of a derivation of a domain to its fraction field by the quotient rule. -/
def fracDer (D : Derivation R A A) : Derivation R (FractionRing A) (FractionRing A) where
  toLinearMap :=
    { toFun := fracDerFun D
      map_add' := by
        intro x y
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
        obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective A y
        have hinj := IsFractionRing.injective A (FractionRing A)
        have hb1 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hd1 : d ≠ 0 := nonZeroDivisors.ne_zero hd
        have hb0 : algebraMap A (FractionRing A) b ≠ 0 := by
          rwa [Ne, map_eq_zero_iff _ hinj]
        have hd0 : algebraMap A (FractionRing A) d ≠ 0 := by
          rwa [Ne, map_eq_zero_iff _ hinj]
        have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b +
            algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) d =
            algebraMap A (FractionRing A) (a * d + b * c) /
              algebraMap A (FractionRing A) (b * d) := by
          rw [div_add_div _ _ hb0 hd0]
          simp only [map_add, map_mul]
        rw [hsum, fracDerFun_div D _ _ (mul_ne_zero hb1 hd1), fracDerFun_div D _ _ hb1,
          fracDerFun_div D _ _ hd1]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
        field_simp
        ring
      map_smul' := by
        intro r x
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
        have hb1 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hsm : r • (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
            algebraMap A (FractionRing A) (algebraMap R A r * a) /
              algebraMap A (FractionRing A) b := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A (FractionRing A), map_mul,
            mul_div_assoc]
        rw [hsm, fracDerFun_div D _ _ hb1, fracDerFun_div D _ _ hb1]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
          add_zero, map_mul, RingHom.id_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R A (FractionRing A)]
        ring }
  map_one_eq_zero' := by
    change fracDerFun D 1 = 0
    have h := fracDerFun_div D (1 : A) 1 one_ne_zero
    simpa using h
  leibniz' := by
    intro x y
    change fracDerFun D (x * y) = x • fracDerFun D y + y • fracDerFun D x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective A y
    have hinj := IsFractionRing.injective A (FractionRing A)
    have hb1 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hd1 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hb0 : algebraMap A (FractionRing A) b ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    have hd0 : algebraMap A (FractionRing A) d ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    have hprod : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b *
        (algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) d) =
        algebraMap A (FractionRing A) (a * c) / algebraMap A (FractionRing A) (b * d) := by
      rw [div_mul_div_comm]
      simp only [map_mul]
    rw [hprod, fracDerFun_div D _ _ (mul_ne_zero hb1 hd1), fracDerFun_div D _ _ hb1,
      fracDerFun_div D _ _ hd1]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp
    ring

end FracDer

/-- A derivation of a field `K` over some base ring, regarded as a `ℤ`-derivation of `K`. -/
def intDer {R K : Type*} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K) :
    Derivation ℤ K K where
  toLinearMap := D.toLinearMap.toAddMonoidHom.toIntLinearMap
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- The rational function field `K(x)`, as the fraction field of `K[x]`. -/
abbrev RatFn (K : Type*) [Field K] : Type _ := FractionRing K[X]

/-- The variable `x` of `K(x)`. -/
def ratVar (K : Type*) [Field K] : RatFn K := algebraMap K[X] (RatFn K) X

/-- The derivation `d/dx` of `K(x)` over `K`. -/
def ratDeriv (K : Type*) [Field K] : Derivation K (RatFn K) (RatFn K) :=
  fracDer (Polynomial.derivative' (R := K))

/-! ## 2. Picard–Vessiot extensions (copied from `P2PVDefs`)

The paper uses Definition 2.18 of Crespo–Hajto–Mohseni without assuming that the field of
constants is algebraically closed: a fundamental matrix whose entries generate the extension, and
no new constants. The differential Galois group consists of the automorphisms that fix the base and
commute with every derivation. -/

section PicardVessiot

variable {ι : Type*}

/-- The constants of a family `δ` of derivations of a field `L`. -/
def pvConstants {L : Type*} [Field L] (δ : ι → Derivation ℤ L L) : Subfield L where
  carrier := {x | ∀ i, δ i x = 0}
  mul_mem' := by
    intro a b ha hb i
    simp [Derivation.leibniz, ha i, hb i]
  one_mem' := by
    intro i
    exact (δ i).map_one_eq_zero
  add_mem' := by
    intro a b ha hb i
    simp [ha i, hb i]
  zero_mem' := by
    intro i
    simp
  neg_mem' := by
    intro a ha i
    simp [ha i]
  inv_mem' := by
    intro a ha i
    by_cases h : a = 0
    · simp [h]
    · have h1 : δ i (a * a⁻¹) = 0 := by
        rw [mul_inv_cancel₀ h]
        exact (δ i).map_one_eq_zero
      rw [Derivation.leibniz, ha i, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left h

/-- The differential Galois group of `L/F` for the derivations `δ`: the `F`-automorphisms of `L`
that commute with every `δ i`. -/
def diffGaloisGroup (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (δ : ι → Derivation ℤ L L) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ i x, σ (δ i x) = δ i (σ x)}
  mul_mem' := by
    intro σ τ hσ hτ i x
    simp only [AlgEquiv.mul_apply]
    rw [hτ i x, hσ i (τ x)]
  one_mem' := by
    intro i x
    rfl
  inv_mem' := by
    intro σ hσ i x
    apply σ.injective
    rw [hσ i (σ⁻¹ x)]
    simp only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

/-- `L/F` is a Picard–Vessiot extension for the linear system `δ i Y = A i * Y`,
`A i ∈ M_n(F)`: `F` is stable under the derivations, the system has a fundamental matrix
`Y ∈ GL_n(L)` whose entries generate `L` over `F`, and every constant of `L` lies in `F`. -/
structure IsPicardVessiot {n : Type*} [Fintype n] [DecidableEq n]
    (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (δ : ι → Derivation ℤ L L) (A : ι → Matrix n n F) : Prop where
  /-- `F` is a differential subfield of `L`. -/
  stable : ∀ i (a : F), δ i (algebraMap F L a) ∈ (algebraMap F L).range
  /-- A fundamental matrix of solutions whose entries generate `L` over `F`. -/
  fund : ∃ Y : Matrix n n L, IsUnit Y.det ∧
    (∀ i, Y.map (fun x => δ i x) = (A i).map (algebraMap F L) * Y) ∧
    IntermediateField.adjoin F (Set.range fun p : n × n => Y p.1 p.2) = ⊤
  /-- No new constants. -/
  no_new_constants : ∀ x : L, (∀ i, δ i x = 0) → x ∈ (algebraMap F L).range

end PicardVessiot

/-! ## 3. The model on the periodic cube (section 2) -/

/-- The periodic cube `Λ_L = (ℤ/Lℤ)³` (eq:model-lattice). -/
abbrev Torus (L : ℕ) : Type := Fin 3 → ZMod L

/-- The nearest-neighbour graph `G = (Λ_L, E_G)`: `{i, j} ∈ E_G` when `i` and `j` agree in two
coordinates and differ by `±1` modulo `L` in the third. -/
def torusGraph (L : ℕ) : SimpleGraph (Torus L) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i : Fin 3, (∀ j, j ≠ i → x j = y j) ∧ y i = x i + 1

instance (L : ℕ) : DecidableRel (torusGraph L).Adj := fun x y ↦ by
  dsimp [torusGraph, SimpleGraph.fromRel]
  infer_instance

/-- The partition function `Z_V(K, h) = Σ_σ exp(K Σ_{{i,j} ∈ E_G} σ_i σ_j + h Σ_i σ_i)`
(eq:model-partition), the spins being `σ_i = ±1`. -/
def torusPartitionFn (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  ∑ σ : Torus L → ℤˣ, Real.exp (K * ∑ e ∈ (torusGraph L).edgeFinset,
      Sym2.lift ⟨fun i j ↦ ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e +
    h * ∑ i, ((σ i : ℤ) : ℝ))

/-- The finite-volume pressure `ψ_V = V⁻¹ log Z_V`, `V = L³` (eq:model-pressure). -/
def finitePressure (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  Real.log (torusPartitionFn L K h) / (L : ℝ) ^ 3

/-- The coupling `K = -¼ log y` with `y = e^{-4K}` (eq:physicalcoords). -/
def couplingOf (y : ℝ) : ℝ := -(1 / 4) * Real.log y

/-- The pressure `ψ_3D(y, h) = lim_{L → ∞} ψ_{L³}(y, h)` (eq:model-limit), as a function of
`y = e^{-4K}` and `h`. -/
def pressure3D (y h : ℝ) : ℝ :=
  limUnder atTop fun L : ℕ ↦ finitePressure (L + 1) (couplingOf y) h

/-- The magnetization per spin `m(y, h) = ∂_h ψ_3D(y, h)` (eq:magnetization). -/
def magnetization (y h : ℝ) : ℝ := deriv (fun h' ↦ pressure3D y h') h

/-- The spontaneous magnetization `m_sp(y) = lim_{h ↓ 0} m(y, h)`
(eq:spontaneous-magnetization). -/
def spontaneousMag (y : ℝ) : ℝ := limUnder (𝓝[>] 0) (magnetization y)

/-! ## 4. The polynomials `Q_G(t, y)` and the coefficients `H_m[Q]` (sections 2 and 3) -/

section Graphs

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `e_G(S)`: the number of edges of `G` with both endpoints in `S`. -/
def edgesIn (G : SimpleGraph Λ) [DecidableRel G.Adj] (S : Finset Λ) : ℕ :=
  (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card

/-- The normalized partition function `Q_G(t, y) = Σ_{S ⊆ Λ} t^{|S|} y^{3|S| - e_G(S)}`
(eq:Qdef), a polynomial in `t` with coefficients in `ℤ[y]` (`S` is the set of minus spins). -/
def Qpoly (G : SimpleGraph Λ) [DecidableRel G.Adj] : (ℤ[X])[X] :=
  ∑ S : Finset Λ,
    (C ((X : ℤ[X]) ^ (3 * S.card - edgesIn G S)) : (ℤ[X])[X]) * (X : (ℤ[X])[X]) ^ S.card

end Graphs

/-- `Q_V(t, y)` on the periodic cube `Λ_L`. -/
def QV (L : ℕ) [NeZero L] : (ℤ[X])[X] := Qpoly (torusGraph L)

/-- `H_m[Q] = [t^m] DQ/Q`, `D = t ∂_t` (eq:Hdef), for `Q` with `Q(0) = 1`: the quotient is taken
in `R⟦t⟧`. -/
def logDerivCoeff {R : Type*} [CommRing R] (Q : R[X]) (m : ℕ) : R :=
  PowerSeries.coeff m (((X * derivative Q : R[X]) : R⟦X⟧) *
    PowerSeries.invOfUnit (Q : R⟦X⟧) 1)

/-- The normalized Newton sum on the cube of side `L`, `-V⁻¹ H_m[Q_V] ∈ ℚ[y]` (eq:newton). -/
def newtonSum (L : ℕ) [NeZero L] (m : ℕ) : ℚ[X] :=
  -(((L : ℚ) ^ 3)⁻¹ • (logDerivCoeff (QV L) m).map (Int.castRingHom ℚ))

/-- The normalized Newton sum `G_m(y)` (eq:newton), on the cube of side `2m + 1`; theorem `C3`
says that every side `L > 2m` gives the same polynomial. -/
def G (m : ℕ) : ℚ[X] := newtonSum (2 * m + 1) m

/-- The series `f(t, y) = -Σ_{m ≥ 1} G_m(y) t^m/m` (eq:newton). -/
def fSeries : (ℚ[X])⟦X⟧ := PowerSeries.mk fun m ↦ -(((m : ℚ)⁻¹) • G m)

/-- `C_n(y) = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) G_m(y)` (eq:divisibility). -/
def Cpoly (n : ℕ) : ℚ[X] :=
  C ((Nat.choose (2 * n) n : ℚ) / 2) +
    ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : ℚ) • G m

/-- `B_n(y) = C_n(y)/(1 - y)^n` (eq:degree), computed as `(-1)^n` times the quotient of `C_n` by
the monic polynomial `(y - 1)^n`. Theorem `C8` says that the division is exact. -/
def Bpoly (n : ℕ) : ℚ[X] := (-1) ^ n * (Cpoly n /ₘ (X - 1) ^ n)

/-- The generating function `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` (eq:Bndef). -/
def calF : (ℚ[X])⟦X⟧ := PowerSeries.mk fun n ↦ ((n : ℚ)⁻¹) • Bpoly n

/-- The generating function `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` (eq:Bndef). -/
def calB : (ℚ[X])⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else Bpoly n

/-! ## 5. The Kummer construction (section 3.1) -/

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

/-- `L_G = k(z_v : v ∈ Λ)` (eq:kummer-fields), with algebraically independent `z_v`; the paper
takes `k = k₀ = ℚ(ζ₇)(t, y)`. -/
abbrev KummerField : Type _ := FractionRing (MvPolynomial Λ k)

variable {Λ}

/-- The generator `z_v` of `L_G`. -/
def zVar (v : Λ) : KummerField k Λ :=
  algebraMap (MvPolynomial Λ k) (KummerField k Λ) (MvPolynomial.X v)

variable (Λ) in
/-- `E_G^* = k(u_v : v ∈ Λ)`, `u_v = z_v⁷` (eq:kummer-fields). -/
def KummerBaseField : IntermediateField k (KummerField k Λ) :=
  IntermediateField.adjoin k (Set.range fun v : Λ ↦ zVar k v ^ 7)

/-- The Euler derivation `δ_v = z_v ∂/∂z_v` of `L_G` (eq:kummer-euler), which is `7 u_v ∂/∂u_v`
on `E_G^*` (eq:vertex-system). -/
def eulerDer (v : Λ) : Derivation k (KummerField k Λ) (KummerField k Λ) :=
  fracDer ((MvPolynomial.X v : MvPolynomial Λ k) • MvPolynomial.pderiv v)

variable (Λ) in
/-- The matrix `P_v` of (eq:vertex-system): `(P_v)_{ij} = 1_{i = j = v}`. -/
def vertexMatrix (F : Type*) [Zero F] [One F] [DecidableEq Λ] (v : Λ) : Matrix Λ Λ F :=
  Matrix.of fun i j ↦ if i = v ∧ j = v then 1 else 0

variable [Fintype Λ] [DecidableEq Λ]

/-- The product `Φ_G(t, y, z) = ∏_v (1 + t y³ z_v^{-d_v}) ∏_{{v,w} ∈ E_G} (1 + z_v + z_w +
y⁻¹ z_v z_w)` (eq:incidence-product), `d_v` the degree of `v`, at values `t, y ∈ k`. -/
def incidenceProduct (G : SimpleGraph Λ) [DecidableRel G.Adj] (t y : k) : KummerField k Λ :=
  (∏ v, (1 + algebraMap k (KummerField k Λ) (t * y ^ 3) * zVar k v ^ (-(G.degree v : ℤ)))) *
    ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun v w ↦ 1 + zVar k v + zVar k w +
      algebraMap k (KummerField k Λ) y⁻¹ * zVar k v * zVar k w, fun _ _ ↦ by ring⟩ e

/-- The polynomial `Π_d(X) = ∏_{j=1}^{d} (1 - X²/j²)`. -/
def projectorPoly (d : ℕ) : k[X] :=
  ∏ j ∈ Finset.Icc 1 d, (1 - C (((j : k) ^ 2)⁻¹) * X ^ 2)

/-- The differential projector `∏_{v ∈ Λ} ∏_{j=1}^{d_v} (1 - δ_v²/j²)` of (eq:vertex-projector)
(the factors commute). -/
def vertexProjector (G : SimpleGraph Λ) [DecidableRel G.Adj] :
    Module.End k (KummerField k Λ) :=
  ((Finset.univ : Finset Λ).toList.map fun v ↦
    aeval ((eulerDer k v : Derivation k (KummerField k Λ) (KummerField k Λ)) :
      Module.End k (KummerField k Λ)) (projectorPoly k (G.degree v))).prod

end Kummer

/-! ## 6. The field `E = ℚ(y)` and the cyclotomic norms (section 3.2) -/

/-- `E = ℚ(y)`. -/
abbrev Ey : Type := RatFn ℚ

/-- The variable `y ∈ E`. -/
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

/-- `𝒞_m[Q](t, y) = ∏_{d ∣ m} Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)` (eq:Cm). -/
def cycNorm (Q : Ey[X]) (m : ℕ) : RatFn Ey := ∏ d ∈ m.divisors, cycFactor Q d

/-! ## 7. Spin reversal and the magnetic coordinate (section 4.1) -/

/-- The variable `t ∈ E(t)`. -/
def tE : RatFn Ey := ratVar Ey

/-- `u = (1 - t)/(1 + t)`. -/
def uE : RatFn Ey := (1 - tE) / (1 + tE)

/-- `ξ = (1 - y) t/(1 + t)²` (eq:magnetic-coordinates). -/
def xiE : RatFn Ey := algebraMap Ey (RatFn Ey) (1 - yE) * tE / (1 + tE) ^ 2

/-- The subfield `E(ξ)` of `E(t)`. -/
abbrev xiField : IntermediateField Ey (RatFn Ey) := IntermediateField.adjoin Ey {xiE}

/-- The derivation `∂_ξ = (1 + t)³/((1 - y)(1 - t)) ∂_t` of `E(t)` (eq:magnetic-derivation). -/
def dXi :=
  intDer (((1 + tE) ^ 3 / (algebraMap Ey (RatFn Ey) (1 - yE) * (1 - tE))) • ratDeriv Ey)

/-! ## 8. Folded norm and trace (section 4.1) -/

/-- The finite `E`-algebra `A_V = E[Z]/(Q_V(Z, y))`. -/
abbrev AV (L : ℕ) [NeZero L] : Type := AdjoinRoot (QE L)

/-- `α = (2 + Z + Z⁻¹)/(1 - y) ∈ A_V` (`Z⁻¹` is the inverse of the class of `Z`; theorem `C6`
says that it exists). -/
def alphaV (L : ℕ) [NeZero L] : AV L :=
  algebraMap Ey (AV L) (1 - yE)⁻¹ *
    (2 + AdjoinRoot.root (QE L) + Ring.inverse (AdjoinRoot.root (QE L)))

/-- `B_{V,n}(y) = (2V)⁻¹ Tr_{A_V/E}(α^n)` (eq:fold). -/
def BV (L : ℕ) [NeZero L] (n : ℕ) : Ey :=
  (2 * (L : Ey) ^ 3)⁻¹ * Algebra.trace Ey (AV L) (alphaV L ^ n)

/-- `Nm(1 - ξα)` as a polynomial in `ξ`: the norm of `1 - ξ ⊗ α` over `E[ξ]`. -/
def foldNormPoly (L : ℕ) [NeZero L] : Ey[X] :=
  Algebra.norm Ey[X] (1 - (X : Ey[X]) ⊗ₜ[Ey] alphaV L)

/-- The formal expansion of `𝓕_V(ξ, y) = -(2V)⁻¹ log Nm(1 - ξα)` (eq:Fnorm). -/
def calFV (L : ℕ) [NeZero L] : Ey⟦X⟧ :=
  -((2 * (L : Ey) ^ 3)⁻¹ • PowerSeries.logOf (foldNormPoly L : Ey⟦X⟧))

/-- The formal expansion of `𝓑_V(ξ, y) = (2V)⁻¹ Tr(ξα/(1 - ξα))` (eq:Bresolvent), the trace being
taken over `E⟦ξ⟧`. -/
def calBV (L : ℕ) [NeZero L] : Ey⟦X⟧ :=
  (2 * (L : Ey) ^ 3)⁻¹ • Algebra.trace Ey⟦X⟧ (Ey⟦X⟧ ⊗[Ey] AV L)
    (((PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L) *
      Ring.inverse (1 - (PowerSeries.X : Ey⟦X⟧) ⊗ₜ[Ey] alphaV L))

/-- The series `ξ(t) = (1 - y) t/(1 + t)²` in `E⟦t⟧`. -/
def xiSeries : Ey⟦X⟧ :=
  PowerSeries.C (1 - yE) * PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

/-! ## 9. Real values (sections 5 to 7) -/

/-- `B_n(y)` at a real `y`. -/
def Bval (n : ℕ) (y : ℝ) : ℝ := aeval y (Bpoly n)

/-- `ξ = (1 - y)/(4 cosh² h)` (eq:physxi). -/
def xiOf (y h : ℝ) : ℝ := (1 - y) / (4 * Real.cosh h ^ 2)

/-- The truncated pressure `ψ^{[N]}(y, h)`: the right-hand side of (eq:field) with the sum
stopped at `n = N`. -/
def truncatedPressure (N : ℕ) (y h : ℝ) : ℝ :=
  Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
    ∑ n ∈ Finset.Icc 1 N, Bval n y / n * xiOf y h ^ n

/-- The moments `m_n(y) = 2 ξ₀^n B_n(y)`, `ξ₀ = (1 - y)/4` (eq:bulk-moments). -/
def moment (n : ℕ) (y : ℝ) : ℝ := 2 * ((1 - y) / 4) ^ n * Bval n y

/-- `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` at real arguments. -/
def calBval (y ξ : ℝ) : ℝ := ∑' n : ℕ, Bval (n + 1) y * ξ ^ (n + 1)

/-- The kernel `𝓚(y, u) = 2u/(1 - u²) 𝓑((1 - u²) ξ₀, y)`, `0 < u < 1`
(eq:regularized-kernel). -/
def kernel (y u : ℝ) : ℝ := 2 * u / (1 - u ^ 2) * calBval y ((1 - u ^ 2) * ((1 - y) / 4))

/-- The holomorphic function `f_y(t) = f(t, y) = -Σ_{m ≥ 1} G_m(y) t^m/m` on the Lee–Yang disk
(section 6.3). -/
def fy (y : ℝ) (t : ℂ) : ℂ := ∑' m : ℕ, -((aeval y (G (m + 1)) : ℝ) : ℂ) / (m + 1) * t ^ (m + 1)

/-- The Taylor series at `0` of a function `F : ℂ → ℂ`. -/
def taylorAtZero (F : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ iteratedDeriv m F 0 / (m.factorial : ℂ)

/-- An exact representation of the normalized pressure at `y` (theorem `thm:pressure-uniqueness`):
a function analytic at `0` that agrees with `ψ_3D(y, h) - 3K - h` at `t = e^{-2h}` for arbitrarily
large fields. -/
def IsExactRepresentation (y : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F 0 ∧ ∃ᶠ h : ℝ in atTop,
    F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)

/-- `M_F(t) = 1 - 2 t F'(t)` (section 6.4). -/
def magnetizationOf (F : ℂ → ℂ) (t : ℂ) : ℂ := 1 - 2 * t * deriv F t

/-- `F` is admissible (eq:scalar-positivity): holomorphic on the disk, `F(0) = 0`,
`Re M_F ≥ 0` on the disk, and `0 ≤ M_F(s) ≤ 1` (in particular real) for `0 < s < 1`. -/
structure IsAdmissible (F : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ F (ball 0 1)
  map_zero : F 0 = 0
  re_nonneg : ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (magnetizationOf F t).re
  real_unit : ∀ s : ℝ, 0 < s → s < 1 →
    (magnetizationOf F s).im = 0 ∧ 0 ≤ (magnetizationOf F s).re ∧ (magnetizationOf F s).re ≤ 1

/-- The hypotheses (eq:boundary-contraction) and (eq:boundary-identification) on a layer update
`R_t` of the closed ball `D_X` of radius `1/4` of a complex Banach space and a readout `c_t`. -/
structure BoundaryData {X : Type*} [NormedAddCommGroup X] (y : ℝ) (R : ℂ → X → X)
    (c : ℂ → X → ℂ) : Prop where
  maps_ball : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U : X, ‖U‖ ≤ 1 / 4 → ‖R t U‖ ≤ 1 / 4
  contraction : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U W : X, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 →
    ‖R t U - R t W‖ ≤ 1 / 2 * ‖U - W‖
  lipschitz : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ∀ U W : X, ‖U‖ ≤ 1 / 4 → ‖W‖ ≤ 1 / 4 →
    ‖c t U - c t W‖ ≤ ‖U - W‖
  physical : ∀ t : ℂ, ‖t‖ < 1 / 32 → ∀ U : X, ‖U‖ ≤ 1 / 4 → U = R t U → c t U = fy y t

/-! ## 10. Differential transcendence (appendix G) -/

/-- `E₀ = ℂ((y))`. -/
abbrev E0 : Type := LaurentSeries ℂ

/-- The coefficient map `ℚ[y] → ℂ((y))`. -/
def toE0 : ℚ[X] →+* E0 :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp
    ((Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ)))

/-- A series `G ∈ E₀⟦ξ⟧` is differentially algebraic over `E₀(ξ)` with respect to `∂_ξ`: a
nonzero polynomial with coefficients in `E₀[ξ]` in `G, ∂_ξ G, ∂_ξ² G, …` vanishes. -/
def IsDiffAlgebraic (Gs : E0⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ E0[X], P ≠ 0 ∧
    MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
      (fun k ↦ (⇑(PowerSeries.derivative (R := E0)))^[k] Gs) P = 0


/-! ## 11. Multiaffine polynomials and the edge operator (section 5) -/

/-- A polynomial in the vertex fugacities is multiaffine: every monomial has degree at most one in
each `t_i`. -/
def IsMultiaffine {σ : Type*} (P : MvPolynomial σ ℂ) : Prop := ∀ m ∈ P.support, ∀ i : σ, m i ≤ 1

/-- The substitution `t_i = t_j = 0`. -/
def zeroAt {σ : Type*} [DecidableEq σ] (i j : σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  MvPolynomial.aeval fun k ↦ if k = i ∨ k = j then 0 else MvPolynomial.X k

/-- The operator `v^{(θ_i - θ_j)²}`, `θ_k = t_k ∂/∂t_k`: it multiplies the monomial `𝐭^m` by
`v^{(m_i - m_j)²}` (eq:thermal-evolution). -/
def edgeOperator {σ : Type*} (v : ℂ) (i j : σ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (v ^ ((m i : ℤ) - m j).natAbs ^ 2 * P.coeff m)

/-! ## 12. Other fields of constants and the kernel germ (appendix G) -/

/-- A series `G ∈ K⟦ξ⟧` over a field `K` is differentially algebraic over `K(ξ)` with respect to
`∂_ξ`: a nonzero polynomial with coefficients in `K[ξ]` (denominators cleared) in
`G, ∂_ξ G, ∂_ξ² G, …` vanishes. For `K = E₀` this is `IsDiffAlgebraic`. -/
def IsDiffAlgebraicOver {K : Type*} [Field K] (Gs : K⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ K[X], P ≠ 0 ∧
    MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
      (fun k ↦ (⇑(PowerSeries.derivative (R := K)))^[k] Gs) P = 0

/-- The coefficient map `ℚ[y] → ℂ(y)`, `y ↦ y`. -/
def toRatFnC : ℚ[X] →+* RatFn ℂ :=
  (algebraMap ℂ[X] (RatFn ℂ)).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ))

/-- The specialization `ℚ[y] → K`, `y ↦ y₀`. -/
def specAt {K : Type*} [Field K] [Algebra ℚ K] (y₀ : K) : ℚ[X] →+* K :=
  (Polynomial.aeval y₀ : ℚ[X] →ₐ[ℚ] K).toRingHom

/-- The formal germ at `u = 1` of the integral kernel `𝒦(y, u)` of (eq:Kpressure), as a power
series in `v = u - 1` with coefficients in `ℚ[y]` (eq:regularized-kernel). With `ξ₀ = (1 - y)/4`
and `m_n = 2 ξ₀^n B_n`, `𝒦 = 2u 𝓑(ξ₀(1 - u²), y)/(1 - u²) = u Σ_{n ≥ 1} m_n (1 - u²)^{n-1}`, and
`1 - u² = -v(2 + v)`; this is the function `kernel` of section 6 expanded at `u = 1`. -/
def kernelGerm : (ℚ[X])⟦X⟧ :=
  (1 + PowerSeries.X) *
    (PowerSeries.mk fun j ↦ 2 * (C (1 / 4 : ℚ) * (1 - X)) ^ (j + 1) * Bpoly (j + 1)).subst
      (-(PowerSeries.X * (2 + PowerSeries.X)) : (ℚ[X])⟦X⟧)

/-- The Taylor series at `c` of a function `F : ℂ → ℂ`, a power series in `ξ - c`. -/
def taylorAt (c : ℂ) (F : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ iteratedDeriv m F c / (m.factorial : ℂ)

/-- The sum `Σ_n g_n ξ^n` of a power series `G = Σ_n g_n ξ^n` at `ξ`. -/
def powerSeriesSum (G : ℂ⟦X⟧) (ξ : ℂ) : ℂ := ∑' n, PowerSeries.coeff n G * ξ ^ n

/-! ## 13. Representation classes (appendix G)

The paper describes the angular integrals in two conventions: branches holomorphic jointly in `ξ`
and the angular variables near the fixed torus, or a common iterated Laurent series field in the
angular variables; it says that both permit differentiation with respect to `ξ` and integration by
parts in each angular variable. The definitions take these two properties as the interface: a field
of germs `𝒦` over the field `E` of constants, and for each torus dimension `m` a convention
`TorusIntegral 𝒦 m` with its residue `Res_z`. -/

universe u

/-- `g ∈ K` is D-finite over the subfield `F` for the derivation `δ`: it satisfies a nontrivial
homogeneous linear differential equation with coefficients in `F`. -/
def IsDFiniteOver {k K : Type*} [Field k] [Field K] [Algebra k K] (δ : Derivation k K K)
    (F : IntermediateField k K) (g : K) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → F), p ≠ 0 ∧ ∑ j, (p j : K) * (⇑δ)^[j] g = 0

/-- A field of germs in `ξ` over the field `E` of constants: a field `K ⊇ E` with an `E`-linear
derivation `∂_ξ` and the coordinate `ξ`, `∂_ξ ξ = 1`. The constants of `K` may be larger than `E`
("constants of integration may be adjoined as constants"). -/
structure GermField (E : Type u) [Field E] where
  /-- The germs. -/
  K : Type u
  /-- They form a field. -/
  [field : Field K]
  /-- The elements of `E` are constants. -/
  [algebra : Algebra E K]
  /-- The derivation `∂_ξ`. -/
  d : Derivation E K K
  /-- The coordinate `ξ`. -/
  x : K
  /-- `∂_ξ ξ = 1`. -/
  d_x : d x = 1

attribute [instance] GermField.field GermField.algebra

/-- The subfield `E(ξ)` of a field of germs. -/
def germRat {E : Type u} [Field E] (𝒦 : GermField E) : IntermediateField E 𝒦.K :=
  IntermediateField.adjoin E {𝒦.x}

/-- A convention for angular integrals over the torus `𝕋^m`: integrands `H` (a domain over `E`)
with the coordinates `ξ` (index `none`) and `z_1, …, z_m` (invertible), the commuting partial
derivatives, and the residue `Res_z : H → K` (the coefficient of `(z_1 ⋯ z_m)⁻¹`), which is linear
over `E[ξ]`, commutes with `∂_ξ` and kills every `∂_{z_j}`-derivative (integration by parts). -/
structure TorusIntegral {E : Type u} [Field E] (𝒦 : GermField E) (m : ℕ) where
  /-- The integrands. -/
  H : Type u
  /-- They form a commutative ring. -/
  [ring : CommRing H]
  /-- The ring of integrands has no zero divisors. -/
  [domain : IsDomain H]
  /-- The elements of `E` are constant integrands. -/
  [algebra : Algebra E H]
  /-- The coordinates: `ξ` (index `none`) and `z_1, …, z_m`. -/
  v : Option (Fin m) → H
  /-- The partial derivatives `∂_ξ`, `∂_{z_1}, …, ∂_{z_m}`. -/
  D : Option (Fin m) → Derivation E H H
  /-- `∂_i v_j = δ_{ij}`. -/
  D_v : ∀ i j, D i (v j) = if i = j then 1 else 0
  /-- The partial derivatives commute. -/
  D_comm : ∀ i j h, D i (D j h) = D j (D i h)
  /-- The angular variables are invertible. -/
  isUnit_z : ∀ j, IsUnit (v (some j))
  /-- The residue `Res_z`. -/
  res : H →ₗ[E] 𝒦.K
  /-- `Res_z (ξ h) = ξ Res_z h`. -/
  res_xi : ∀ h, res (v none * h) = 𝒦.x * res h
  /-- Differentiation with respect to the parameter. -/
  res_dxi : ∀ h, res (D none h) = 𝒦.d (res h)
  /-- Integration by parts: the residue of a `z_j`-derivative is zero. -/
  res_dz : ∀ j h, res (D (some j) h) = 0

attribute [instance] TorusIntegral.ring TorusIntegral.domain TorusIntegral.algebra

section Torus

variable {E : Type u} [Field E] {𝒦 : GermField E} {m : ℕ} (S : TorusIntegral 𝒦 m)

/-- The normalized angular integral `⟨Φ⟩_m = ∫_{𝕋^m} Φ ∏_j dz_j/(2πi z_j)`, the residue of
`Φ/(z_1 ⋯ z_m)`. -/
def torusMean (Φ : S.H) : 𝒦.K :=
  S.res (Φ * ∏ j, Ring.inverse (S.v (some j)))

/-- The mixed derivative `∂_ξ^{a_ξ} ∂_{z_1}^{a_1} ⋯ ∂_{z_m}^{a_m}`. -/
def mixedDeriv (a : Option (Fin m) → ℕ) : Module.End E S.H :=
  (S.D none).toLinearMap ^ a none *
    ((List.finRange m).map fun j ↦ (S.D (some j)).toLinearMap ^ a (some j)).prod

/-- The subfield `E(ξ, z_1, …, z_m)` of the field of fractions of the integrands. -/
def angularRat : IntermediateField E (FractionRing S.H) :=
  IntermediateField.adjoin E (Set.range fun i ↦ algebraMap S.H (FractionRing S.H) (S.v i))

/-- Joint D-finiteness (eq:periods): the mixed partial derivatives of `Φ` span a finite-dimensional
vector space over `E(ξ, z)`. -/
def IsJointDFinite (Φ : S.H) : Prop :=
  FiniteDimensional (angularRat S) (Submodule.span (angularRat S)
    (Set.range fun a ↦ algebraMap S.H (FractionRing S.H) (mixedDeriv S a Φ)))

/-- The integrand `P` is algebraic over `E(ξ, z)`; rational functions are the case of degree one. -/
def IsAlgebraicIntegrand (P : S.H) : Prop :=
  IsAlgebraic (angularRat S) (algebraMap S.H (FractionRing S.H) P)

/-- `Λ` is a branch of `log P`: `P ≠ 0` and `∂_v Λ = ∂_v P/P` for `v = ξ, z_1, …, z_m`. -/
def IsLogBranch (Λ P : S.H) : Prop :=
  P ≠ 0 ∧ ∀ i, P * S.D i Λ = S.D i P

end Torus

section Classes

variable {E : Type u} [Field E] (𝒦 : GermField E)

/-- The periods (eq:periods): the angular integrals of jointly D-finite integrands, over tori of
every dimension. -/
def torusPeriods : Set 𝒦.K :=
  {I | ∃ (m : ℕ) (S : TorusIntegral 𝒦 m) (Φ : S.H), IsJointDFinite S Φ ∧ I = torusMean S Φ}

/-- The classical class `𝒪`: the finite expressions `A + Σ_ℓ c_ℓ ⟨log P_ℓ⟩_{m_ℓ}` with `A` D-finite
in `ξ`, `c_ℓ ∈ E` and `P_ℓ` rational or algebraic over `E(ξ, z)`; `Λ_ℓ` is the branch of
`log P_ℓ`. -/
def classO : Set 𝒦.K :=
  {G | ∃ (A : 𝒦.K) (N : ℕ) (c : Fin N → E) (m : Fin N → ℕ) (S : ∀ l, TorusIntegral 𝒦 (m l))
      (P Λ : ∀ l, (S l).H),
    IsDFiniteOver 𝒦.d (germRat 𝒦) A ∧
      (∀ l, IsAlgebraicIntegrand (S l) (P l) ∧ IsLogBranch (S l) (Λ l) (P l)) ∧
      G = A + ∑ l, c l • torusMean (S l) (Λ l)}

/-- The generalized class `𝒢_H`: finite sums and products of periods with coefficients in `E(ξ)`,
that is, the `E(ξ)`-algebra generated by the periods. -/
def classGH : Subalgebra (germRat 𝒦) 𝒦.K :=
  Algebra.adjoin (germRat 𝒦) (torusPeriods 𝒦)

/-- Composition of germs `a(s) ↦ a(b(ξ))`, defined on a subalgebra of the germs in `s` that
contains `s` and is stable under `d/ds`: a homomorphism of `E`-algebras satisfying the chain rule
`∂_ξ (a ∘ b) = (a' ∘ b) ∂_ξ b`, where `b` is the image of the coordinate `s`. -/
structure GermComp (𝒦₁ 𝒦₂ : GermField E) where
  /-- The germs that can be composed. -/
  dom : Subalgebra E 𝒦₁.K
  /-- The coordinate `s` can be composed. -/
  x_mem : 𝒦₁.x ∈ dom
  /-- The domain is stable under `d/ds`. -/
  d_mem : ∀ a ∈ dom, 𝒦₁.d a ∈ dom
  /-- The composition `a ↦ a ∘ b`. -/
  map : dom →ₐ[E] 𝒦₂.K
  /-- The chain rule. -/
  chain : ∀ a : dom, 𝒦₂.d (map a) = map ⟨𝒦₁.d a, d_mem a a.2⟩ * 𝒦₂.d (map ⟨𝒦₁.x, x_mem⟩)

/-- The generalized class `𝒢_DA`: the smallest family of sets of germs, one for each field of germs
over `E`, that contains the periods and the elements of `E(ξ)` and is closed under the arithmetic
operations (including division by nonzero elements), adjunction of algebraic elements,
differentiation, antidifferentiation (every antiderivative, so constants of integration are
included) and composition of germs whenever defined. -/
inductive ClassGDA : (𝒦 : GermField E) → 𝒦.K → Prop
  /-- The periods. -/
  | period {𝒦 : GermField E} {I : 𝒦.K} (h : I ∈ torusPeriods 𝒦) : ClassGDA 𝒦 I
  /-- The elements of `E(ξ)`. -/
  | rat {𝒦 : GermField E} {r : 𝒦.K} (h : r ∈ germRat 𝒦) : ClassGDA 𝒦 r
  /-- Sums. -/
  | add {𝒦 : GermField E} {f g : 𝒦.K} (hf : ClassGDA 𝒦 f) (hg : ClassGDA 𝒦 g) :
      ClassGDA 𝒦 (f + g)
  /-- Products. -/
  | mul {𝒦 : GermField E} {f g : 𝒦.K} (hf : ClassGDA 𝒦 f) (hg : ClassGDA 𝒦 g) :
      ClassGDA 𝒦 (f * g)
  /-- Inverses of nonzero elements. -/
  | inv {𝒦 : GermField E} {f : 𝒦.K} (h0 : f ≠ 0) (hf : ClassGDA 𝒦 f) : ClassGDA 𝒦 f⁻¹
  /-- Elements algebraic over elements of the class. -/
  | alg {𝒦 : GermField E} {f : 𝒦.K} (p : Polynomial 𝒦.K) (h0 : p ≠ 0)
      (hp : ∀ n, ClassGDA 𝒦 (p.coeff n)) (hf : p.eval f = 0) : ClassGDA 𝒦 f
  /-- Derivatives. -/
  | deriv {𝒦 : GermField E} {f : 𝒦.K} (hf : ClassGDA 𝒦 f) : ClassGDA 𝒦 (𝒦.d f)
  /-- Antiderivatives. -/
  | prim {𝒦 : GermField E} {f : 𝒦.K} (hf : ClassGDA 𝒦 (𝒦.d f)) : ClassGDA 𝒦 f
  /-- Compositions. -/
  | comp {𝒦₁ 𝒦₂ : GermField E} (φ : GermComp 𝒦₁ 𝒦₂) (a : φ.dom)
      (ha : ClassGDA 𝒦₁ (a : 𝒦₁.K)) (hb : ClassGDA 𝒦₂ (φ.map ⟨𝒦₁.x, φ.x_mem⟩)) :
      ClassGDA 𝒦₂ (φ.map a)

/-- An expansion at `c ∈ E`: an embedding of the power series `E⟦X⟧`, `X = ξ - c`, in a field of
germs that fixes the constants, sends `X` to `ξ - c` and commutes with `∂_ξ`. The formal convention
gives one: the inclusion `E⟦ξ - c⟧ ⊆ E((ξ - c))`, and its composite with any differential embedding
of `E((ξ - c))` in a larger field. Fields of convergent germs have none; they have a Taylor map
(`GermTaylor`) instead. -/
structure SeriesExpansion (c : E) where
  /-- The ring homomorphism `E⟦X⟧ → K`. -/
  map : E⟦X⟧ →ₐ[E] 𝒦.K
  /-- `X ↦ ξ - c`. -/
  map_X : map PowerSeries.X = 𝒦.x - algebraMap E 𝒦.K c
  /-- The expansion commutes with the derivations. -/
  map_d : ∀ G, map (PowerSeries.derivative G) = 𝒦.d (map G)

/-- A Taylor map at `c ∈ E`: a homomorphism of `E`-algebras from the field of germs to the formal
Laurent series `E((X))`, `X = ξ - c`, that sends `ξ` to `c + X` and turns `∂_ξ` into `d/dX`. The
analytic convention gives one: the Taylor–Laurent expansion at `c` of germs meromorphic at `c`. It
is injective, since `𝒦.K` is a field. -/
structure GermTaylor (c : E) where
  /-- The expansion of germs. -/
  map : 𝒦.K →ₐ[E] LaurentSeries E
  /-- `ξ ↦ c + X`. -/
  map_x : map 𝒦.x = HahnSeries.C c + HahnSeries.single 1 1
  /-- The expansion turns `∂_ξ` into `d/dX`. -/
  map_d : ∀ g, map (𝒦.d g) = LaurentSeries.derivative E (map g)

end Classes

/-! ## 14. The logarithm at finite volume (appendix G) -/

/-- The derivative `∂_ξ` of formal Laurent series `K((ξ))`. -/
def laurentDeriv (K : Type*) [Field K] : LaurentSeries K →ₗ[K] LaurentSeries K :=
  LaurentSeries.derivative K

/-- The subfield `K(ξ)` of `K((ξ))`. -/
def laurentRat (K : Type*) [Field K] : IntermediateField K (LaurentSeries K) :=
  IntermediateField.adjoin K {(HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K)}

/-- `𝓕_V` with its coefficients read in a field `E' ⊇ E = ℚ(y)`, as a Laurent series in `ξ`. -/
def calFVin (L : ℕ) [NeZero L] (E' : Type*) [Field E'] [Algebra Ey E'] : LaurentSeries E' :=
  HahnSeries.ofPowerSeries ℤ E' ((calFV L).map (algebraMap Ey E'))

/-- The field `E'(ξ)(𝓕_V)` inside `E'((ξ))`. -/
abbrev logField (L : ℕ) [NeZero L] (E' : Type*) [Field E'] [Algebra Ey E'] :
    IntermediateField (laurentRat E') (LaurentSeries E') :=
  IntermediateField.adjoin (laurentRat E') {calFVin L E'}

/-- An automorphism `σ` of an intermediate field `M` of `K((ξ))` commutes with `∂_ξ` on `M`. -/
def CommutesWithDeriv {K : Type*} [Field K] {F : IntermediateField K (LaurentSeries K)}
    {M : IntermediateField F (LaurentSeries K)} (σ : M ≃ₐ[F] M) : Prop :=
  ∀ a b : M, (b : LaurentSeries K) = laurentDeriv K a →
    (σ b : LaurentSeries K) = laurentDeriv K (σ a)

/-! ## 15. Weighted union algebras (section 6.3, copied from the library `AooWeighted`)

The layer transformation of section 6.3 works in Banach algebras of series `Σ_B g_B n_B` in the
occupation monomials `n_B = ∏_{i ∈ B} n_i` of the minus-spin indicators, with the product
`n_B n_C = n_{B ∪ C}` and the norm `‖g‖_𝒜 = Σ_B (1 + 2|B|) |g_B|`. The general construction (an
index with a submultiplicative weight `ω`, the algebra of `ω`-summable coefficient families with
the union convolution) and its two instances, the algebra `𝒜` of series in the incoming
indicators `n` and the algebra of series in the outgoing indicators `η` with coefficients in `𝒜`,
are copied from the library with their proofs; only the names are changed. -/

section UnionAlgebra

open Finset

/-- Index data of a weighted union algebra: a join-semilattice with bottom whose lower sets
`{a | a ≤ b}` are finite (`lower b`), with a weight `wt ≥ 1`, `wt ⊥ = 1`, that is
submultiplicative for the join, `wt (a ⊔ b) ≤ wt a * wt b`. -/
class UnionIndex (ι : Type*) [SemilatticeSup ι] [OrderBot ι] where
  /-- The finite set of the elements below a given one. -/
  lower : ι → Finset ι
  /-- Membership in `lower b` is `a ≤ b`. -/
  mem_lower : ∀ {a b : ι}, a ∈ lower b ↔ a ≤ b
  /-- The weight `ω`. -/
  wt : ι → ℝ
  /-- The weight is at least one. -/
  one_le_wt : ∀ a : ι, 1 ≤ wt a
  /-- The weight of the bottom element is one. -/
  wt_bot : wt ⊥ = 1
  /-- The weight is submultiplicative for the join. -/
  wt_sup_le : ∀ a b : ι, wt (a ⊔ b) ≤ wt a * wt b

/-- The incoming index: finite sets `B` with the union as join and the weight `1 + 2|B|`. -/
instance unionIndexFinset {α : Type*} [DecidableEq α] : UnionIndex (Finset α) where
  lower := Finset.powerset
  mem_lower := Finset.mem_powerset
  wt B := 1 + 2 * (B.card : ℝ)
  one_le_wt B := le_add_of_nonneg_right (by positivity)
  wt_bot := by simp
  wt_sup_le A B := by
    have h : ((A ⊔ B).card : ℝ) ≤ A.card + B.card := by
      exact_mod_cast Finset.card_union_le A B
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (Nat.cast_nonneg (α := ℝ) B.card)]

/-- The mixed index: pairs `(C, B)` of an outgoing and an incoming finite set with the
componentwise union and the weight `1 + 2|B|` of the incoming component. -/
instance unionIndexProd {α β : Type*} [DecidableEq α] [DecidableEq β] :
    UnionIndex (Finset α × Finset β) where
  lower p := p.1.powerset ×ˢ p.2.powerset
  mem_lower := by
    intro a b
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact Iff.rfl
  wt p := 1 + 2 * (p.2.card : ℝ)
  one_le_wt p := le_add_of_nonneg_right (by positivity)
  wt_bot := by simp
  wt_sup_le p q := by
    have h : ((p ⊔ q).2.card : ℝ) ≤ p.2.card + q.2.card := by
      exact_mod_cast Finset.card_union_le p.2 q.2
    nlinarith [Nat.cast_nonneg (α := ℝ) p.2.card, Nat.cast_nonneg (α := ℝ) q.2.card,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p.2.card) (Nat.cast_nonneg (α := ℝ) q.2.card)]

/-- The type of all coefficient families `ι → ℂ`, carrying the union convolution as its
product. -/
@[implicit_reducible]
def UnionFun (ι : Type*) : Type _ := ι → ℂ

/-- Coefficient families form an additive group (pointwise operations). -/
instance unionFun_addCommGroup (ι : Type*) : AddCommGroup (UnionFun ι) :=
  inferInstanceAs (AddCommGroup (ι → ℂ))

/-- Coefficient families form a complex vector space (pointwise operations). -/
instance unionFun_module (ι : Type*) : Module ℂ (UnionFun ι) := inferInstanceAs (Module ℂ (ι → ℂ))

section Generic

variable {ι : Type*} [SemilatticeSup ι] [OrderBot ι] [UnionIndex ι]

/-- The weight is nonnegative. -/
theorem unionWt_nonneg (a : ι) : 0 ≤ UnionIndex.wt a := zero_le_one.trans (UnionIndex.one_le_wt a)

/-- The weight is positive. -/
theorem unionWt_pos (a : ι) : 0 < UnionIndex.wt a := zero_lt_one.trans_le (UnionIndex.one_le_wt a)

/-- The evaluation transform `(unionEv f) t = Σ_{a ≤ t} f a` (for finite sets: the value of the
series `Σ_B f_B n_B` at the indicator configuration of `t`). -/
def unionEv (f : UnionFun ι) (t : ι) : ℂ := ∑ a ∈ UnionIndex.lower t, f a

/-- The evaluation transform is additive. -/
theorem unionEv_add (f g : UnionFun ι) : unionEv (f + g) = unionEv f + unionEv g :=
  funext fun _ ↦ Finset.sum_add_distrib

/-- The evaluation transform of zero. -/
theorem unionEv_zero : unionEv (0 : UnionFun ι) = 0 := funext fun _ ↦ Finset.sum_const_zero

/-- The evaluation transform commutes with scalar multiplication. -/
theorem unionEv_smul (r : ℂ) (f : UnionFun ι) : unionEv (r • f) = r • unionEv f :=
  funext fun _ ↦ (Finset.mul_sum _ _ _).symm

variable [DecidableEq ι]

/-- The finite set of the pairs `(a, b)` with join `a ⊔ b = c`. -/
def unionFiber (c : ι) : Finset (ι × ι) :=
  (UnionIndex.lower c ×ˢ UnionIndex.lower c).filter fun p ↦ p.1 ⊔ p.2 = c

/-- A pair lies in `unionFiber c` exactly when its join is `c`. -/
theorem mem_unionFiber {c : ι} {p : ι × ι} : p ∈ unionFiber c ↔ p.1 ⊔ p.2 = c := by
  simp only [unionFiber, mem_filter, mem_product, UnionIndex.mem_lower, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨le_sup_left, le_sup_right⟩

/-- Summation over the fibres of the join: for a finite set `s` of values,
`Σ_{c ∈ s} Σ_{a ⊔ b = c} H (a, b)` is the sum of `H` over the pairs, taken in the lower sets of
`s`, whose join lies in `s`. -/
theorem unionFiber_sum {M : Type*} [AddCommMonoid M] (s : Finset ι) (H : ι × ι → M) :
    ∑ c ∈ s, ∑ p ∈ unionFiber c, H p =
      ∑ p ∈ ((s.biUnion UnionIndex.lower) ×ˢ (s.biUnion UnionIndex.lower)).filter
        (fun p ↦ p.1 ⊔ p.2 ∈ s), H p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ι ↦ p.1 ⊔ p.2) (t := s)
    (fun p hp ↦ (mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_unionFiber, mem_filter, mem_product, mem_biUnion, UnionIndex.mem_lower]
  constructor
  · rintro rfl
    exact ⟨⟨⟨⟨_, hc, le_sup_left⟩, ⟨_, hc, le_sup_right⟩⟩, hc⟩, rfl⟩
  · exact fun h ↦ h.2

/-- The evaluation transform is injective (Möbius inversion, by induction on the size of the
lower set). -/
theorem unionEv_injective : Function.Injective (unionEv : UnionFun ι → ι → ℂ) := by
  intro f g h
  have key : ∀ n : ℕ, ∀ t : ι, (UnionIndex.lower t).card ≤ n → f t = g t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have := Finset.card_pos.2 ⟨t, UnionIndex.mem_lower.2 (le_refl t)⟩
      omega
    | succ n ih =>
      intro t ht
      have h1 := congrFun h t
      simp only [unionEv] at h1
      rw [← Finset.add_sum_erase _ _ (UnionIndex.mem_lower.2 (le_refl t)),
        ← Finset.add_sum_erase _ _ (UnionIndex.mem_lower.2 (le_refl t))] at h1
      have h2 : ∑ a ∈ (UnionIndex.lower t).erase t, f a =
          ∑ a ∈ (UnionIndex.lower t).erase t, g a := by
        refine Finset.sum_congr rfl fun a ha ↦ ih a ?_
        have hat : a ≤ t := UnionIndex.mem_lower.1 (Finset.mem_of_mem_erase ha)
        have hne : a ≠ t := Finset.ne_of_mem_erase ha
        have hsub : UnionIndex.lower a ⊆ (UnionIndex.lower t).erase t := by
          intro b hb
          have hba : b ≤ a := UnionIndex.mem_lower.1 hb
          refine Finset.mem_erase.2 ⟨?_, UnionIndex.mem_lower.2 (hba.trans hat)⟩
          rintro rfl
          exact hne (le_antisymm hat hba)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (UnionIndex.mem_lower.2 (le_refl t))] at hcard
        have hpos := Finset.card_pos.2 ⟨t, UnionIndex.mem_lower.2 (le_refl t)⟩
        omega
      rw [h2] at h1
      exact add_right_cancel h1
  funext t
  exact key _ t le_rfl

/-- The union convolution `(f * g) c = Σ_{a ⊔ b = c} f a * g b`. -/
def unionConv (f g : UnionFun ι) : UnionFun ι := fun c ↦ ∑ p ∈ unionFiber c, f p.1 * g p.2

/-- The evaluation transform turns the union convolution into the pointwise product. -/
theorem unionEv_conv (f g : UnionFun ι) (t : ι) :
    unionEv (unionConv f g) t = unionEv f t * unionEv g t := by
  unfold unionEv unionConv
  rw [unionFiber_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_filter, mem_product, mem_biUnion, UnionIndex.mem_lower]
  constructor
  · rintro ⟨⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩, _⟩
    exact ⟨h1.trans ha, h2.trans hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨t, le_rfl, h1⟩, ⟨t, le_rfl, h2⟩⟩, sup_le h1 h2⟩

omit [UnionIndex ι] in
/-- The unit of the union convolution: the monomial `n_⊥` of the bottom element. -/
instance unionFun_one : One (UnionFun ι) := ⟨fun a ↦ if a = ⊥ then 1 else 0⟩

/-- The product of coefficient families is the union convolution. -/
instance unionFun_mul : Mul (UnionFun ι) := ⟨unionConv⟩

/-- The evaluation transform is multiplicative. -/
theorem unionEv_mul (f g : UnionFun ι) : unionEv (f * g) = unionEv f * unionEv g :=
  funext (unionEv_conv f g)

/-- The evaluation transform of the unit `n_⊥` is the constant one. -/
theorem unionEv_one : unionEv (1 : UnionFun ι) = 1 := by
  funext t
  show ∑ a ∈ UnionIndex.lower t, (if a = ⊥ then (1 : ℂ) else 0) = 1
  rw [Finset.sum_ite_eq' (UnionIndex.lower t) ⊥ (fun _ ↦ (1 : ℂ))]
  simp [UnionIndex.mem_lower]

/-- Coefficient families with the union convolution form a commutative ring: the ring axioms
are transported along the injective evaluation transform. -/
instance unionFun_commRing : CommRing (UnionFun ι) where
  __ := (inferInstance : AddCommGroup (UnionFun ι))
  mul := (· * ·)
  one := 1
  mul_assoc f g h := unionEv_injective (by simp only [unionEv_mul, mul_assoc])
  one_mul f := unionEv_injective (by simp only [unionEv_mul, unionEv_one, one_mul])
  mul_one f := unionEv_injective (by simp only [unionEv_mul, unionEv_one, mul_one])
  left_distrib f g h := unionEv_injective (by simp only [unionEv_mul, unionEv_add, mul_add])
  right_distrib f g h := unionEv_injective (by simp only [unionEv_mul, unionEv_add, add_mul])
  zero_mul f := unionEv_injective (by simp only [unionEv_mul, unionEv_zero, zero_mul])
  mul_zero f := unionEv_injective (by simp only [unionEv_mul, unionEv_zero, mul_zero])
  mul_comm f g := unionEv_injective (by simp only [unionEv_mul, mul_comm])

/-- Coefficient families with the union convolution form a complex algebra. -/
instance unionFun_algebra : Algebra ℂ (UnionFun ι) :=
  Algebra.ofModule
    (fun r f g ↦ unionEv_injective (by simp only [unionEv_mul, unionEv_smul, smul_mul_assoc]))
    (fun r f g ↦ unionEv_injective (by simp only [unionEv_mul, unionEv_smul, mul_smul_comm]))

/-- Coefficients of a product in `UnionFun`. -/
theorem unionFun_mul_apply (f g : UnionFun ι) (c : ι) :
    (f * g) c = ∑ p ∈ unionFiber c, f p.1 * g p.2 := rfl


/-- Partial sums of the weighted norm of a union convolution are bounded by the product of the
weighted norms: `Σ_{c ∈ s} ω(c) |(f * g) c| ≤ (Σ_a ω(a) |f a|) (Σ_b ω(b) |g b|)`. -/
theorem unionConv_sum_le {f g : UnionFun ι} (hf : Summable fun a ↦ UnionIndex.wt a * ‖f a‖)
    (hg : Summable fun a ↦ UnionIndex.wt a * ‖g a‖) (s : Finset ι) :
    ∑ c ∈ s, UnionIndex.wt c * ‖(f * g) c‖ ≤
      (∑' a, UnionIndex.wt a * ‖f a‖) * ∑' a, UnionIndex.wt a * ‖g a‖ := by
  have hF : ∀ a : ι, 0 ≤ UnionIndex.wt a * ‖f a‖ := fun a ↦
    mul_nonneg (unionWt_nonneg a) (norm_nonneg _)
  have hG : ∀ a : ι, 0 ≤ UnionIndex.wt a * ‖g a‖ := fun a ↦
    mul_nonneg (unionWt_nonneg a) (norm_nonneg _)
  calc ∑ c ∈ s, UnionIndex.wt c * ‖(f * g) c‖
      ≤ ∑ c ∈ s, ∑ p ∈ unionFiber c,
          (UnionIndex.wt p.1 * ‖f p.1‖) * (UnionIndex.wt p.2 * ‖g p.2‖) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        calc UnionIndex.wt c * ‖(f * g) c‖
            ≤ UnionIndex.wt c * ∑ p ∈ unionFiber c, ‖f p.1‖ * ‖g p.2‖ := by
              refine mul_le_mul_of_nonneg_left ?_ (unionWt_nonneg c)
              rw [unionFun_mul_apply]
              exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_mul _ _)
          _ = ∑ p ∈ unionFiber c, UnionIndex.wt c * (‖f p.1‖ * ‖g p.2‖) := Finset.mul_sum _ _ _
          _ ≤ _ := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hc : p.1 ⊔ p.2 = c := mem_unionFiber.1 hp
              have hw := UnionIndex.wt_sup_le p.1 p.2
              rw [hc] at hw
              calc UnionIndex.wt c * (‖f p.1‖ * ‖g p.2‖)
                  ≤ (UnionIndex.wt p.1 * UnionIndex.wt p.2) * (‖f p.1‖ * ‖g p.2‖) :=
                    mul_le_mul_of_nonneg_right hw (by positivity)
                _ = _ := by ring
    _ = ∑ p ∈ ((s.biUnion UnionIndex.lower) ×ˢ (s.biUnion UnionIndex.lower)).filter
          (fun p ↦ p.1 ⊔ p.2 ∈ s),
          (UnionIndex.wt p.1 * ‖f p.1‖) * (UnionIndex.wt p.2 * ‖g p.2‖) := unionFiber_sum s _
    _ ≤ ∑ p ∈ (s.biUnion UnionIndex.lower) ×ˢ (s.biUnion UnionIndex.lower),
          (UnionIndex.wt p.1 * ‖f p.1‖) * (UnionIndex.wt p.2 * ‖g p.2‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun p _ _ ↦ mul_nonneg (hF p.1) (hG p.2)
    _ = (∑ a ∈ s.biUnion UnionIndex.lower, UnionIndex.wt a * ‖f a‖) *
          ∑ b ∈ s.biUnion UnionIndex.lower, UnionIndex.wt b * ‖g b‖ := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
    _ ≤ _ := mul_le_mul (hf.sum_le_tsum _ fun a _ ↦ hF a) (hg.sum_le_tsum _ fun a _ ↦ hG a)
        (Finset.sum_nonneg fun a _ ↦ hG a) (tsum_nonneg hF)

variable (ι) in
/-- The subalgebra of the weighted summable coefficient families,
`Σ_a ω(a) |f a| < ∞`. -/
def unionL1Sub : Subalgebra ℂ (UnionFun ι) where
  carrier := {f | Summable fun a ↦ UnionIndex.wt a * ‖f a‖}
  mul_mem' := by
    intro f g hf hg
    exact summable_of_sum_le (fun c ↦ mul_nonneg (unionWt_nonneg c) (norm_nonneg _))
      (fun s ↦ unionConv_sum_le hf hg s)
  add_mem' := by
    intro f g hf hg
    refine Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (unionWt_nonneg a) (norm_nonneg _))
      (fun a ↦ ?_) (hf.add hg)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (unionWt_nonneg a)
  algebraMap_mem' := by
    intro r
    refine summable_of_ne_finset_zero (s := {⊥}) fun a ha ↦ ?_
    have ha' : a ≠ ⊥ := by simpa using ha
    rw [Algebra.algebraMap_eq_smul_one]
    show UnionIndex.wt a * ‖r * (if a = ⊥ then (1 : ℂ) else 0)‖ = 0
    simp [ha']

variable (ι) in
/-- The weighted `ℓ¹` union algebra over the index `ι`: coefficient families `f : ι → ℂ` with
`‖f‖ = Σ_a ω(a) |f a| < ∞` and the union convolution as product. The coefficient of `f` at `a`
is `f.1 a`. -/
abbrev UnionL1 : Type _ := ↥(unionL1Sub ι)

/-- The defining summability of an element of the weighted `ℓ¹` algebra. -/
theorem unionL1_summable (f : UnionL1 ι) : Summable fun a ↦ UnionIndex.wt a * ‖f.1 a‖ := f.2


/-- Coefficients of a scalar multiple. -/
@[simp]
theorem unionL1_smul_apply (r : ℂ) (f : UnionL1 ι) (a : ι) : (r • f).1 a = r * f.1 a := rfl


/-- The weighted embedding `f ↦ (ω(a) f a)_a` of the weighted `ℓ¹` algebra into `ℓ¹`. -/
def unionToLp : UnionL1 ι →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 1 where
  toFun f := ⟨fun a ↦ (UnionIndex.wt a : ℂ) * f.1 a, by
    refine memℓp_gen ?_
    have h := unionL1_summable f
    simpa [Complex.norm_real, abs_of_nonneg (unionWt_nonneg _)] using h⟩
  map_add' f g := by
    ext a
    rw [lp.coeFn_add, Pi.add_apply]
    exact mul_add _ _ _
  map_smul' r f := by
    ext a
    simp only [unionL1_smul_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Coordinates of the weighted embedding. -/
theorem unionToLp_apply (f : UnionL1 ι) (a : ι) :
    (unionToLp f : ι → ℂ) a = (UnionIndex.wt a : ℂ) * f.1 a := rfl

/-- The weighted embedding is injective. -/
theorem unionToLp_injective :
    Function.Injective (unionToLp : UnionL1 ι → lp (fun _ : ι ↦ ℂ) 1) := by
  intro f g h
  refine Subtype.ext (funext fun a ↦ ?_)
  have h1 : (unionToLp f : ι → ℂ) a = (unionToLp g : ι → ℂ) a := by rw [h]
  rw [unionToLp_apply, unionToLp_apply] at h1
  exact mul_left_cancel₀ (by exact_mod_cast (unionWt_pos a).ne') h1

/-- The `ℓ¹` norm of the weighted embedding is the weighted norm. -/
theorem unionToLp_norm (f : UnionL1 ι) : ‖unionToLp f‖ = ∑' a, UnionIndex.wt a * ‖f.1 a‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (unionToLp f)]
  simp [unionToLp_apply, Complex.norm_real, abs_of_nonneg (unionWt_nonneg _)]

/-- The weighted norm is submultiplicative for the union convolution. -/
theorem unionToLp_norm_mul_le (f g : UnionL1 ι) :
    ‖unionToLp (f * g)‖ ≤ ‖unionToLp f‖ * ‖unionToLp g‖ := by
  rw [unionToLp_norm, unionToLp_norm, unionToLp_norm]
  exact (unionL1_summable (f * g)).tsum_le_of_sum_le fun s ↦ unionConv_sum_le f.2 g.2 s

/-- The weighted `ℓ¹` union algebra is a normed commutative ring for the weighted norm
`‖f‖ = Σ_a ω(a) |f a|` (induced from `ℓ¹` by the weighted embedding). -/
instance unionL1_normedCommRing : NormedCommRing (UnionL1 ι) :=
  { NormedAddCommGroup.induced (UnionL1 ι) (lp (fun _ : ι ↦ ℂ) 1) unionToLp unionToLp_injective,
    (inferInstance : CommRing (UnionL1 ι)) with
    norm_mul_le := unionToLp_norm_mul_le }


/-- The weighted `ℓ¹` union algebra is a normed complex algebra. -/
instance unionL1_normedAlgebra : NormedAlgebra ℂ (UnionL1 ι) :=
  { (inferInstance : Algebra ℂ (UnionL1 ι)) with
    norm_smul_le := fun r f ↦ by
      show ‖unionToLp (r • f)‖ ≤ ‖r‖ * ‖unionToLp f‖
      rw [map_smul, norm_smul] }


/-- The weighted `ℓ¹` union algebra is complete: the weighted embedding is an isometry onto
`ℓ¹`. -/
instance unionL1_completeSpace : CompleteSpace (UnionL1 ι) := by
  have hiso : Isometry (unionToLp : UnionL1 ι → lp (fun _ : ι ↦ ℂ) 1) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  have hsurj : Function.Surjective (unionToLp : UnionL1 ι → lp (fun _ : ι ↦ ℂ) 1) := by
    intro g
    have hg : Summable fun a ↦ ‖(g : ι → ℂ) a‖ := by
      have h := (lp.memℓp g).summable (by norm_num)
      simpa using h
    refine ⟨⟨fun a ↦ (g : ι → ℂ) a / (UnionIndex.wt a : ℂ), ?_⟩, ?_⟩
    · show Summable fun a ↦ UnionIndex.wt a * ‖(g : ι → ℂ) a / (UnionIndex.wt a : ℂ)‖
      refine hg.congr fun a ↦ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (unionWt_nonneg a),
        mul_div_cancel₀ _ (unionWt_pos a).ne']
    · ext a
      rw [unionToLp_apply]
      exact mul_div_cancel₀ _ (by exact_mod_cast (unionWt_pos a).ne')
  exact (hiso.isUniformInducing.completeSpace_congr hsurj).2 inferInstance


/-- The monomial `n_a`: the coefficient family that is `1` at `a` and `0` elsewhere. -/
def unionSingle (a : ι) : UnionL1 ι :=
  ⟨fun b ↦ if b = a then 1 else 0, by
    refine summable_of_ne_finset_zero (s := {a}) fun b hb ↦ ?_
    have hb' : b ≠ a := by simpa using hb
    simp [hb']⟩


end Generic

section Mixed

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The weight of the incoming index is `1 + 2|B|`. -/
theorem unionWt_finset (B : Finset α) : UnionIndex.wt B = 1 + 2 * (B.card : ℝ) := rfl

/-- The weight of the mixed index is `1 + 2|B|` for the incoming component `B`. -/
theorem unionWt_prod (p : Finset α × Finset β) : UnionIndex.wt p = 1 + 2 * (p.2.card : ℝ) := rfl

/-- The outgoing coefficient `F_C` of a mixed series: the incoming series `B ↦ F (C, B)`. -/
def unionSlice (F : UnionL1 (Finset α × Finset β)) (C : Finset α) : UnionL1 (Finset β) :=
  ⟨fun B ↦ F.1 (C, B), by
    have h := (unionL1_summable F).comp_injective (Prod.mk_right_injective C)
    show Summable fun B : Finset β ↦ UnionIndex.wt B * ‖F.1 (C, B)‖
    refine h.congr fun B ↦ ?_
    rw [unionWt_finset, Function.comp_apply, unionWt_prod]⟩


/-- Coefficient-level inclusion of incoming series as outgoing-constant mixed series. -/
def unionFunInr (f : UnionFun (Finset β)) : UnionFun (Finset α × Finset β) :=
  fun p ↦ if p.1 = ∅ then f p.2 else 0

/-- The evaluation transform of an outgoing-constant mixed series is that of the incoming
series, at the incoming component. -/
theorem unionEv_unionFunInr (f : UnionFun (Finset β)) (t : Finset α × Finset β) :
    unionEv (unionFunInr (α := α) f) t = unionEv f t.2 := by
  show ∑ p ∈ t.1.powerset ×ˢ t.2.powerset, (if p.1 = ∅ then f p.2 else 0) =
    ∑ B ∈ t.2.powerset, f B
  rw [Finset.sum_product, Finset.sum_eq_single ∅]
  · simp
  · intro C _ hC
    simp [hC]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- Summability transfers along the inclusion `B ↦ (∅, B)`. -/
theorem unionFunInr_summable (f : UnionL1 (Finset β)) :
    Summable fun p : Finset α × Finset β ↦ UnionIndex.wt p * ‖unionFunInr (α := α) f.1 p‖ := by
  have hinj : Function.Injective fun B : Finset β ↦ ((∅ : Finset α), B) :=
    Prod.mk_right_injective _
  refine (hinj.summable_iff ?_).1 (unionL1_summable f)
  intro p hp
  have hp1 : p.1 ≠ ∅ := fun h ↦ hp ⟨p.2, Prod.ext h.symm rfl⟩
  simp [unionFunInr, hp1]

/-- **Inclusion of the incoming algebra into the mixed algebra** (outgoing-constant series), a
ring homomorphism. -/
def unionInr : UnionL1 (Finset β) →+* UnionL1 (Finset α × Finset β) where
  toFun f := ⟨unionFunInr f.1, unionFunInr_summable f⟩
  map_one' := by
    refine Subtype.ext (funext fun p ↦ ?_)
    show (if p.1 = ∅ then (if p.2 = ⊥ then (1 : ℂ) else 0) else 0) = if p = ⊥ then 1 else 0
    rcases p with ⟨C, B⟩
    by_cases hC : C = ∅ <;> by_cases hB : B = ∅ <;> simp [hC, hB, Prod.ext_iff]
  map_mul' f g := by
    refine Subtype.ext (unionEv_injective (funext fun t ↦ ?_))
    show unionEv (unionFunInr (f.1 * g.1)) t = unionEv (unionFunInr f.1 * unionFunInr g.1) t
    rw [unionEv_unionFunInr, unionEv_mul, unionEv_mul, Pi.mul_apply, Pi.mul_apply,
      unionEv_unionFunInr,
      unionEv_unionFunInr]
  map_zero' := by
    refine Subtype.ext (funext fun p ↦ ?_)
    show (if p.1 = ∅ then (0 : ℂ) else 0) = 0
    simp
  map_add' f g := by
    refine Subtype.ext (funext fun p ↦ ?_)
    show (if p.1 = ∅ then f.1 p.2 + g.1 p.2 else 0) =
      (if p.1 = ∅ then f.1 p.2 else 0) + (if p.1 = ∅ then g.1 p.2 else 0)
    split <;> simp

end Mixed

end UnionAlgebra

/-! ## 16. The layer transformation (section 6.3, copied from the library `AooDefs`)

Layers are perpendicular to a body diagonal; a layer is `ℤ²` (`LayerSite`), and the site `i` of a
layer has its three neighbours `i + d`, `d ∈ D = {0, e₁, e₂}` (`layerDir`), in the previous
layer. The bond parameter is `w = e^{-2K}`, so that `w² = y`; the theorems take `w = √y`.

* `layerActivity w t i = t ∏_{d ∈ D} [w² + (1 - w²) n_{i+d}]` is the activity `a_i(n)`
  (eq:layer-activity).
* `LayerX` is the space `X` of interactions. The paper keeps one coefficient `U_A` per translation
  class `[A]` of nonempty finite sets with the norm `Σ_{[A]} |A| |U_A|`; here an interaction is a
  translation-invariant family indexed by the finite sets that contain the origin, with the norm
  `Σ_{A ∋ 0} |U_A|`. Each class `[A]` has exactly `|A|` members containing the origin, so the two
  spaces are isometrically isomorphic. `layerCoef U A` is the coefficient of the class of `A`.
* `layerH U i` is the increment `H_i(U; η)`, `layerY = a_i e^{H_i}`, and `layerP = Y_i/(1 + Y_i)`
  is the conditional probability `P_i = Σ_C P_{i,C}(U; n) η_C`, a series in `η` with
  coefficients in `𝒜` (`layerSlice (layerP …) C = P_{i,C}`).
* `layerMoments w t U A` is the moment `Γ_A(U; n)` of (eq:layer-moments), `i = min A` the
  lexicographic minimum (`layerPivot`): the limit of the iteration of (eq:layer-moments) from zero
  (the paper: "its unique bounded solution … as is seen by iteration from zero"; theorem `C42`).
* `layerOrbitSum` is the map `Π`, `(Π g)_A = Σ_{B ∈ [A]} g_B`.
* `layerR w t U` and `layerC w t U` are the maps `R_t(U) = Π g_t(U; ·)` and `c_t(U) = g_t(U; 0)` of
  (eq:layer-maps), `g_t(U; n) = log(1 + a_0(n)) + ∫_0^1 Σ_{[A]} U_A Γ_A(sU; n) ds`. The sum over
  classes is written as the sum over the sets `A ∋ 0` with weight `1/|A|`; the two agree after `Π`
  and at `n = 0`, which are translation invariant. Outside the ball `‖U‖ < 1/3` the maps are set
  to `0` (only the ball `D_X` of radius `1/4` is used). -/

/-- The layer lattice `ℤ²`. -/
abbrev LayerSite : Type := ℤ × ℤ

/-- The three predecessor offsets `d₁ = 0`, `d₂ = e₁`, `d₃ = e₂`. -/
def layerDir : Fin 3 → LayerSite := ![(0, 0), (1, 0), (0, 1)]

/-- The translate `A + x` of a finite subset of the layer. -/
def layerShift (x : LayerSite) (A : Finset LayerSite) : Finset LayerSite := A.image (· + x)

/-! ### [S1] Union algebras -/

/-- The incoming algebra `𝒜`: families `f : Finset ℤ² → ℂ` with
`‖f‖ = Σ_B (1 + 2|B|) |f_B| < ∞`, product `n_A n_B = n_{A ∪ B}`. The coefficient of `f` at `B`
is `f.1 B`. -/
abbrev LayerAlg : Type := UnionL1 (Finset LayerSite)

/-- The occupancy monomial `n_B`. -/
def layerMono (B : Finset LayerSite) : LayerAlg := unionSingle B

/-- The constant term of an incoming series: its value at the empty incoming configuration. -/
def layerAtZero (f : LayerAlg) : ℂ := f.1 ∅


/-- The mixed (outgoing ⊗ incoming) algebra: families `F : Finset ℤ² × Finset ℤ² → ℂ`, indexed
by an outgoing set `C` and an incoming set `B`, with `‖F‖ = Σ_{C,B} (1 + 2|B|) |F_{C,B}|`. -/
abbrev LayerMix : Type := UnionL1 (Finset LayerSite × Finset LayerSite)

/-- Incoming series as outgoing-constant mixed series (a ring homomorphism). -/
def layerMixOfAlg : LayerAlg →+* LayerMix := unionInr

/-- The outgoing coefficient `F_C ∈ 𝒜` of a mixed series. -/
def layerSlice (F : LayerMix) (C : Finset LayerSite) : LayerAlg := unionSlice F C

/-! ### [S1] Interaction space -/

/-- Rooted finite sets: finite subsets of the layer containing the origin. -/
abbrev LayerRooted : Type := {A : Finset LayerSite // (0 : LayerSite) ∈ A}

/-- The translation-invariant families in `ℓ¹` over the rooted sets: `u B = u A` whenever the
rooted set `B` is a translate of the rooted set `A`. -/
def layerXsub : Submodule ℂ (lp (fun _ : LayerRooted ↦ ℂ) 1) where
  carrier := {u | ∀ (A B : LayerRooted) (x : LayerSite), B.1 = layerShift x A.1 → u B = u A}
  add_mem' := by
    intro u v hu hv A B x h
    rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, hu A B x h, hv A B x h]
  zero_mem' := by
    intro A B x _
    rfl
  smul_mem' := by
    intro r u hu A B x h
    rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, hu A B x h]

/-- The interaction space `X`: translation-invariant coefficient families `u` indexed by rooted
sets, with the norm `‖u‖ = Σ_{A ∋ 0} |u_A|`. -/
abbrev LayerX : Type := ↥layerXsub

/-- The translate by `-x` of a finite set containing `x` contains the origin. -/
theorem layerShift_neg_mem {A : Finset LayerSite} {x : LayerSite} (hx : x ∈ A) :
    (0 : LayerSite) ∈ layerShift (-x) A :=
  Finset.mem_image.2 ⟨x, hx, add_neg_cancel x⟩

/-- The coefficient `u_A` of an arbitrary finite set `A`: translate `A` to a rooted set (the
value is `0` for `A = ∅`). -/
def layerCoef (u : LayerX) (A : Finset LayerSite) : ℂ :=
  if h : A.Nonempty then (u : lp (fun _ : LayerRooted ↦ ℂ) 1)
      ⟨layerShift (-h.choose) A, layerShift_neg_mem h.choose_spec⟩ else 0

open scoped Classical in
/-- The orbit-sum operator `𝒟`: `(𝒟 g)(A) = Σ_x g(A + x)` for rooted `A` (the constant term of
`g` is not seen). It is defined as the element of `X` with these coefficients, which exists for
every `g` (`layerOrbitSum_apply`). -/
def layerOrbitSum (g : LayerAlg) : LayerX :=
  if h : ∃ u : LayerX, ∀ A : LayerRooted,
      (u : lp (fun _ : LayerRooted ↦ ℂ) 1) A = ∑' x : LayerSite, g.1 (layerShift x A.1)
  then h.choose else 0

/-! ### [S2] Activities and conditional rows -/

/-- The activity `α_i(n) = z ∏_j [v + (1 - v) n_{i + d_j}]`, `v = w²`, an incoming series. -/
def layerActivity (w : ℝ) (z : ℂ) (i : LayerSite) : LayerAlg :=
  z • ∏ j : Fin 3, (((w ^ 2 : ℝ) : ℂ) • (1 : LayerAlg) +
    ((1 - w ^ 2 : ℝ) : ℂ) • layerMono {i + layerDir j})

/-- Coefficients of the conditional increment `H_i(u; ξ) = Σ_{A ∋ i} u_A ξ_{A \ {i}}`: the
coefficient at the outgoing set `C ∌ i` and the empty incoming set is `u_{C ∪ {i}}`. -/
def layerHFun (u : LayerX) (i : LayerSite) : UnionFun (Finset LayerSite × Finset LayerSite) :=
  fun p ↦ if p.2 = ∅ ∧ i ∉ p.1 then layerCoef u (insert i p.1) else 0

open scoped Classical in
/-- The conditional increment `H_i(u; ξ) = Σ_{A ∋ i} u_A ξ_{A \ {i}}` as a mixed series
(outgoing, with scalar coefficients); see `layerH_apply`. -/
def layerH (u : LayerX) (i : LayerSite) : LayerMix :=
  if h : Summable fun p ↦ UnionIndex.wt p * ‖layerHFun u i p‖ then ⟨layerHFun u i, h⟩ else 0

/-- The mixed series `Y_i = α_i e^{H_i}`. -/
def layerY (w : ℝ) (z : ℂ) (u : LayerX) (i : LayerSite) : LayerMix :=
  layerMixOfAlg (layerActivity w z i) * NormedSpace.exp (layerH u i)

/-- The row `F_i = Y / (1 + Y)`, `Y = α_i e^{H_i}`. -/
def layerP (w : ℝ) (z : ℂ) (u : LayerX) (i : LayerSite) : LayerMix :=
  layerY w z u i * Ring.inverse (1 + layerY w z u i)

/-! ### [S3] All-source moments -/

/-- The iterates of an abstract moment recursion
`Γ_a = Σ_c S a c * Γ'_{nxt a c}`, where `Γ'_{none} = 1`, started from `Γ = 0`:
`layerMomentIter S nxt m a` is the component `a` after `m` updates. -/
def layerMomentIter {ν γ 𝔸 : Type*} [NormedRing 𝔸] (S : ν → γ → 𝔸) (nxt : ν → γ → Option ν) :
    ℕ → ν → 𝔸
  | 0 => fun _ ↦ 0
  | m + 1 => fun a ↦ ∑' c : γ, S a c * (nxt a c).elim 1 (layerMomentIter S nxt m)

/-- The limit of the iterates of an abstract moment recursion (its bounded solution when the
rows `S a` have `ℓ¹` norm at most `ρ < 1`). -/
def layerMomentLim {ν γ 𝔸 : Type*} [NormedRing 𝔸] (S : ν → γ → 𝔸) (nxt : ν → γ → Option ν)
    (a : ν) : 𝔸 :=
  limUnder atTop fun m : ℕ ↦ layerMomentIter S nxt m a

/-- Nonempty finite subsets of the layer (the outgoing sources of the moments). -/
abbrev LayerNE : Type := {A : Finset LayerSite // A.Nonempty}

/-- The translation-covariant pivot of a nonempty finite set: its lexicographic minimum. -/
def layerPivot (A : LayerNE) : LayerSite := ofLex ((A.1.image toLex).min' (A.2.image _))

/-- The rows of the moment recursion: the outgoing coefficients `F_{i(A), C}` of the row at the
pivot of `A`. -/
def layerMomentRow (w : ℝ) (z : ℂ) (u : LayerX) (A : LayerNE) (C : Finset LayerSite) : LayerAlg :=
  layerSlice (layerP w z u (layerPivot A)) C

/-- The successor source `(A \ {i(A)}) ∪ C` of the moment recursion (`none` if it is empty). -/
def layerMomentNext (A : LayerNE) (C : Finset LayerSite) : Option LayerNE :=
  if h : ((A.1.erase (layerPivot A)) ∪ C).Nonempty then some ⟨_, h⟩ else none

/-- The moment family `Γ_A(u; n)`: the limit of the iterates, started from zero, of the
recursion `Γ_A = Σ_C F_{i(A), C} Γ_{(A \ {i(A)}) ∪ C}`, `Γ_∅ = 1`. -/
def layerMoments (w : ℝ) (z : ℂ) (u : LayerX) : LayerNE → LayerAlg :=
  layerMomentLim (layerMomentRow w z u) layerMomentNext

/-! ### [S4] The operator `R` and the scalar `c` -/

/-- A rooted set as a nonempty set. -/
def layerRootedNE (A : LayerRooted) : LayerNE := ⟨A.1, ⟨0, A.2⟩⟩

/-- The one-form `ω_u(v) = Σ_{A ∋ 0} v_A / |A| · 𝒟[Γ_A(u)]` (the source's sum over orbits). -/
def layerOmega (w : ℝ) (z : ℂ) (u v : LayerX) : LayerX :=
  ∑' A : LayerRooted, ((v : lp (fun _ : LayerRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) •
    layerOrbitSum (layerMoments w z u (layerRootedNE A))

/-- The one-form `ν_u(v) = Σ_{A ∋ 0} v_A / |A| · Γ_A(u; 0)`. -/
def layerNu (w : ℝ) (z : ℂ) (u v : LayerX) : ℂ :=
  ∑' A : LayerRooted, ((v : lp (fun _ : LayerRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) *
    layerAtZero (layerMoments w z u (layerRootedNE A))

/-- The source term `𝒟[log(1 + α₀)]`, with the power series of `log(1 + ·)` in `𝒜`
(`‖α₀‖ ≤ 7|z| < 1`). -/
def layerSource (w : ℝ) (z : ℂ) : LayerX :=
  layerOrbitSum (∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • layerActivity w z 0 ^ (r + 1))

/-- The operator `R(u) = 𝒟[log(1 + α₀)] + ∫₀¹ ω_{tu}(u) dt` (value `0` off the ball
`‖u‖ < 1/3`). -/
def layerR (w : ℝ) (z : ℂ) (u : LayerX) : LayerX :=
  if ‖u‖ < 1 / 3 then layerSource w z + ∫ t in (0 : ℝ)..1, layerOmega w z ((t : ℂ) • u) u else 0

/-- The scalar `c(u) = log(1 + q) + ∫₀¹ ν_{tu}(u) dt`, `q = z w⁶` (value `0` off the ball
`‖u‖ < 1/3`). -/
def layerC (w : ℝ) (z : ℂ) (u : LayerX) : ℂ :=
  if ‖u‖ < 1 / 3 then Complex.log (1 + z * ((w ^ 6 : ℝ) : ℂ)) +
    ∫ t in (0 : ℝ)..1, layerNu w z ((t : ℂ) • u) u else 0


/-- The space `X` is complete (copied from the library, `AooAlgebra`). -/
instance layerX_completeSpace : CompleteSpace LayerX := by
  have hset : (layerXsub : Set (lp (fun _ : LayerRooted ↦ ℂ) 1)) =
      ⋂ (A : LayerRooted) (B : LayerRooted) (x : LayerSite) (_ : B.1 = layerShift x A.1),
        {u | u B = u A} := by
    ext u
    simp only [Set.mem_iInter]
    rfl
  have hclosed : IsClosed (layerXsub : Set (lp (fun _ : LayerRooted ↦ ℂ) 1)) := by
    rw [hset]
    refine isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (lp.lipschitzWith_one_eval 1 B).continuous
      (lp.lipschitzWith_one_eval 1 A).continuous
  exact hclosed.completeSpace_coe


/-! ## 17. The density of minus spins and the block series (section 6.5)

The cubic lattice `ℤ³`, the regular tree `T₆` of degree six (the Cayley graph of the free group
on three generators), the Mayer factor, the two-connected graphs `𝒟_j`, the rooted block sums
`S_{j,G}` (eq:density-blocks), the series `Φ_y` and `𝓘_y` (eq:density-kernel) and the tree
function `A_y` are copied from the library (`BlockEqDefs`, `Defs`); only the names are changed.
They are written in terms of the coupling `K`: the pair weight is `q = e^{4K}` (`= y⁻¹`) and the
lattice-gas activity constant is `a = e^{-12K}` (`= y³`). The theorems take `K = couplingOf y`. -/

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

/-- The Mayer factor `F_q(x, x')`: `-1` for `x = x'`, `q - 1` for adjacent vertices and `0`
otherwise. -/
def mayerFactor {V : Type*} (G : SimpleGraph V) (β : ℝ) (x y : V) : ℝ :=
  if x = y then -1 else if G.Adj x y then β - 1 else 0

/-- `𝒟_n`: the labelled graphs on `Fin n` that are connected and remain connected after the
deletion of any one vertex (the two-connected graphs, and the single edge for `n = 2`). -/
def blockGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun H ↦ H.Connected ∧ ∀ v : Fin n, (H.induce ({v}ᶜ : Set (Fin n))).Connected

/-- The weight `∏_{{i,k} ∈ E(H)} F_q(x_i, x_k)` of a labelled graph `H` with positions `x`. -/
def mayerWeight {V : Type*} {n : ℕ} (G : SimpleGraph V) (β : ℝ) (H : SimpleGraph (Fin n))
    (x : Fin n → V) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j ∧ H.Adj i j then mayerFactor G β (x i) (x j) else 1

/-- The rooted block sum `S_{m+1,G}` (eq:density-blocks): the root label at `o` and `m` further
labels at arbitrary vertices (a finitely supported sum). -/
def blockSum {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) : ℝ :=
  ∑' y : Fin m → V, ∑ H ∈ blockGraphs (m + 1), mayerWeight G β H (Fin.cons o y : Fin (m + 1) → V)

/-- The pair weight `q = e^{4K}` (`= y⁻¹`). -/
def pairWeight (K : ℝ) : ℝ := Real.exp (4 * K)

/-- The activity constant `a = e^{-12K}` (`= y³`). -/
def gasActivity (K : ℝ) : ℝ := Real.exp (-12 * K)

/-- `S_{m+1,ℤ³}` at coupling `K`. -/
def blockSumCubic (K : ℝ) (m : ℕ) : ℝ := blockSum cubicLattice 0 (pairWeight K) m

/-- `S_{m+1,T₆}` at coupling `K`. -/
def blockSumTree (K : ℝ) (m : ℕ) : ℝ := blockSum regularTree6 1 (pairWeight K) m

/-- The coefficient `S_{m+1,ℤ³}/m!` of `r^m` in `Φ_y(r)`. -/
def blockPhiCoeff (K : ℝ) (m : ℕ) : ℝ := blockSumCubic K m / m.factorial

/-- The coefficient `(S_{m+1,ℤ³} - S_{m+1,T₆})/m!` of `r^m` in `𝓘_y(r)`. -/
def latticeCorrCoeff (K : ℝ) (m : ℕ) : ℝ := (blockSumCubic K m - blockSumTree K m) / m.factorial

/-- The rooted block series `Φ_y(r) = Σ_{j ≥ 2} S_{j,ℤ³} r^{j-1}/(j-1)!` (eq:density-kernel; the
term `j = 1` vanishes, `𝒟_1 = ∅`). -/
def blockPhi (K : ℝ) (ρ : ℂ) : ℂ := ∑' m : ℕ, (blockPhiCoeff K m : ℂ) * ρ ^ m

/-- The cubic lattice correction `𝓘_y = Φ_y - Φ_{T₆,y}` (eq:density-kernel). -/
def latticeCorr (K : ℝ) (ρ : ℂ) : ℂ := ∑' m : ℕ, (latticeCorrCoeff K m : ℂ) * ρ ^ m

/-- `√(1 + 4(q - 1)r(1 - r))`, principal branch. -/
def treeRoot (K : ℝ) (ρ : ℂ) : ℂ :=
  (1 + 4 * ((pairWeight K : ℂ) - 1) * ρ * (1 - ρ)) ^ (1 / 2 : ℂ)

/-- `A_y(r) = (1 - 2r + √(1 + 4(q - 1)r(1 - r)))/2`, `A_y(0) = 1`. -/
def treeA (K : ℝ) (ρ : ℂ) : ℂ := (1 - 2 * ρ + treeRoot K ρ) / 2

/-- The block series `Σ_m S_{m+1,G} r^m/m!` as a formal power series; for `G = ℤ³` and
`q = e^{4K}` it is the series `Φ_y`. -/
def blockSeries {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ blockSum G o β m / m.factorial

end BlockSums

/-- The mean fraction of minus spins `V⁻¹ ⟨#{i : σ_i = -1}⟩` on the periodic cube of side `L` at
coupling `K` and field `h` (eq:model-mean). -/
def minusFraction (L : ℕ) [NeZero L] (K h : ℝ) : ℝ :=
  (∑ σ : Torus L → ℤˣ, ((Finset.univ.filter fun i ↦ σ i = -1).card : ℝ) *
      Real.exp (K * ∑ e ∈ (torusGraph L).edgeFinset,
          Sym2.lift ⟨fun i j ↦ ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ), fun _ _ ↦ mul_comm _ _⟩ e +
        h * ∑ i, ((σ i : ℤ) : ℝ))) /
    ((L : ℝ) ^ 3 * torusPartitionFn L K h)

/-- The density of minus spins `ρ_y(t) = t f_y'(t)` on the Lee–Yang disk (eq:minus-density);
theorem `C45` says that for `t = e^{-2h}`, `h > 0`, it is the thermodynamic limit of the mean
fraction of minus spins. -/
def minusDensity (y : ℝ) (t : ℂ) : ℂ := t * deriv (fy y) t

/-- The endpoint `r_+(y) = lim_{t ↑ 1} ρ_y(t)` of the physical branch (section 6.6). -/
def densityEndpoint (y : ℝ) : ℝ := limUnder (𝓝[<] 1) fun s : ℝ ↦ (minusDensity y s).re

/-! ## 18. The order-32 data and the estimation procedures (appendix D)

The definitions below state appendix D as computations on explicit data: each numerical claim
says that the stated procedure, applied to the stated data, gives a number that rounds to the
printed digits. Nothing is claimed about the true critical parameters. Power series in
`v = tanh K` are elements of `ℚ⟦X⟧` with `PowerSeries.X = v`. -/

/-- The table of ref. [DataSet] (file `b_nk_n1_to_32.csv`): row `n - 1` lists
`a_{n,0}, …, a_{n,2n}`, `1 ≤ n ≤ 32`. The file stores residues `b_{n,k}` modulo `2^{9n}`; the
table holds their signed lifts (`b_{n,k} - 2^{9n}` if `b_{n,k} ≥ 2^{9n-1}`, else `b_{n,k}`). Every
residue is below `2^{8n}`, so the lift is the residue. That these are the coefficients of the
polynomials `B_n = Bpoly n` is the dataset's claim; C54 checks it for `n ≤ 3`. -/
def dataTable : List (List ℤ) := [
  [1, 1, 1],
  [3, 6, 9, 8, 7],
  [10, 30, 60, 85, 105, 84, 64],
  [35, 140, 350, 644, 1001, 1232, 1344, 984, 651],
  [126, 630, 1890, 4200, 7770, 12006, 16350, 18255, 17925, 12115, 7031],
  [462, 2772, 9702, 25080, 53460, 96822, 154737, 214632, 265023, 272756, 244092, 153204, 78904],
  [1716, 12012, 48048, 141141, 339339, 696696, 1263262, 2030743, 2937571, 3748472, 4264988,
    4081931, 3360833, 1968386, 909434],
  [6435, 51480, 231660, 760760, 2032030, 4636632, 9341332, 16831880, 27478425, 40495520, 54126352,
    64326672, 68101896, 60984912, 46550664, 25548288, 10690323],
  [24310, 218790, 1093950, 3967392, 11639628, 29126916, 64287132, 127351692, 229455630, 377304358,
    568686006, 780622524, 975078852, 1087519950, 1078689510, 908188887, 646795737, 333890811,
    127579807],
  [92378, 923780, 5080790, 20155200, 64370670, 174947136, 418724280, 900472320, 1764694350,
    3173739860, 5265913574, 8055639380, 11361740650, 14661883330, 17240653915, 18143240268,
    16950430695, 13472498340, 9000485625, 4385002590, 1540944687],
  [352716, 3879876, 23279256, 100230130, 345955610, 1013542992, 2610261192, 6039261492,
    12742706592, 24743759964, 44500387008, 74298924756, 115317527556, 165934544622, 220815382128,
    269539070372, 299938265770, 299084341380, 264339716806, 199048085522, 125315234748,
    57796018676, 18794572864],
  [1352078, 16224936, 105462084, 489660248, 1815632742, 5699409936, 15697239272, 38809333728,
    87503397696, 181808758076, 350659622742, 630426605844, 1059153024569, 1662747572928,
    2436950330232, 3321716189552, 4194190589247, 4864590299376, 5143740857964, 4877129419848,
    4092985087596, 2929043078724, 1744728288444, 763855894476, 231097626540],
  [5200300, 67603900, 473227300, 2356478800, 9338995900, 31254248740, 91595558340, 240701271525,
    576577898325, 1273318178275, 2613555156355, 5012358370630, 9013430742680, 15220486472660,
    24144524236820, 35926743533525, 50033136346739, 64921982110037, 78106098726201,
    86383574938401, 87085363551069, 78751827738415, 62954862741979, 42935864290774,
    24281940695246, 10116888138968, 2861044841708],
  [20058300, 280816200, 2106121500, 11195205840, 47214563760, 167745557070, 520911710865,
    1448656363440, 3669634933965, 8569417076220, 18609589438440, 37812263956740, 72192917217330,
    129847006423890, 220308794436915, 352594724093640, 531814175328933, 754166869790922,
    1002461818676010, 1242901423759254, 1429457633600514, 1511967494830808, 1457395387131985,
    1260285359758866, 962374350673701, 627092841639684, 337735788291594, 134219255671872,
    35627835032706],
  [77558760, 1163381400, 9307051200, 52594534125, 235148465475, 883683981180, 2897350051050,
    8495994724425, 22672270720125, 55754477106900, 127517773743360, 273075301816200,
    550215196635000, 1046541476759850, 1883080028949300, 3208291812748170, 5175933128547660,
    7899063965983890, 11383424187008370, 15446327208485715, 19663794858853485, 23364748306316310,
    25758666708472440, 26122362518600730, 24134967335889540, 20004723294442884, 14628119841101700,
    9127638961828585, 4694113123040445, 1783097076015795, 445909846722299],
  [300540195, 4808643120, 40873466520, 244675076400, 1155842232300, 4579808279760, 15804925633560,
    48715063278960, 136513455956670, 352322051069040, 845538092407320, 1900510914166800,
    4022319010175700, 8046935158061040, 15258144179932584, 27466287916592496, 46974393123317721,
    76320998611169376, 117706304157792704, 172035563835623456, 237740711934375584,
    309630320744198944, 378544203407284528, 432124837221534016, 457733643689290984,
    446042987579469088, 395879714359348672, 315178769488067520, 221183338816556664,
    132433426960767984, 65190146736778352, 23714918532560528, 5605575624652307],
  [1166803110, 19835652870, 178520875830, 1128428252160, 5615693723640, 23394934581480,
    84746724906360, 273826199957640, 803572921227780, 2170326890614740, 5448710870618340,
    12811619123461080, 28375726536841632, 59455206920609544, 118223171190888984,
    223576261342015956, 402662712836946870, 691030581026528094, 1129934873256196942,
    1759036243491781232, 2603572984178692440, 3656335877367195308, 4859042572738319188,
    6089273879712514713, 7165763927323857313, 7875455478861933599, 8031686141487598359,
    7535224863512079160, 6437046356590081160, 4931890797585393666, 3328202207040370242,
    1915767906250469052, 904580695599413118, 315699079128345386, 70742638156061590],
  [4537567650, 81676217700, 775924068150, 5164229624400, 27002587446450, 117978287343840,
    447514600357440, 1512186656270400, 4636120710104100, 13071398919243000, 34240813686610020,
    83988732222879120, 194078951480802276, 424456028631312552, 881685664423237404,
    1743981739261215696, 3290737044822848874, 5929727097308668236, 10208552585416779726,
    16788847714771562460, 26357986266993978498, 39455156388735541926, 56213258926469025672,
    76050199318283065926, 97415465558531146668, 117714531447667581156, 133599318502612997484,
    141627156563683972064, 139313180513791960596, 126058475663499411486, 103832630317377358779,
    76690808054894115936, 49856144179303783755, 27636437258445709680, 12541369308212055699,
    4205970612319041594, 895861734202116757],
  [17672631900, 335780006100, 3357800061000, 23471022426390, 128637320336910, 588113883826920,
    2330927240059440, 8219627669634840, 26271451339231680, 77159213863850280, 210425344970532960,
    537179672503299252, 1291778782931821540, 2940631590929399320, 6361161704073182992,
    13114115580067382616, 25821364944174538020, 48629118501623428428, 87674838131669420992,
    151378384858565377654, 250264371220785375214, 395920535994934926940, 598720139435774892448,
    864119848615494190387, 1187919963509294932033, 1551528589243323785362, 1919358026635325627626,
    2240435888655916029506, 2456592280232819595866, 2516083373333567120564,
    2391072838034960682178, 2090046532120539890794, 1662590903277440289736,
    1185663318040645420261, 743742861906625471981, 397645834301244912814, 173730847848171987394,
    56072470661027066248, 11379953068016588242],
  [68923264410, 1378465288200, 14473885526100, 106010544783000, 607689858182550, 2901264843147840,
    11991323248491600, 44044238752254000, 146482793844981750, 447305837022720000,
    1267536222144934560, 3360823866320025600, 8392434622161739160, 19839130441584794560,
    44577455241703572960, 95509217761397601824, 195600094329745514890, 383587037707903668600,
    721213368074873356540, 1301015918432694701120, 2252350124429775197646, 3741550672430704798860,
    5960503437755912040060, 9097222106779623089700, 13284331113422733308130,
    18527027092780677541032, 24623802487847107376070, 31104453108836547134800,
    37223629443732566755835, 42039971080939256825460, 44602337744344755466004,
    44202694387801398813520, 40642462874803710879555, 34368316582053335573760,
    26441761062070964438280, 18233050731351680200044, 11052279098605907278505,
    5707696590669037408780, 2404637719456302508050, 747967716694350877180, 144958890208329747251],
  [269128937220, 5651707681620, 62168784497820, 476113556209200, 2848974463143900,
    14177453921319780, 60998464017434580, 232965549518503230, 804859148107501578,
    2551045621255322646, 7498503614566952190, 20613607591049072712, 53353198054511184312,
    130710852930796367544, 304411439624356330200, 676212433270581012036, 1436605678331585368992,
    2924919450519944678892, 5715676424713347213940, 10731134337606881864211,
    19369006660021478781867, 33615452168195183108509, 56087499699616755096321,
    89920729088513742595071, 138402277627869862854415, 204262813642365919834785,
    288616536170738839863765, 389672257802326225316996, 501550470100612413477402,
    613701125613799170174696, 711537695776483640217356, 778624479440657549587461,
    800425546802461888397439, 768602479924368402883157, 684670973677205020532145,
    560859591663908886188889, 417898458008758759312763, 279002820528069986825421,
    163652688478246315864845, 81741759795934917919940, 33256170547770111370338,
    9982341720433933394334, 1851137764924219900934],
  [1052049481860, 23145088600920, 266168518910580, 2127335534884560, 13264148384727240,
    68684056731430140, 307123501612857930, 1217743615950404400, 4363636811608678230,
    14333966754333158328, 43637284545482894112, 124179523960150588584, 332592375893196181576,
    843007211516290211512, 2031112285777291683076, 4668466427001511439888,
    10265900342018819144240, 21646350321419938219490, 43842245083758067769042,
    85403752583716817323502, 160145264526425285338946, 289213227303032942834276,
    503098626184478118341402, 842833553893935990138104, 1359168140790120283801266,
    2108167604068716657509394, 3141715469002722544185792, 4492155203382805245545918,
    6152179031269067723960858, 8053777642443214053910604, 10053454697664217492086038,
    11932557002501823119811104, 13421364757775223145470596, 14248633683901943239667740,
    14210610837662556447382384, 13238042605901966317636336, 11439047128818822778500862,
    9088427026489901522685352, 6566365260168720929726254, 4249744548547271870748784,
    2415143356077095799583648, 1168176655846292437351534, 459574037830047448517264,
    133281849294537986812550, 23693138944109248780580],
  [4116715363800, 94684453367400, 1136213440408800, 9460554965626050, 61363416153189150,
    330123027732642144, 1531873890613910844, 6296693014635377310, 23370182154227528070,
    79451020406034436720, 250164494998663321736, 735905098575434303946, 2036632243692025904574,
    5332653215653653320388, 13270983246640531491156, 31507398217233554972529,
    71579405769490241907423, 155987351670127372372074, 326704729473299931564710,
    658615454659876167398719, 1279360414924657601511693, 2396388812825514206472844,
    4330142834764069830858980, 7548717776631566734386774, 12693814363405100822821242,
    20580820524295523165992362, 32149485615431716647304038, 48339412969427682990706712,
    69872354102041785184803508, 96945250193953926246707622, 128878031146925877277961922,
    163808170024350224093494242, 198570207226544846156517654, 228900796908444371533617488,
    250066416623508544522705396, 257863016905267142424444405, 249791910714751526412484495,
    226004360399628329908257362, 189654772193460695067062706, 146312402776470808321567784,
    102619803161818142463437260, 64455531739874319580139061, 35530995774022183644010427,
    16661416011029969585938825, 6346161628930202189101119, 1780228612838798921153115,
    303885510666214586355885],
  [16123801841550, 386971244197200, 4837140552465000, 41890927088494224, 282229737530343876,
    1575195621183111312, 7574886496932477624, 32235830628723977904, 123762119330082746502,
    434907267956060502944, 1414531299090022650768, 4295989156136337945024,
    12269340801238781688016, 33142265494851163492224, 85072301577478349141328,
    208312998055474656381024, 488139203135508147519192, 1097475611448375341361288,
    2372351152411855952887468, 4938751504349115616271256, 9914360500623798639522822,
    19210021212300917097047240, 35948241109313333280135396, 64992112760482340728140504,
    113529217268359377175389993, 191575531961577248623747632, 312158369849068730155015440,
    490826572117975634037422720, 744071824349835500164459872, 1086299401851652092518380272,
    1525254234460502312000716672, 2056326893316632354815911312, 2656924555534464416239070343,
    3282834035661331541234385384, 3868970920998823042128065520, 4336433119909038502090658664,
    4606415307458358514026719076, 4618733966251325946696130704, 4350364882254026782550312184,
    3826933953518622260783374200, 3122026724222389967026466700, 2341143839080506109427281368,
    1595692945710163447352991996, 973700189622128354202995472, 521199352992073204971092988,
    237195616915404432797401440, 87569189793359692042237812, 23786338481270301808695744,
    3905038815985452733721508],
  [63205303218876, 1580132580471900, 20541723546134700, 184753963255176000, 1291089866905578600,
    7465794209725628280, 37158748902950638600, 163518605881121768200, 648636402537856232500,
    2353305193615236268100, 7897420958268685783940, 24733805265140984453000,
    72813124179535878958400, 202665739111616386246550, 535908505877635750398350,
    1351655821215881103007925, 3262385270514973668445625, 7555758220973046697316375,
    16829178015494797273180475, 36113933279796076345552100, 74771729350233961416852320,
    149530784040503609484822900, 289070779564953600809420700, 540491889745417432192683600,
    977702720525908152725976250, 1711101394928501801080256506, 2896794514912865187816189850,
    4742000202876326068674095250, 7501469129015200742570044650, 11458345973431762216555887900,
    16882980040383433943176438700, 23966057386569517147083325625, 32729313862393085685241788575,
    42927775799030687098346922675, 53970371245031548288388558175, 64895187293245340380207853730,
    74436487312564894938509933200, 81203422828416705949482655825, 83958804471053959236447989125,
    81937987352366009761510459525, 75115672173731447433088253275, 64308544393043883310921654300,
    51052599044111182612214298300, 37248322430935718946792717900, 24695850248378222721578049900,
    14654486198695611553390391690, 7624507345416821995812196250, 3370861195360641509774362700,
    1207503396473159010231303300, 317914453801498709753906550, 50269231935000753247711206],
  [247959266474052, 6446940928325352, 87033702532392252, 811837005789118400, 5876864207348434300,
    35165504454122602560, 180939707651185078960, 822416622873775180160, 3366939838928484835380,
    12598399010770445632760, 43576762800345783588580, 140591345383625821857900,
    426164488073065829023300, 1220921185307806976761670, 3322132061718233179160745,
    8620495675732024328191220, 21404567246449301422355575, 50999609069239993838184600,
    116877910838891285840179605, 258132410590451735889207930, 550274112609207959379196335,
    1133663801340660889630764160, 2259304297151201216090509790, 4358657997667137452465644740,
    8143590227619897650373868640, 14738867801052543757327319692, 25840816304506818902388782820,
    43879794799059791472895248956, 72140445241385814197059996048, 114764654124849031358286887916,
    176535762994261930389175766487, 262333105146495423782155703406,
    376174103199517616799485658771, 519845989320321222300957591558,
    691281158107731007942542925287, 883027075822658628282913821264,
    1081352967158288591077209111369, 1266611525025876018000652468620,
    1415350463880281535675449048109, 1504235140007134890080512243790,
    1515217987942343448887828816995, 1440638032372203385116032798772,
    1286593229136821987797717514343, 1072972219345990265940848672358,
    829653122170565250780406656693, 589490796359962748732418571660,
    380527394079329538537488928182, 219785119184149905613001094060,
    111250887547243331559434278282, 47825402050765180077985605428, 16639273404405426824229960624,
    4250206366729173123162589648, 648159587837292322044592580],
  [973469712824056, 26283682246249512, 367971551447493168, 3555180924784368516,
    26627247521325487764, 164683453806156055680, 875029530258731680560, 4103696556979044774840,
    17321508443745100183680, 66778647898325308818600, 237840554859710521314960,
    789708483612546771816270, 2462428220015934673685910, 7254141665959258078465170,
    20290642974314000837559360, 54112337122710415612650300, 138069756062779112844405210,
    338042011022610308052012360, 796113864582759236388118650, 1807165685700977425793379900,
    3960689782518029430861167610, 8392460503988690752633877160, 17211828118433060940852341520,
    34193778769772950010641797510, 65843337321563801472237824010, 122939164817189260727990641686,
    222620235848258301975065387490, 390963026198254605471925694455,
    665773909816051659680103002877, 1098973124120669563000526801796,
    1757493827589289914116501485770, 2721155321074374041948769556305,
    4075690167268040210335788677931, 5899301507364894780711852930678,
    8242140170303651067761772127134, 11100131523322368317340713573544,
    14387577544177524244697360202150, 17916198749714099711451506594796,
    21390577616287056877539623902998, 24429421652032527854745969988668,
    26617581421026667758775041683832, 27584500674116742446940352326774,
    27093745367043828556618914004134, 25117891516934685920481666213708,
    21871677345055085377818173830824, 17783121589062878275299883112043,
    13404291712128163009841608747539, 9282907930898944148581147341672,
    5839206641003011274879636723094, 3285497097043397165383639862679,
    1619365994321452453328308793739, 677486151483881587469755555527,
    229140147158199234313289776215, 56834885857737872026329563619, 8369746158459876451237414495],
  [3824345300380220, 107081668410646160, 1552684191954369320, 15519456976894683120,
    120126246482291340060, 767093193803564435808, 4204669530306697019568, 20326003052792621184000,
    88372460104449623001900, 350702939496679811141100, 1284999113959290797784990,
    4387042098416960834937540, 14059122337030015324548105, 42550150515645424794671760,
    122234101823453896502484720, 334708762989409551868633200, 876737543999253712063419285,
    2203450858709916615610549200, 5326826562503126997769155780, 12413413938696642626318653320,
    27934838135101504267995713400, 60795966504153470828364627060, 128114900835369431452116741660,
    261659313207686312327878332780, 518325079693118449849610055270,
    996381855849416900815316924664, 1859310450520801326553979037102,
    3368587172497606737668719990576, 5925261964571672321820186957019,
    10117093854584701361198126068120, 16762945378622928780787626301692,
    26939177515706907431238648819156, 41965004832088096050988323641433,
    63317698477048927705945659787860, 92448392901863475095813793724482,
    130480265412075935222262986924796, 177797686572899819511114304834286,
    233578117635480428072288231105936, 295371866105118955602122186996678,
    358880925691900898757339671532716, 418103524894168830575195863189202,
    465966597790937819485250955275144, 495455355737303634764978457006436,
    501072672011518971857107319608624, 480286748685989513512579009599589,
    434508150846395307360119780454752, 369195483628129375230405699222734,
    292891360197932209665674589653024, 215384899920976312008571800386417,
    145498846525075758282724853935928, 89255655739898179086613381157660,
    48962495484099439375376792206168, 23517806785379642299282659034570,
    9583043864826775985617773565852, 3153554534896707501253388453248,
    760177446321617215952918089708, 108229763130494198876766386674],
  [15033633249770520, 435975364243345080, 6539630463650176200, 67547116433435597728,
    539766565957544098712, 3555221581724494434984, 20083762077238208415528,
    99984603183324132306033, 447369867767207067295977, 1825933063426569073238535,
    6876961908759904679339895, 24120818000301338133813450, 79379525291492350672778940,
    246610202054729124365591880, 726973055325656111046279240, 2042176003930059905052699015,
    5486674727774398823907870705, 14141670622088432402602517895, 35059087509039589078066147395,
    83785687778192266205432116905, 193383923895617491530277204365, 431751002497597179327900215295,
    933627713493554820652868616555, 1957501130598851461876470327165,
    3982758486757574548393237825965, 7868620018095973416379807140003,
    15102356495166715935155194178271, 28167401735106825558958149191914,
    51057478041905788084876614936944, 89943773314831370511414736754382,
    153960028968484108412232825101098, 255997512409689747760785330572933,
    413296478016544575842633814362439, 647494050419467872957039311343443,
    983672988085413886537584503918719, 1447909809196523406884188618183896,
    2062925123980446992771113070121600, 2841774111588966609316918780441758,
    3780124123425598777522413800483658, 4848491586749508339624821010966659,
    5986659542733000217238820943562473, 7103006385906168824897408712496167,
    8081239057961580676946212403695515, 8795663920165174903984384832015925,
    9133716259783448133501664409302299, 9021413940936040173092749446442761,
    8444988032752852763440836543175245, 7461154446557302145869127768656602,
    6190832356684954672282224704848986, 4795648605331993664361243183370296,
    3443120763378882312348299851364964, 2270511222324648975739230645571711,
    1359346511877512615202004989977345, 727550074066343214893785787952816,
    340811554508782708728107463670616, 135363659181149415932643636734467,
    43375340603667736442139468522273, 10169535380345835959185199811036,
    1401339928894270498672048350240],
  [59132290782430712, 1773968723472921360, 27496515213830281080, 293181712685793562400,
    2416259850965181661440, 16400073322578698750382, 95395555564322964883625,
    488662606013154668645760, 2248275140895547598566725, 9430007169699417930244980,
    36477839682147460788621612, 131345019333662442408090900, 443532872570233729359844950,
    1413363716849646395373433950, 4272090186131000236668941325, 12301914441973354766385011880,
    33872725815083156449485016875, 89461070509292040351288053250, 227240700212538936323060853150,
    556413458637589311008302280550, 1315869996813323289408352281510,
    3010564230387513610763793411900, 6672738514223046929881036330350,
    14344364131087314643057036569600, 29935524178963640614067212034070,
    60693746510621700080959298947272, 119618451069653800560646168014330,
    229257392242940566807665391803500, 427391841945938016369128169099840,
    775087260426102578159007026293800, 1367353108328810921410357515369332,
    2346086080855675564217941804237740, 3913932317755430777910984714871950,
    6346127584905243225659392703300570, 9995361184941899255014982844431520,
    15282656076278075713874110779812982, 22665964291784251285686861720332680,
    32578831230972000277172250499577130, 45335451204087965552821662715752915,
    61006700359132785905175201930460120, 79284143785380308442054221617711563,
    99363306876540630145397141261845620, 119889091046591202670210203999114010,
    139008330131096879560456378873848360, 154561044482531263930015537121582820,
    164409525329558709725604276361565346, 166858361845277244102504719405329050,
    161070546992094234342281829612744450, 147357793961618093970144179956685820,
    127231918079346031685051887734005640, 103164133579842187355580189233760672,
    78087099698197832355969254757505080, 54775220978182648281040558069721280,
    35284672277532553148956554901870590, 20631332764321621989142990797440265,
    10781268337793393991185873593088844, 4928881882410499087641230982922095,
    1909536207018504060440152086375930, 596265181401425715689831067199995,
    136071020653204394880810609955200, 18166243188475272776549778728529],
  [232714176627630544, 7214139475456546864, 115426231607304749824, 1269237663963136213885,
    10778375260049297048995, 75320370897511536529684, 450745418883135369970914,
    2373845475154333296712029, 11221716133915452700962441, 48332174710194799286180052,
    191883207905896866233408184, 708752761979243812948955838, 2454090862081655988668353338,
    8015555352526278186901200930, 24824892125292483132923532840, 73225317830414921877468306180,
    206479735419770229216243602550, 558368773348509399835445272050,
    1452041805624054248082805010370, 3639733037993471302155984984090,
    8811809544602243183581099767510, 20640096902967448112771146829970,
    46842849166799979838948605815850, 103132059474430386372345751009941,
    220498984587146998917094510588203, 458187944674533400430961646055700,
    925957941980729442122107131063084, 1820816707255628642339139102417316,
    3485143805124952513647322027395808, 6494508278903213098602995009736910,
    11783587588833801978935955777320478, 20815893449843741028324093703333155,
    35795454974705885310030829910246937, 59903959143674029787880207327411130,
    97523528249759643559628464226693638, 154373876496295806138079731826386289,
    237457688432745834547626199036239277, 354680306081278454409148960554597643,
    514006477153302970784868019193425453, 722059623439456695852251531617596325,
    982177476249957567935183376309653917, 1292117779329325568109837876168196306,
    1641838137553119184932001094498598374, 2011994830375318395212121664920881000,
    2373922294222058023343048438200210070, 2691755601398484122184568216524870542,
    2926969421163745525859843346826069976, 3044932307285794100046544716762657239,
    3022276432704282631205210787057411727, 2853215536844660720255157270277442926,
    2552780741731514775184333819078924468, 2155462315261224924704574901764236518,
    1709030014330129752019005676604795254, 1264848853103034346261644599361297748,
    867419603629378463585499696989745678, 546194565095606211473190493487950761,
    312111461906629261965319782694802193, 159349011759615770883415827157323118,
    71145265030038512871769986917203960, 26903585548793613776443282016030464,
    8192192143500581370263311561664590, 1820965760269391495035498682805310,
    235764115594022440955907579850690],
  [916312070471295267, 29321986255081448544, 483812773208843900976, 5481434339624165335392,
    47921233127442922825368, 344494294782888756858912, 2119293780141415376385264,
    11466211844128730468198496, 55650954603622838974797612, 245953748156995927612710944,
    1001463105520526324371871056, 3792010442995899126267384672, 13454164788657088549312722456,
    45011594279946240453521240352, 142743132186621207578216551728, 431000900019724200101850690720,
    1243757432987698457192305765950, 3441392471533665403477437553440,
    9155515531541238533354154678960, 23475947877012322340285716561440,
    58137039454645876876989734254680, 139297892137278737060576650415136,
    323414961004083421421333312968272, 728556835556560202947997915079456,
    1594153190512179941168465131344660, 3391215008637201769201823901296736,
    7018774932087973313113201543813488, 14141729523830634784166189380603040,
    27750498846010465956358340295319912, 53051721948497618402484048618242784,
    98825061902343751136710853778696176, 179390876612721024610620508658903200,
    317304953979135871596357375010731321, 546798444181939797273445894749963776,
    917776930427179055741286634172689888, 1499851233259626279224113210329742080,
    2385389063245002310348769671294519488, 3690001275348345192903045753688690944,
    5548346787897343567167474848888350272, 8102899953702188564034357621817994880,
    11483708027237073278134620638891211264, 15778520107522430697803688603925915104,
    20995199748172065108733034032052324032, 27021889826570181851535048959613000512,
    33594283823287064974916653621673331600, 40282233504278909805542325777181793280,
    46508067950599303433224062043234300704, 51604785778007456610922891525796447040,
    54913216077710160268352111019307213928, 55904528950902769411190090979089423488,
    54301886232527121463296557419091921376, 50167392508921896781750279216555148960,
    43923295437618274979847947403986517280, 36290844825336467965786797587285611968,
    28154856518893587161496684610951645824, 20386860049234714797116181864324657120,
    13677166308354603576590710857098576760, 8423640118120155150079500982162758080,
    4707100151394788340517583808194085040, 2349422836871607447364421014714665120,
    1025062472225334796370844990127526960, 378595957530856802935301687936742208,
    112495355149154505158434054046837712, 24372694047187369135415708426767360,
    3063024986242832160732072872280371]]

/-- `a_{n,k}` from the table (`0` outside it). -/
def dataCoeff (n k : ℕ) : ℤ := (dataTable.getD (n - 1) []).getD k 0

/-- `B_n(y) = Σ_{k ≤ 2n} a_{n,k} y^k` with the coefficients of the table. -/
def dataB (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range (2 * n + 1), C (dataCoeff n k : ℚ) * X ^ k

/-- `ξ₀ = (1 - y)/4 = v/(1 + v)²` as a power series in `v = tanh K`. -/
def xi0V : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

/-- `y = e^{-4K} = (1 - v)²/(1 + v)²` as a power series in `v = tanh K`. -/
def yV : ℚ⟦X⟧ := (1 - PowerSeries.X) ^ 2 * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

/-- The row `ξ₀ⁿ B_n(y)` of (eq:thermal-row), with `B_n` from the table, as a series in `v`. -/
def thermalRow (n : ℕ) : ℚ⟦X⟧ := xi0V ^ n * aeval yV (dataB n)

/-- `χ₂ = 1 + 2 Σ_{n ≥ 1} ξ₀ⁿ B_n(y)` (eq:ht-cumulants) with the rows `n ≤ 32` of the table. Since
`ξ₀ⁿ B_n(y) = O(vⁿ)`, the coefficients of `v⁰, …, v³²` are those of the full series. -/
def chi2V : ℚ⟦X⟧ := 1 + 2 * ∑ n ∈ Finset.Icc 1 32, thermalRow n

/-- `χ₄ = -2 - 4 Σ_{n ≥ 1} (3n + 1) ξ₀ⁿ B_n(y)` (eq:chi4-moments), rows `n ≤ 32`. -/
def chi4V : ℚ⟦X⟧ := -2 - 4 * ∑ n ∈ Finset.Icc 1 32, ((3 * n + 1 : ℕ) : ℚ⟦X⟧) * thermalRow n

/-- `c_r = [v^r] χ₂`, the coefficient used by the ratio method. -/
def chiCoeff (r : ℕ) : ℚ := PowerSeries.coeff r chi2V

/-- `K = artanh v = Σ_{i odd} vⁱ/i` as a power series in `v`. -/
def artanhV : ℚ⟦X⟧ := PowerSeries.mk fun (i : ℕ) ↦ if Odd i then (i : ℚ)⁻¹ else 0

/-- `ψ_3D(y, 0) - log 2 = 3K - Σ_{n ≥ 1} ξ₀ⁿ B_n(y)/n` ((eq:field) at `h = 0`, as in
`truncatedPressure`) with the rows `n ≤ 32`, as a series in `v`. -/
def pressureV : ℚ⟦X⟧ :=
  3 * artanhV - ∑ n ∈ Finset.Icc (1 : ℕ) 32, PowerSeries.C (1 / (n : ℚ)) * thermalRow n

/-- `d/dK = (1 - v²) d/dv` on series in `v = tanh K`. -/
def dK (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 - PowerSeries.X ^ 2) * PowerSeries.derivative f

/-- The specific heat per spin at zero field, `c/k_B = K² d²ψ_3D/dK²`, from a series `ψ` in `v`. -/
def heatOf (ψ : ℚ⟦X⟧) : ℚ⟦X⟧ := artanhV ^ 2 * dK (dK ψ)

/-- The coefficients `g_1, …, g_16` of `v², …, v³²` in `ψ_3D(y, 0) - log 2 - 3 log cosh K` from
the free-energy series of Arisue and Fujiwara [table I], as transcribed in ref. [DataSet]
(`alpha/literature/heat_check.py`). -/
def afCoeffs : List ℚ := [
  0, 3, 22, 375/2, 1980, 24044, 319170, 18059031/4, 201010408/3, 5162283633/5, 16397040750,
  266958797382, 4437596650548, 525549581866326/7, 6448284363491202/5, 179577198475709847/8]

/-- `3 log cosh K + Σ_j g_j v^{2j}` as a series in `v` (`log cosh K = Σ_{j ≥ 1} v^{2j}/(2j)`),
`j ≤ 16`. -/
def afPressureV : ℚ⟦X⟧ :=
  PowerSeries.mk fun (i : ℕ) ↦
    if Even i ∧ 0 < i then 3 / (i : ℚ) + afCoeffs.getD (i / 2 - 1) 0 else 0

/-- `x` rounds to the decimal `m · 10^{-e}` (`e` digits after the point): `(m - ½) 10^{-e} ≤ x <
(m + ½) 10^{-e}`. -/
def RoundsTo (x : ℝ) (m : ℤ) (e : ℕ) : Prop :=
  ((m : ℝ) - 1 / 2) / 10 ^ e ≤ x ∧ x < ((m : ℝ) + 1 / 2) / 10 ^ e

/-! ### The critical coupling (appendix D.1) -/

/-- `ℓ_r = log(c_{r-2}²/(c_r c_{r-4}))`. -/
def ellMR (r : ℕ) : ℝ :=
  Real.log ((chiCoeff (r - 2) : ℝ) ^ 2 / ((chiCoeff r : ℝ) * chiCoeff (r - 4)))

/-- `s_r = (ℓ_r⁻¹ + ℓ_{r-1}⁻¹)/2`. -/
def sMR (r : ℕ) : ℝ := ((ellMR r)⁻¹ + (ellMR (r - 1))⁻¹) / 2

/-- The modified ratio approximant (eq:modified-ratio) to `tanh K_c`, with the positive fourth
root. -/
def modRatio (r : ℕ) : ℝ :=
  ((chiCoeff (r - 2) : ℝ) * chiCoeff (r - 3) / ((chiCoeff r : ℝ) * chiCoeff (r - 1))) ^
      (1 / 4 : ℝ) *
    Real.exp ((sMR r + sMR (r - 2)) / (2 * sMR r * (sMR r - sMR (r - 2))))

/-- The intercept `A` of the unweighted least-squares line `y ≈ A + B x` through the points
`(x i, y i)`, `i ∈ s`. (The paper says "fit"; ref. [DataSet] uses unweighted least squares.) -/
def lsIntercept (s : Finset ℕ) (x y : ℕ → ℝ) : ℝ :=
  ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i) - (∑ i ∈ s, x i) * ∑ i ∈ s, x i * y i) /
    ((s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i) ^ 2)

/-- The last `w` orders `r ≤ 32` of parity `p`: `32 - p, 30 - p, …` (`w` of them). -/
def lastOrders (w p : ℕ) : Finset ℕ := (Finset.range w).image fun (i : ℕ) ↦ 32 - p - 2 * i

/-- The intercept of the fit of `M_r`, `r` among the last `w` orders of parity `p`, to a constant
plus a term proportional to `r^{-1-δ}`. -/
def parityIntercept (δ : ℝ) (w p : ℕ) : ℝ :=
  lsIntercept (lastOrders w p) (fun r ↦ (r : ℝ) ^ (-1 - δ)) modRatio

/-- The estimate of `tanh K_c` for the choice `(δ, w)`: the mean of the even and odd intercepts. -/
def tanhKcEst (δ : ℝ) (w : ℕ) : ℝ := (parityIntercept δ w 0 + parityIntercept δ w 1) / 2

/-- The correction exponents tested, `δ = 0.40, 0.45, …, 0.80, 1.00`. -/
def deltaGrid : Fin 10 → ℝ := ![0.40, 0.45, 0.50, 0.55, 0.60, 0.65, 0.70, 0.75, 0.80, 1.00]

/-! ### The specific-heat fit (appendix D.2) -/

/-- The coefficient of `z^j`, `j ≥ 1`, in `((1 - z)^{-(α - δ)} - 1)/(α - δ)` (`-log(1 - z)` at
`α = δ`): `(p + 1)(p + 2)⋯(p + j - 1)/j!` with `p = α - δ`. -/
def heatBasis (α δ : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range (j - 1), (α - δ + ((i : ℝ) + 1))) / (j.factorial : ℝ)

/-- The fitted coefficients: `[z^j] c/k_B` with `z = (tanh K/tanh K_c)²`, that is
`[v^{2j}] c/k_B · v_c^{2j}` with `v_c = tanh K_c`. -/
def heatTarget (vc : ℝ) (j : ℕ) : ℝ :=
  ((PowerSeries.coeff (2 * j) (heatOf pressureV) : ℚ) : ℝ) * vc ^ (2 * j)

/-- The residual sum of squares of (eq:heat-fit) for the coefficients `j ∈ js`, correction
exponents `δs` (the leading term is `δ = 0`), amplitudes `A`: residuals relative to the
coefficient (`rel = true`) or absolute (`rel = false`). -/
def heatRSS (vc α : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool) (A : Fin δs.length → ℝ) : ℝ :=
  ∑ j ∈ js, ((∑ i, A i * heatBasis α (δs.get i) j - heatTarget vc j) /
    (if rel then heatTarget vc j else 1)) ^ 2

/-- The profile `L(α)`: the least residual sum of squares over the amplitudes `A_δ`. -/
def heatProfile (vc : ℝ) (δs : List ℝ) (js : Finset ℕ) (rel : Bool) (α : ℝ) : ℝ :=
  ⨅ A : Fin δs.length → ℝ, heatRSS vc α δs js rel A

/-! ### The fourth-order susceptibility and the Padé estimate (appendix D.2) -/

/-- `Y = -χ₄/(2χ₂²)` as a series in `v`. -/
def YV : ℚ⟦X⟧ := -(1 / 2 : ℚ) • (chi4V * (chi2V ^ 2)⁻¹)

/-- `(v_c - v) d log Y/dv` as a series in `v`, for a value `v_c` of `tanh K_c`. -/
def logDerivV (vc : ℚ) : ℚ⟦X⟧ :=
  (PowerSeries.C vc - PowerSeries.X) * PowerSeries.derivative YV * YV⁻¹

/-- `z(w) = 1 - (1 - w)^{1/θ}`: `[wⁱ] = -(-1)ⁱ binom(1/θ, i)`, `i ≥ 1`. -/
def zW (θ : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun (i : ℕ) ↦
    if i = 0 then 0 else -(-1) ^ i * (descPochhammer ℚ i).eval θ⁻¹ / (i.factorial : ℚ)

/-- The new variable: `tanh K = v_c x(w)` with `x = z/(1 + a - a z)`. For `a = 1` this is
`w = 1 - ((v_c - v)/(v_c + v))^θ`, the variable of the selected fit; ref. [DataSet] also varies
`a`. -/
def xW (θ a : ℚ) : ℚ⟦X⟧ := zW θ * (1 + PowerSeries.C a - PowerSeries.C a * zW θ)⁻¹

/-- The series in `w` that is continued: `(v_c - v) d log Y/dv` at `v = v_c x(w)`. -/
def roskiesSeries (vc θ a : ℚ) : ℚ⟦X⟧ := (logDerivV vc).subst (PowerSeries.C vc * xW θ a)

/-- `(P, Q)` is an `[L/M]` Padé pair of `f`: `deg P ≤ L`, `deg Q ≤ M`, `Q(0) = 1` and
`Q f - P = O(w^{L+M+1})`. -/
def IsPadePair (f : ℚ⟦X⟧) (L M : ℕ) (P Q : ℚ[X]) : Prop :=
  P.natDegree ≤ L ∧ Q.natDegree ≤ M ∧ Q.coeff 0 = 1 ∧
    ∀ i ≤ L + M, PowerSeries.coeff i ((Q : ℚ⟦X⟧) * f - (P : ℚ⟦X⟧)) = 0

/-- The `[L/M]` Padé approximant of `f` at `w = 1` exists (a Padé pair with `Q(1) ≠ 0`) and every
Padé pair with `Q(1) ≠ 0` has a value `P(1)/Q(1)` with the property `p`. -/
def PadeAtOne (f : ℚ⟦X⟧) (L M : ℕ) (p : ℝ → Prop) : Prop :=
  (∃ P Q : ℚ[X], IsPadePair f L M P Q ∧ Q.eval 1 ≠ 0) ∧
    ∀ P Q : ℚ[X], IsPadePair f L M P Q → Q.eval 1 ≠ 0 → p ((P.eval 1 / Q.eval 1 : ℚ) : ℝ)

/-! ## 19. Critical behaviour and the revision of 17 December (fc27c1f): definitions -/

/-! ## Section 8.1: the critical temperature -/

/-- `X_N(y) = 1 + Σ_{n=1}^N m_n(y) = 1 + 2 Σ_{n=1}^N ((1 - y)/4)^n B_n(y)`
(eq:critical-polynomial). -/
def critX (N : ℕ) (y : ℝ) : ℝ := 1 + ∑ n ∈ Finset.Icc 1 N, moment n y

/-- `4^N X_N(y)` as a polynomial in `ℚ[y]` (it has integer coefficients). -/
def critXPoly (N : ℕ) : ℚ[X] :=
  C ((4 : ℚ) ^ N) + ∑ n ∈ Finset.Icc 1 N, C (2 * (4 : ℚ) ^ (N - n)) * (1 - X) ^ n * Bpoly n

/-- `K_c = J/(k_B T_c)`: the infimum of the couplings at which the spontaneous magnetization is
positive (section 8.1, first sentence). -/
def critCoupling : ℝ := sInf {K : ℝ | 0 < K ∧ 0 < spontaneousMag (Real.exp (-4 * K))}

/-- The roots in `(0, 1)` of `[4^N X_N(y)]^4 = (N + 1) 4^{4N}` (eq:critical-root). -/
def critRoots (N : ℕ) : Set ℝ :=
  {y | y ∈ Set.Ioo 0 1 ∧ (aeval y (critXPoly N)) ^ 4 = ((N : ℝ) + 1) * 4 ^ (4 * N)}

/-- `y_N`, the largest root (the supremum; the theorem asserts that it is a root). -/
def critY (N : ℕ) : ℝ := sSup (critRoots N)

/-- `K_N = -¼ log y_N`. -/
def critK (N : ℕ) : ℝ := couplingOf (critY N)

/-- `min_{1 ≤ n ≤ N} 1/(K_n √(1 - (n + 1)^{-1/2}))`, the upper bound on `k_B T_c/J` of
(eq:critical-limit); the index `n : Fin N` stands for the order `n + 1`. -/
def critTBound (N : ℕ) : ℝ :=
  ⨅ n : Fin N, 1 / (critK ((n : ℕ) + 1) * Real.sqrt (1 - 1 / Real.sqrt (((n : ℕ) : ℝ) + 2)))

/-! ## Section 8.2: the specific-heat exponent -/

/-- `p(τ) = ψ_3D(e^{-4K_c(1 - τ)}, 0)`, `τ = 1 - K/K_c`. -/
def heatP (τ : ℝ) : ℝ := pressure3D (Real.exp (-4 * critCoupling * (1 - τ))) 0

/-- `p_N(τ) = ψ^{[N]}(y_N^{1 - τ}, 0)`. -/
def heatPN (N : ℕ) (τ : ℝ) : ℝ := truncatedPressure N (critY N ^ (1 - τ)) 0

/-- The second difference `(p(d) - 2p(2d) + p(3d))/d²` of (eq:critical-difference). -/
def secondDiff (p : ℝ → ℝ) (d : ℝ) : ℝ := (p d - 2 * p (2 * d) + p (3 * d)) / d ^ 2

/-! ## Section 6: differential transcendence at fixed temperature -/

/-! ## Section 6: exclusion of Onsager-type integrals at fixed temperature -/

/-- A real function `g` is differentially algebraic over `ℂ(x)` on the set `I`: a nonzero
polynomial in `x, g, g', …, g^{(r)}` with complex coefficients vanishes on `I`. -/
def IsDiffAlgOnReal (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (P : MvPolynomial (Option (Fin (r + 1))) ℂ), P ≠ 0 ∧
    ∀ x ∈ I, MvPolynomial.eval
      (fun o ↦ o.elim (x : ℂ) fun j ↦ ((iteratedDeriv (j : ℕ) g x : ℝ) : ℂ)) P = 0

/-- A real function `g` is D-finite (holonomic) on `I`: a nontrivial homogeneous linear
differential equation with polynomial coefficients holds on `I`. -/
def IsDFiniteOnReal (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → ℂ[X]), p ≠ 0 ∧
    ∀ x ∈ I, ∑ j, (p j).eval (x : ℂ) * ((iteratedDeriv (j : ℕ) g x : ℝ) : ℂ) = 0

/-- The pressure as a function of `ξ ∈ (0, ξ₀)`: `ψ_3D(y, h(ξ))` with `h(ξ) > 0`,
`sinh² h = ξ₀/ξ - 1`, so that `ξ = (1 - y)/(4 cosh² h)`. -/
def pressureXi (y ξ : ℝ) : ℝ := pressure3D y (Real.arsinh (Real.sqrt ((1 - y) / (4 * ξ) - 1)))

/-- The neighbourhood `B(c, ε) × {1 - ε < |z_j| < 1 + ε}^m` of `{c} × 𝕋^m` (copy of the library's
`p2R_nbhd`). -/
def torusNbhd (c : ℂ) (ε : ℝ) (m : ℕ) : Set (Option (Fin m) → ℂ) :=
  Set.pi Set.univ fun o ↦ o.elim (Metric.ball c ε) fun _ ↦ {z | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}

/-- The point `(ξ, e^{iθ_1}, …, e^{iθ_m})` (copy of `p2R_pt`). -/
def torusPt {m : ℕ} (ξ : ℂ) (θ : Fin m → ℝ) : Option (Fin m) → ℂ :=
  fun o ↦ o.elim ξ fun j ↦ Complex.exp (θ j * Complex.I)

/-- `[0, 2π]^m` (copy of `p2R_cube`). -/
def torusCube (m : ℕ) : Set (Fin m → ℝ) := Set.Icc 0 fun _ ↦ 2 * Real.pi

/-- `∫_{𝕋^m} Φ(ξ, z) ∏_j dz_j/(2πi z_j) = (2π)^{-m} ∫_{[0,2π]^m} Φ(ξ, e^{iθ}) dθ` (copy of
`p2R_torusMean`). -/
def torusAvg (m : ℕ) (Φ : (Option (Fin m) → ℂ) → ℂ) (ξ : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ m * ∫ θ in torusCube m, Φ (torusPt ξ θ)

/-- The data of a representation (eq:excluded-onsager) at a fixed temperature:
`A(ξ) + Σ_{ℓ=1}^N c_ℓ ∫_{𝕋^{m_ℓ}} log P_ℓ(ξ, z) ∏ dz_j/(2πi z_j)`, `Λ_ℓ` the branch of `log P_ℓ`. -/
structure OnsagerData where
  A : ℂ → ℂ
  N : ℕ
  coef : Fin N → ℂ
  m : Fin N → ℕ
  P : ∀ l, (Option (Fin (m l)) → ℂ) → ℂ
  Λ : ∀ l, (Option (Fin (m l)) → ℂ) → ℂ

/-- The hypotheses of `thm:magnetic-onsager` at the base point `ξ_c`: `A` is analytic at `ξ_c` and
differentially algebraic over `ℂ(ξ)` there; each `P_ℓ` is algebraic over `ℂ(ξ, z)` (a nonzero
polynomial over `ℂ[ξ, z]` annihilates it), and `Λ_ℓ` is a branch of `log P_ℓ` holomorphic jointly
in `ξ` and `z` near `{ξ_c} × 𝕋^{m_ℓ}`. -/
def OnsagerData.ValidAt (R : OnsagerData) (ξc : ℂ) : Prop :=
  AnalyticAt ℂ R.A ξc ∧
  (∃ (r : ℕ) (Q : MvPolynomial (Option (Fin (r + 1))) ℂ), Q ≠ 0 ∧
    ∀ᶠ ξ in 𝓝 ξc, MvPolynomial.eval (fun o ↦ o.elim ξ fun j ↦ iteratedDeriv (j : ℕ) R.A ξ) Q = 0) ∧
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ l,
    AnalyticOnNhd ℂ (R.P l) (torusNbhd ξc ε (R.m l)) ∧
    AnalyticOnNhd ℂ (R.Λ l) (torusNbhd ξc ε (R.m l)) ∧
    (∀ x ∈ torusNbhd ξc ε (R.m l), Complex.exp (R.Λ l x) = R.P l x) ∧
    ∃ Qa : Polynomial (MvPolynomial (Option (Fin (R.m l))) ℂ), Qa ≠ 0 ∧
      ∀ x ∈ torusNbhd ξc ε (R.m l), (Qa.map (MvPolynomial.eval x)).eval (R.P l x) = 0

/-- The value of the representation at `ξ`. -/
def OnsagerData.eval (R : OnsagerData) (ξ : ℂ) : ℂ :=
  R.A ξ + ∑ l, R.coef l * torusAvg (R.m l) (R.Λ l) ξ

/-! ## Section 8.3: the susceptibilities (moved from appendix C into the main text) -/

/-! ## Sanity checks of the definitions (not proposals) -/

end IsingGalois
