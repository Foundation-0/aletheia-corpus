import Ising.PaperII.DifferentialAlgebra.Closure.Hahn

set_option autoImplicit false

/-!
# Paper II, Appendix I: the formal convention (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.341-354: "In the formal case we use a
common iterated Laurent series field in the angular variables, with `ξ`-powers bounded below.
Residues are then taken coefficientwise in `ξ`."

* `p2R_laurent E c`: the field of germs `E((ξ - c))`, the formal Laurent series in the local
  parameter `ξ - c` with the derivation `d/dξ`; the coordinate is `ξ = c + (ξ - c)`. For `c = 0`
  this is the field `E((ξ))` of the formal case. For `E = ℂ` the Taylor expansion at `c` embeds
  the analytic germs at the point `c` in this field.
* `p2R_Ang E m`: a ring of angular functions, with invertible coordinates `z_1, …, z_m`, the
  partial derivatives `∂_{z_j}`, and an `E`-valued residue that vanishes on derivatives.
* `p2R_angInt A c`: the convention of angular integration with integrands `A((ξ - c))`,
  coefficientwise derivatives in `z` and coefficientwise residues.
* `p2R_iterated E m`: the angular ring `E((z_1, …, z_m))` of iterated Laurent series (Hahn series
  on `ℤ^m` with the lexicographic order; a subset of `ℤ^m` is well-ordered for this order exactly
  if it is the support of an iterated Laurent series; the isomorphism with `E((z_{m-1}))⋯((z_0))` is
  `p2W_iterated_laurent`), with
  `Res_z = [z_1⁻¹ ⋯ z_m⁻¹]`. `p2R_formalInt E m c` is the resulting convention: literally the
  formal case of the paper for `c = 0`.
* `p2R_formal_mean_coeff`: `[ξ^n] ⟨Φ⟩_m = [z^0] [ξ^n] Φ`.
* `p2R_compFormal`: substitution of power series is a composition of germs.
* `p2R_laurentExpansion`: the inclusion `E⟦ξ⟧ ⊆ E((ξ))`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

universe u

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-! ## Laurent series as germs -/

/-- The derivation `d/dξ` of `R((ξ - c))`: `(ξ-c)^n ↦ n (ξ-c)^{n-1}`. -/
def p2R_lsD (E R : Type*) [Field E] [CommRing R] [Algebra E R] :
    Derivation E (HahnSeries ℤ R) (HahnSeries ℤ R) :=
  p2R_hahnD (AddMonoidHom.id ℤ) 1

/-- Coefficients of the derivative of a Laurent series. -/
theorem p2R_lsD_coeff {E R : Type*} [Field E] [CommRing R] [Algebra E R] (f : HahnSeries ℤ R)
    (n : ℤ) : (p2R_lsD E R f).coeff n = (n + 1) • f.coeff (n + 1) :=
  p2R_hahnD_coeff _ _ _ _

/-- The coordinate `ξ = c + (ξ - c)` in `R((ξ - c))`, `c ∈ E`. -/
def p2R_lsX {E : Type*} (R : Type*) [Field E] [CommRing R] [Algebra E R] (c : E) : HahnSeries ℤ R :=
  algebraMap E (HahnSeries ℤ R) c + HahnSeries.single 1 1

/-- `d/dξ ξ = 1`. -/
theorem p2R_lsD_lsX {E R : Type*} [Field E] [CommRing R] [Algebra E R] (c : E) :
    p2R_lsD E R (p2R_lsX R c) = 1 := by
  rw [p2R_lsX, map_add, Derivation.map_algebraMap, zero_add]
  ext n
  rw [p2R_lsD_coeff, HahnSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [HahnSeries.coeff_single_of_ne (by omega), smul_zero]
    simp only [hn, ↓reduceIte]

/-- **The field of germs `E((ξ - c))`**: formal Laurent series in the local parameter at the
point `c ∈ E`, with the derivation `d/dξ`. The coordinate is `ξ = c + (ξ - c)`. -/
def p2R_laurent (E : Type u) [Field E] (c : E) : p2R_GermField E where
  K := HahnSeries ℤ E
  field := inferInstance
  algebra := HahnSeries.instAlgebra
  d := p2R_lsD E E
  x := p2R_lsX E c
  d_x := p2R_lsD_lsX c

/-- A Laurent series as an element of the field of germs. -/
def p2R_toGerm {E : Type u} [Field E] (c : E) (f : LaurentSeries E) : (p2R_laurent E c).K := f

/-- The derivative of a power series, as a Laurent series. -/
theorem p2R_lsD_ofPowerSeries {E R : Type*} [Field E] [CommRing R] [Algebra E R] (G : R⟦X⟧) :
    p2R_lsD E R (HahnSeries.ofPowerSeries ℤ R G) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative G) := by
  ext n
  rw [p2R_lsD_coeff]
  rcases lt_trichotomy n (-1) with hn | rfl | hn
  · have h1 : ∀ (F : R⟦X⟧) (k : ℤ), k < 0 → (HahnSeries.ofPowerSeries ℤ R F).coeff k = 0 := by
      intro F k hk
      rw [PowerSeries.coeff_coe]
      simp only [hk, ↓reduceIte]
    rw [h1 _ _ (by omega), h1 _ _ (by omega), smul_zero]
  · rw [neg_add_cancel, zero_smul, PowerSeries.coeff_coe]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    have hk : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hk, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_derivative, zsmul_eq_mul, mul_comm]
    push_cast
    ring

/-- The inclusion of `E⟦X⟧` in `E((ξ - c))`, `X = ξ - c`, as a homomorphism of `E`-algebras. -/
def p2R_ofPS (E : Type u) [Field E] (c : E) : E⟦X⟧ →ₐ[E] (p2R_laurent E c).K where
  __ := HahnSeries.ofPowerSeries ℤ E
  commutes' r := by
    change HahnSeries.ofPowerSeries ℤ E (algebraMap E E⟦X⟧ r) = algebraMap E (HahnSeries ℤ E) r
    rw [HahnSeries.algebraMap_apply, ← PowerSeries.C_eq_algebraMap, HahnSeries.ofPowerSeries_C]
    rfl

/-- The inclusion commutes with the derivations. -/
theorem p2R_ofPS_d (E : Type u) [Field E] (c : E) (G : E⟦X⟧) :
    p2R_ofPS E c (PowerSeries.derivative G) = (p2R_laurent E c).d (p2R_ofPS E c G) :=
  (p2R_lsD_ofPowerSeries (E := E) G).symm

/-- **The inclusion `E⟦ξ⟧ ⊆ E((ξ))`** is an expansion in the field of germs at `0`. -/
def p2R_laurentExpansion (E : Type u) [Field E] : p2R_Expansion (p2R_laurent E 0) where
  map := p2R_ofPS E 0
  map_X := by
    change HahnSeries.ofPowerSeries ℤ E PowerSeries.X = p2R_lsX E 0
    rw [HahnSeries.ofPowerSeries_X, p2R_lsX, map_zero, zero_add]
  map_d := p2R_ofPS_d E 0

/-! ## Angular rings -/

/-- **A ring of angular functions in `z_1, …, z_m`** over the field `E` of constants: a domain
with invertible coordinates `z_j`, commuting partial derivatives `∂_{z_j}`, and an `E`-linear
residue that vanishes on every `∂_{z_j}`-derivative. -/
structure p2R_Ang (E : Type u) [Field E] (m : ℕ) where
  /-- The angular functions. -/
  R : Type u
  /-- They form a commutative ring. -/
  [ring : CommRing R]
  /-- Without zero divisors. -/
  [domain : IsDomain R]
  /-- Containing the constants. -/
  [algebra : Algebra E R]
  /-- The angular variables. -/
  z : Fin m → R
  /-- The partial derivatives. -/
  dz : Fin m → Derivation E R R
  /-- `∂_{z_i} z_j = δ_{ij}`. -/
  dz_z : ∀ i j, dz i (z j) = if i = j then 1 else 0
  /-- The partial derivatives commute. -/
  dz_comm : ∀ i j f, dz i (dz j f) = dz j (dz i f)
  /-- The angular variables are invertible. -/
  isUnit_z : ∀ j, IsUnit (z j)
  /-- The residue, the coefficient of `(z_1 ⋯ z_m)⁻¹`. -/
  res : R →ₗ[E] E
  /-- Integration by parts. -/
  res_dz : ∀ j f, res (dz j f) = 0

attribute [instance] p2R_Ang.ring p2R_Ang.domain p2R_Ang.algebra

/-- Multiplication by the coordinate `ξ = c + (ξ - c)`. -/
theorem p2R_lsX_mul_coeff {E R : Type*} [Field E] [CommRing R] [Algebra E R] (c : E)
    (f : HahnSeries ℤ R) (n : ℤ) :
    (p2R_lsX R c * f).coeff n = c • f.coeff n + f.coeff (n - 1) := by
  rw [p2R_lsX, add_mul, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single_mul, one_mul,
    ← Algebra.smul_def]
  rfl

/-- **The coefficientwise convention of angular integration**: the integrands are the Laurent
series in `ξ - c` with coefficients in an angular ring `A`; the angular derivatives and the
residue are taken coefficientwise in `ξ`. -/
def p2R_angInt {E : Type u} [Field E] {m : ℕ} (A : p2R_Ang E m) (c : E) :
    p2R_TorusInt (p2R_laurent E c) m where
  H := HahnSeries ℤ A.R
  ring := inferInstance
  domain := inferInstance
  algebra := HahnSeries.instAlgebra
  v := fun o ↦ o.elim (p2R_lsX A.R c) fun j ↦ HahnSeries.C (A.z j)
  D := fun o ↦ o.elim (p2R_lsD E A.R) fun j ↦ p2R_coeffDer (A.dz j)
  D_v := by
    rintro (_ | i) (_ | j)
    · simpa using p2R_lsD_lsX c
    · simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ↓reduceIte]
      ext n
      rw [p2R_lsD_coeff, HahnSeries.coeff_zero, HahnSeries.C_apply]
      by_cases hn : n + 1 = 0
      · rw [hn, zero_smul]
      · rw [HahnSeries.coeff_single_of_ne hn, smul_zero]
    · simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ↓reduceIte]
      rw [p2R_lsX, map_add, Derivation.map_algebraMap, zero_add]
      ext n
      rw [p2R_coeffDer_coeff, HahnSeries.coeff_zero]
      by_cases hn : n = 1
      · rw [hn, HahnSeries.coeff_single_same, Derivation.map_one_eq_zero]
      · rw [HahnSeries.coeff_single_of_ne hn, map_zero]
    · simp only [Option.elim_some, Option.some.injEq]
      ext n
      rw [p2R_coeffDer_coeff, HahnSeries.C_apply]
      by_cases hn : n = 0
      · rw [hn, HahnSeries.coeff_single_same, A.dz_z]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, HahnSeries.coeff_one]
        · simp only [hij, ↓reduceIte, HahnSeries.coeff_zero]
      · rw [HahnSeries.coeff_single_of_ne hn, map_zero]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, HahnSeries.coeff_one, hn]
        · simp only [hij, ↓reduceIte, HahnSeries.coeff_zero]
  D_comm := by
    rintro (_ | i) (_ | j) f
    · rfl
    · ext n
      change (p2R_lsD E A.R (p2R_coeffDer (A.dz j) f)).coeff n =
        A.dz j ((p2R_lsD E A.R f).coeff n)
      rw [p2R_lsD_coeff, p2R_lsD_coeff, map_zsmul]
      rfl
    · ext n
      change A.dz i ((p2R_lsD E A.R f).coeff n) =
        (p2R_lsD E A.R (p2R_coeffDer (A.dz i) f)).coeff n
      rw [p2R_lsD_coeff, p2R_lsD_coeff, map_zsmul]
      rfl
    · ext n
      exact A.dz_comm i j (f.coeff n)
  isUnit_z := fun j ↦ (A.isUnit_z j).map (HahnSeries.C : A.R →+* HahnSeries ℤ A.R)
  res := p2R_coeffMap A.res
  res_xi := fun h ↦ by
    change p2R_coeffMap A.res (p2R_lsX A.R c * h) = p2R_lsX E c * p2R_coeffMap A.res h
    ext n
    rw [p2R_coeffMap_coeff, p2R_lsX_mul_coeff, p2R_lsX_mul_coeff, map_add, map_smul]
    rfl
  res_dxi := fun h ↦ by
    change p2R_coeffMap A.res (p2R_lsD E A.R h) = p2R_lsD E E (p2R_coeffMap A.res h)
    ext n
    rw [p2R_coeffMap_coeff, p2R_lsD_coeff, p2R_lsD_coeff, map_zsmul]
    rfl
  res_dz := fun j h ↦ by
    change p2R_coeffMap A.res (p2R_coeffDer (A.dz j) h) = (0 : HahnSeries ℤ E)
    ext n
    exact A.res_dz j _

/-! ## Iterated Laurent series -/

/-- The exponent of `z_j`, as an element of `ℤ^m` with the lexicographic order. -/
def p2R_lexUnit {m : ℕ} (j : Fin m) : Lex (Fin m → ℤ) := toLex (Pi.single j 1)

/-- The `j`-th exponent. -/
def p2R_lexCoord {m : ℕ} (j : Fin m) : Lex (Fin m → ℤ) →+ ℤ where
  toFun g := ofLex g j
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `i`-th exponent of `z_j`. -/
theorem p2R_lexCoord_unit {m : ℕ} (i j : Fin m) :
    p2R_lexCoord i (p2R_lexUnit j) = if i = j then 1 else 0 := by
  change (Pi.single j (1 : ℤ) : Fin m → ℤ) i = _
  rw [Pi.single_apply]

/-- The residue `[z_1⁻¹ ⋯ z_m⁻¹]` on iterated Laurent series. -/
def p2R_lexRes (E : Type u) [Field E] (m : ℕ) : HahnSeries (Lex (Fin m → ℤ)) E →ₗ[E] E where
  toFun f := f.coeff (toLex fun _ ↦ -1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The angular ring of iterated Laurent series** in `z_1, …, z_m` over `E`: the field of Hahn
series on `ℤ^m` with the lexicographic order, `∂_{z_j} z^g = g_j z^{g - e_j}`, and the residue
`[z_1⁻¹ ⋯ z_m⁻¹]`. -/
def p2R_iterated (E : Type u) [Field E] (m : ℕ) : p2R_Ang E m where
  R := HahnSeries (Lex (Fin m → ℤ)) E
  ring := inferInstance
  domain := inferInstance
  algebra := HahnSeries.instAlgebra
  z := fun j ↦ HahnSeries.single (p2R_lexUnit j) 1
  dz := fun j ↦ p2R_hahnD (p2R_lexCoord j) (p2R_lexUnit j)
  dz_z := by
    intro i j
    ext g
    rw [p2R_hahnD_coeff]
    by_cases hg : g + p2R_lexUnit i = p2R_lexUnit j
    · rw [hg, HahnSeries.coeff_single_same, p2R_lexCoord_unit]
      by_cases hij : i = j
      · subst hij
        have hg0 : g = 0 := by simpa using hg
        simp [hg0]
      · simp [hij]
    · rw [HahnSeries.coeff_single_of_ne hg, smul_zero]
      by_cases hij : i = j
      · subst hij
        have hg0 : g ≠ 0 := fun h0 ↦ hg (by rw [h0, zero_add])
        simp [hg0]
      · simp [hij]
  dz_comm := by
    intro i j f
    ext g
    by_cases hij : i = j
    · rw [hij]
    · have hji : ¬ j = i := fun h ↦ hij h.symm
      rw [p2R_hahnD_coeff, p2R_hahnD_coeff, p2R_hahnD_coeff, p2R_hahnD_coeff,
        add_right_comm g (p2R_lexUnit i)]
      simp only [map_add, p2R_lexCoord_unit, hij, hji, ↓reduceIte, add_zero]
      exact smul_comm _ _ _
  isUnit_z := fun j ↦ isUnit_iff_ne_zero.mpr (HahnSeries.single_ne_zero one_ne_zero)
  res := p2R_lexRes E m
  res_dz := by
    intro j f
    change (p2R_hahnD (E := E) (p2R_lexCoord j) (p2R_lexUnit j) f).coeff (toLex fun _ ↦ -1) = 0
    rw [p2R_hahnD_coeff, map_add, p2R_lexCoord_unit]
    simp only [↓reduceIte]
    have h1 : p2R_lexCoord j (toLex fun _ : Fin m ↦ (-1 : ℤ)) = -1 := rfl
    rw [h1, neg_add_cancel, zero_smul]

/-- **The formal convention of the paper** (l.348-354): integrands in
`E((z_1, …, z_m))((ξ - c))`, iterated Laurent series in the angular variables with powers of `ξ - c`
bounded below; residues coefficientwise in `ξ`. -/
def p2R_formalInt (E : Type u) [Field E] (m : ℕ) (c : E) : p2R_TorusInt (p2R_laurent E c) m :=
  p2R_angInt (p2R_iterated E m) c

/-- An integrand of the formal convention, given as a Laurent series. -/
def p2R_toFormal {E : Type u} [Field E] {m : ℕ} (c : E)
    (f : HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E)) : (p2R_formalInt E m c).H := f

/-- **The angular integral in the formal convention is the constant term in `z`**,
coefficientwise in `ξ`: `[(ξ-c)^n] ⟨Φ⟩_m = [z^0] [(ξ-c)^n] Φ`. -/
theorem p2R_formal_mean_coeff {E : Type u} [Field E] {m : ℕ} (c : E)
    (f : HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E)) (n : ℤ) :
    HahnSeries.coeff (p2R_mean (p2R_formalInt E m c) (p2R_toFormal c f) : HahnSeries ℤ E) n =
      (f.coeff n).coeff 0 := by
  classical
  -- the product of the inverses of the angular variables
  have hinv : ∀ j : Fin m, Ring.inverse (HahnSeries.C (HahnSeries.single (p2R_lexUnit j) (1 : E)) :
      HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E)) =
        HahnSeries.C (HahnSeries.single (-p2R_lexUnit j) (1 : E)) := by
    intro j
    have h1 : (HahnSeries.C (HahnSeries.single (p2R_lexUnit j) (1 : E)) :
        HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E)) *
          HahnSeries.C (HahnSeries.single (-p2R_lexUnit j) (1 : E)) = 1 := by
      rw [← map_mul, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      exact map_one _
    have hu := IsUnit.of_mul_eq_one _ h1
    exact hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans h1.symm)
  have hprod : ∀ s : Finset (Fin m), ∏ j ∈ s, (HahnSeries.C (HahnSeries.single (-p2R_lexUnit j)
      (1 : E)) : HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E)) =
        HahnSeries.C (HahnSeries.single (-∑ j ∈ s, p2R_lexUnit j) (1 : E)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, neg_zero]
      exact (map_one _).symm
    | insert a s has ih =>
      rw [Finset.prod_insert has, ih, ← map_mul, HahnSeries.single_mul_single, mul_one,
        Finset.sum_insert has, neg_add]
  have hsum : ∑ j, p2R_lexUnit j = -(toLex fun _ : Fin m ↦ (-1 : ℤ)) := by
    funext i
    change p2R_lexCoord i (∑ j, p2R_lexUnit j) = -(-1)
    rw [map_sum]
    simp only [p2R_lexCoord_unit, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_neg]
  have hmean : (p2R_mean (p2R_formalInt E m c) (p2R_toFormal c f) : HahnSeries ℤ E) =
      p2R_coeffMap (p2R_lexRes E m) (f * ∏ j, Ring.inverse
        (HahnSeries.C (HahnSeries.single (p2R_lexUnit j) (1 : E)))) := rfl
  rw [hmean, Finset.prod_congr rfl fun j _ ↦ hinv j, hprod, hsum, neg_neg, p2R_coeffMap_coeff,
    HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
  change (f.coeff n * HahnSeries.single (toLex fun _ ↦ (-1 : ℤ)) (1 : E)).coeff
    (toLex fun _ ↦ (-1 : ℤ)) = _
  rw [HahnSeries.coeff_mul_single, mul_one, sub_self]

end

end Ising3D
