import Ising.PaperII.DifferentialAlgebra.Layers.Gap
import Ising.Shared.MagneticField.Isotropic.AnSum
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment

set_option autoImplicit false

/-!
# Paper II, Appendix I: magnetic differential transcendence (thm:magnetic-transcendence)

`f(t, y) = Σ_s C_s(t) y^s` (eq:layers) is the formal reduced pressure in a field; its degree
law `deg C_s ≤ (s/3)^{3/2}`, with equality at `s = 3ℓ²` (lem:magnetic-degree), is
`isoFld_coeff_law` of the library.

* `p2Q_phi_gap` (App. I l.166-173): `φ(s) = (s/3)^{3/2}` is convex and nondecreasing on
  `[0,∞)` and `ℓ/2 - 1/(12ℓ) ≤ φ(3ℓ²) - φ(3ℓ² - 1) ≤ ℓ/2`, an explicit form of
  `ℓ/2 + O(ℓ⁻¹)`.
* `p2Q_magnetic_transcendence` (App. I l.160-164): over `E₀ = k((y))`, `k` any field of
  characteristic zero, `f` satisfies no nonzero polynomial equation over `E₀(t)` in
  `f, ∂_t f, …, ∂_t^r f`, for every `r`. `p2Q_magnetic_transcendence_cleared` is the form with
  coefficients in `k⟦y⟧[t]`.
* `p2Q_DAlg_at_iff`: for a series `G` with coefficients in `ℚ[y]`, differential
  algebraicity at a point `y₀` of a domain does not depend on the domain or on `y₀`, as long
  as `y₀` is transcendental over `ℚ`. This is the common core of cor:fieldext and
  cor:transcendental-y.
* `p2Q_fser_transcendental`: thm:magnetic-transcendence at every transcendental `y₀` of every
  domain containing `ℚ`.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ## The function `φ(s) = (s/3)^{3/2}` (App. I l.166-173) -/

/-- `φ(s) = (s/3)^{3/2}`, the degree bound of lem:magnetic-degree. -/
def p2Q_phi (s : ℝ) : ℝ := (s / 3) ^ (3 / 2 : ℝ)

/-- `φ(0) = 0`. -/
theorem p2Q_phi_zero : p2Q_phi 0 = 0 := by
  rw [p2Q_phi, zero_div, Real.zero_rpow (by norm_num)]

/-- `φ` is convex on `[0, ∞)`. -/
theorem p2Q_phi_convexOn : ConvexOn ℝ (Set.Ici 0) p2Q_phi := by
  have h := (convexOn_rpow (show (1 : ℝ) ≤ 3 / 2 by norm_num)).comp_linearMap
    ((1 / 3 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  refine (h.subset ?_ (convex_Ici 0)).congr ?_
  · intro x hx
    simp only [Set.mem_preimage, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Set.mem_Ici] at hx ⊢
    positivity
  · intro x _
    simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      p2Q_phi]
    congr 1
    ring

/-- `φ` is nondecreasing on `[0, ∞)`. -/
theorem p2Q_phi_monotoneOn : MonotoneOn p2Q_phi (Set.Ici 0) := by
  intro x hx y _ hxy
  have h0 : (0 : ℝ) ≤ x / 3 := div_nonneg hx (by norm_num)
  exact Real.rpow_le_rpow h0 (by linarith) (by norm_num)

/-- `φ(s)² = (s/3)³` and `φ(s) ≥ 0` for `s ≥ 0`. -/
theorem p2Q_phi_sq {s : ℝ} (hs : 0 ≤ s) : p2Q_phi s ^ 2 = (s / 3) ^ 3 ∧ 0 ≤ p2Q_phi s := by
  have h0 : (0 : ℝ) ≤ s / 3 := div_nonneg hs (by norm_num)
  refine ⟨?_, Real.rpow_nonneg h0 _⟩
  rw [p2Q_phi, ← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_natCast]
  norm_num

/-- `φ(3ℓ²) = ℓ³`. -/
theorem p2Q_phi_cube (l : ℕ) : p2Q_phi ((3 * l ^ 2 : ℕ) : ℝ) = (l : ℝ) ^ 3 := by
  obtain ⟨h1, h2⟩ := p2Q_phi_sq (Nat.cast_nonneg (3 * l ^ 2))
  refine (pow_left_inj₀ h2 (by positivity) (two_ne_zero)).mp ?_
  rw [h1]
  push_cast
  ring

/-- The degree bound `27 n² ≤ s³` of the library is `n ≤ φ(s)`. -/
theorem p2Q_le_phi {n s : ℕ} (h : 27 * n ^ 2 ≤ s ^ 3) : (n : ℝ) ≤ p2Q_phi s := by
  obtain ⟨h1, h2⟩ := p2Q_phi_sq (Nat.cast_nonneg s)
  refine le_of_sq_le_sq ?_ h2
  rw [h1]
  have h3 : (27 : ℝ) * (n : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by exact_mod_cast h
  nlinarith

/-- **The gaps of `φ` at `s = 3ℓ²`** (App. I l.168-173): `φ` is convex and nondecreasing on
`[0, ∞)`, and for `ℓ ≥ 1`,
`φ(3ℓ²) - φ(3ℓ² - 1) = ℓ³ (1 - (1 - 1/(3ℓ²))^{3/2})` lies between `ℓ/2 - 1/(12ℓ)` and `ℓ/2`;
this is `ℓ/2 + O(ℓ⁻¹)` with an explicit constant. -/
theorem p2Q_phi_gap : ConvexOn ℝ (Set.Ici 0) p2Q_phi ∧ MonotoneOn p2Q_phi (Set.Ici 0) ∧
    ∀ l : ℕ, 1 ≤ l →
      p2Q_phi ((3 * l ^ 2 : ℕ) : ℝ) - p2Q_phi (((3 * l ^ 2 : ℕ) : ℝ) - 1) =
          (l : ℝ) ^ 3 * (1 - (1 - 1 / (3 * (l : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
        (l : ℝ) / 2 - 1 / (12 * l) ≤
          p2Q_phi ((3 * l ^ 2 : ℕ) : ℝ) - p2Q_phi (((3 * l ^ 2 : ℕ) : ℝ) - 1) ∧
        p2Q_phi ((3 * l ^ 2 : ℕ) : ℝ) - p2Q_phi (((3 * l ^ 2 : ℕ) : ℝ) - 1) ≤ (l : ℝ) / 2 := by
  refine ⟨p2Q_phi_convexOn, p2Q_phi_monotoneOn, fun l hl ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hs : (0 : ℝ) ≤ ((3 * l ^ 2 : ℕ) : ℝ) - 1 := by
    push_cast
    nlinarith
  obtain ⟨h1, h2⟩ := p2Q_phi_sq hs
  set x := p2Q_phi (((3 * l ^ 2 : ℕ) : ℝ) - 1) with hx
  have h3 : x ^ 2 = ((l : ℝ) ^ 2 - 1 / 3) ^ 3 := by
    rw [h1]
    push_cast
    ring
  rw [p2Q_phi_cube]
  refine ⟨?_, ?_, ?_⟩
  · have h4 : (0 : ℝ) ≤ 1 - 1 / (3 * (l : ℝ) ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    have h5 : x = (l : ℝ) ^ 3 * (1 - 1 / (3 * (l : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
      refine (pow_left_inj₀ h2 (by positivity) (two_ne_zero)).mp ?_
      rw [mul_pow, h3, ← Real.rpow_natCast ((1 - 1 / (3 * (l : ℝ) ^ 2)) ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul h4]
      have h6 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h6, Real.rpow_natCast]
      field_simp
    rw [h5]
    ring
  · have h4 : x ≤ (l : ℝ) ^ 3 - (l : ℝ) / 2 + 1 / (12 * l) := by
      refine le_of_sq_le_sq ?_ ?_
      · rw [h3]
        have h5 : ((l : ℝ) ^ 3 - (l : ℝ) / 2 + 1 / (12 * l)) ^ 2 -
            ((l : ℝ) ^ 2 - 1 / 3) ^ 3 = (l : ℝ) ^ 2 / 12 - 1 / 12 + 1 / 27 +
              1 / (144 * (l : ℝ) ^ 2) := by
          field_simp
          ring
        have h6 : (0 : ℝ) ≤ 1 / (144 * (l : ℝ) ^ 2) := by positivity
        nlinarith
      · have h7 : (0 : ℝ) ≤ 1 / (12 * (l : ℝ)) := by positivity
        nlinarith [pow_pos hl0 2, pow_pos hl0 3]
    linarith
  · have h4 : (l : ℝ) ^ 3 - (l : ℝ) / 2 ≤ x := by
      refine le_of_sq_le_sq ?_ h2
      rw [h3]
      nlinarith [pow_pos hl0 2, pow_pos hl0 4]
    linarith

/-! ## The `y`-layers of `f` (eq:layers) -/

/-- The layer `C_s(t) ∈ ℚ[t]` of `f = Σ_s C_s(t) y^s` (eq:layers): the coefficient of `t^n` is
`[t^n y^s] f`, which vanishes for `27 n² > s³`, in particular for `n > s³`. -/
def p2Q_magLayer (s : ℕ) : ℚ[X] :=
  ∑ n ∈ Finset.range (s ^ 3 + 1),
    Polynomial.monomial n (MvPowerSeries.coeff (lowT_mono n s) isoFld_freeEnergy)

/-- The coefficients of `C_s`. -/
theorem p2Q_coeff_magLayer (n s : ℕ) : (p2Q_magLayer s).coeff n =
    MvPowerSeries.coeff (lowT_mono n s) isoFld_freeEnergy := by
  rw [p2Q_magLayer, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · by_contra hne
    have h1 := (isoFld_coeff_law.1 n s (Ne.symm hne)).2
    have h2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    omega

/-- **lem:magnetic-degree, as hypotheses of lem:degreegap**: `deg C_s ≤ φ(s)` for all `s`,
with equality at `s = 3ℓ²`, over every field of characteristic zero. -/
theorem p2Q_magLayer_degree (k : Type*) [Field k] [CharZero k] :
    (∀ s : ℕ, (((p2Q_magLayer s).map (algebraMap ℚ k)).natDegree : ℝ) ≤ p2Q_phi s) ∧
      ∀ l : ℕ, (((p2Q_magLayer (3 * l ^ 2)).map (algebraMap ℚ k)).natDegree : ℝ) =
        p2Q_phi ((3 * l ^ 2 : ℕ) : ℝ) := by
  have hle : ∀ s : ℕ, ((p2Q_magLayer s).natDegree : ℝ) ≤ p2Q_phi s := by
    intro s
    by_cases h0 : p2Q_magLayer s = 0
    · rw [h0, Polynomial.natDegree_zero, Nat.cast_zero]
      exact (p2Q_phi_sq (Nat.cast_nonneg s)).2
    · have h1 : (p2Q_magLayer s).coeff (p2Q_magLayer s).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [p2Q_coeff_magLayer] at h1
      exact p2Q_le_phi (isoFld_coeff_law.1 _ s h1).2
  have hmap : ∀ s, ((p2Q_magLayer s).map (algebraMap ℚ k)).natDegree =
      (p2Q_magLayer s).natDegree := fun s ↦
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ k).injective _
  refine ⟨fun s ↦ by rw [hmap]; exact hle s, fun l ↦ ?_⟩
  rw [hmap]
  refine le_antisymm (hle _) ?_
  rw [p2Q_phi_cube]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have h1 : (p2Q_magLayer (3 * l ^ 2)).coeff (l ^ 3) ≠ 0 := by
      rw [p2Q_coeff_magLayer]
      have := isoFld_coeff_law.2 l hl
      intro h0
      rw [h0] at this
      norm_num at this
    exact_mod_cast Polynomial.le_natDegree_of_ne_zero h1

/-- The value of `p ∈ ℚ[y]` at the variable `y` of `k⟦y⟧` is `p`. -/
theorem p2Q_aeval_X (k : Type*) [Field k] [CharZero k] (p : ℚ[X]) :
    Polynomial.aeval (X : k⟦X⟧) p = ((p.map (algebraMap ℚ k) : k[X]) : k⟦X⟧) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, Polynomial.coe_add]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact congrArg (· * (X : k⟦X⟧) ^ m)
      (RingHom.map_rat_algebraMap (PowerSeries.C : k →+* k⟦X⟧) a).symm

/-- **eq:layers**: the series `f ∈ k⟦y⟧⟦t⟧` (that is, `Σ_m B̃_m(y) t^m` at the point `y` of
`k⟦y⟧`) is `Σ_s C_s(t) y^s` with the polynomial layers `C_s`. -/
theorem p2Q_fser_eq_ofLayers (k : Type*) [Field k] [CharZero k] :
    p2Q_fser k⟦X⟧ X = p2Q_ofLayers fun s ↦ (p2Q_magLayer s).map (algebraMap ℚ k) := by
  ext n s
  rw [p2Q_fser, p2Q_ofLayers, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Polynomial.coeff_map, p2Q_coeff_magLayer, ← isoFldS_fieldCoeff_coeff, p2Q_aeval_X,
    Polynomial.coeff_coe, Polynomial.coeff_map]

/-! ## thm:magnetic-transcendence -/

/-- **thm:magnetic-transcendence, cleared form.** For every field `k` of characteristic zero,
no nonzero polynomial in `Y_0, Y_1, …` with coefficients in `k⟦y⟧[t]` vanishes on
`(f, ∂_t f, ∂_t² f, …)`. -/
theorem p2Q_magnetic_transcendence_cleared (k : Type*) [Field k] [CharZero k] :
    ¬ p2Q_DAlg (p2Q_fser k⟦X⟧ X) := by
  rw [p2Q_fser_eq_ofLayers]
  obtain ⟨hdeg, heq⟩ := p2Q_magLayer_degree k
  refine p2Q_degreegap p2Q_phi _ p2Q_phi_zero p2Q_phi_monotoneOn p2Q_phi_convexOn hdeg
    (fun l ↦ 3 * l ^ 2) heq ?_
  refine Filter.tendsto_atTop_mono' _ (f₁ := fun l : ℕ ↦ (l : ℝ) / 2 - 1) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    refine le_trans ?_ (p2Q_phi_gap.2.2 l hl).2.1
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : 1 / (12 * (l : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))

/-! ## Series with coefficients in `ℚ[y]` at a point -/

/-- The value at `y₀` as a ring homomorphism `ℚ[y] → R`. -/
def p2Q_at {R : Type*} [CommRing R] [Algebra ℚ R] (y₀ : R) : ℚ[X] →+* R :=
  (Polynomial.aeval (R := ℚ) y₀).toRingHom

/-- `p2Q_at y₀ p = p(y₀)`. -/
theorem p2Q_at_apply {R : Type*} [CommRing R] [Algebra ℚ R] (y₀ : R) (p : ℚ[X]) :
    p2Q_at y₀ p = Polynomial.aeval y₀ p :=
  rfl

/-- The value at a transcendental point is injective. -/
theorem p2Q_at_injective {R : Type*} [CommRing R] [Algebra ℚ R] {y₀ : R}
    (hy : Transcendental ℚ y₀) : Function.Injective (p2Q_at y₀) :=
  transcendental_iff_injective.mp hy

/-- **All transcendental points are equivalent** (common core of cor:fieldext and
cor:transcendental-y, App. I l.267-308). Let `G ∈ ℚ[y]⟦X⟧` and let `y₀` be an element,
transcendental over `ℚ`, of a domain `R ⊇ ℚ`. Then the series `G(X, y₀) ∈ R⟦X⟧` is
differentially algebraic over `R[X]` if and only if `G` is differentially algebraic over
`ℚ[y][X]`. -/
theorem p2Q_DAlg_at_iff {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {y₀ : R}
    (hy : Transcendental ℚ y₀) (G : ℚ[X]⟦X⟧) :
    p2Q_DAlg (PowerSeries.map (p2Q_at y₀) G) ↔ p2Q_DAlg G := by
  refine ⟨fun h ↦ ?_, p2Q_DAlg_map _ (p2Q_at_injective hy)⟩
  have h1 := p2Q_DAlg_map (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R)) h
  have hinj : Function.Injective ((algebraMap R (FractionRing R)).comp (p2Q_at y₀)) :=
    (IsFractionRing.injective R (FractionRing R)).comp (p2Q_at_injective hy)
  have h2 : PowerSeries.map (algebraMap R (FractionRing R)) (PowerSeries.map (p2Q_at y₀) G) =
      PowerSeries.map (IsFractionRing.lift (K := RatFunc ℚ) hinj)
        (PowerSeries.map (algebraMap ℚ[X] (RatFunc ℚ)) G) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
      PowerSeries.coeff_map, IsFractionRing.lift_algebraMap]
    rfl
  rw [h2] at h1
  exact (p2Q_DAlg_fraction_iff ℚ[X] (RatFunc ℚ) G).mp (p2Q_DAlg_of_map _ h1)

/-! ## The three series at a point, as values of the series of stage P2C over `ℚ[y]` -/

/-- `p2Q_fser E y₀` is the value at `y₀` of the series `f = -Σ_{m ≥ 1} G_m(y) t^m/m` of
(eq:newton) over `ℚ[y]`. -/
theorem p2Q_fser_eq_map (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_fser E y₀ = PowerSeries.map (p2Q_at y₀) p2C_fser := by
  ext m
  rw [p2Q_fser, p2C_fser, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    p2Q_at_apply]
  congr 1
  split_ifs with hm
  · subst hm
    ext s
    rw [isoFldS_fieldCoeff_coeff, Polynomial.coeff_zero]
    by_contra hne
    exact absurd (isoFld_coeff_law.1 0 s hne).1 (by norm_num)
  · have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [exAE_q_map, smul_smul, mul_neg, inv_mul_cancel₀ hm', neg_smul, one_smul, neg_neg]

/-- `B_0 = 0` (convention; the paper uses `n ≥ 1`). -/
theorem p2Q_B_zero : exAE_B 0 = 0 := by
  have h : exAE_C 0 = 0 := by
    simp [exAE_C]
  rw [exAE_B, h, Polynomial.zero_divByMonic, mul_zero]

/-- `p2Q_calB E y₀` is the value at `y₀` of `𝓑` over `ℚ[y]`. -/
theorem p2Q_calB_eq_map (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_calB E y₀ = PowerSeries.map (p2Q_at y₀) p2C_Bser := by
  ext n
  rw [p2Q_calB, p2C_Bser, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    p2Q_at_apply]
  split_ifs with hn
  · rw [hn, p2Q_B_zero, map_zero, map_zero]
  · rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]

/-- `p2Q_calF E y₀` is the value at `y₀` of `𝓕` over `ℚ[y]`. -/
theorem p2Q_calF_eq_map (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_calF E y₀ = PowerSeries.map (p2Q_at y₀) p2C_Fser := by
  ext n
  rw [p2Q_calF, p2C_Fser, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    p2Q_at_apply]
  split_ifs with hn
  · rw [hn, Nat.cast_zero, inv_zero, map_zero, zero_mul, map_zero]
  · rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, map_smul,
      Polynomial.aeval_map_algebraMap, Algebra.smul_def]

/-- Values at `y₀` commute with ring homomorphisms. -/
theorem p2Q_at_comp {E F : Type*} [CommRing E] [CommRing F] [Algebra ℚ E] [Algebra ℚ F]
    (φ : E →+* F) (y₀ : E) : φ.comp (p2Q_at y₀) = p2Q_at (φ y₀) := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · simp only [RingHom.comp_apply, p2Q_at_apply, Polynomial.aeval_C]
    exact RingHom.map_rat_algebraMap φ a
  · simp only [RingHom.comp_apply, p2Q_at_apply, Polynomial.aeval_X]

/-- Base change of a value. -/
theorem p2Q_map_map_at {E F : Type*} [CommRing E] [CommRing F] [Algebra ℚ E] [Algebra ℚ F]
    (φ : E →+* F) (y₀ : E) (G : ℚ[X]⟦X⟧) :
    PowerSeries.map φ (PowerSeries.map (p2Q_at y₀) G) =
      PowerSeries.map (p2Q_at (φ y₀)) G := by
  rw [← p2Q_at_comp φ y₀]
  ext n
  rfl

/-- **Base change**: mapping the coefficients of `f(t, y₀)`, `𝓑(ξ, y₀)`, `𝓕(ξ, y₀)` by a ring
homomorphism `φ : E → F` gives the series at `φ(y₀)`. -/
theorem p2Q_series_map {E F : Type*} [CommRing E] [CommRing F] [Algebra ℚ E] [Algebra ℚ F]
    (φ : E →+* F) (y₀ : E) :
    PowerSeries.map φ (p2Q_fser E y₀) = p2Q_fser F (φ y₀) ∧
      PowerSeries.map φ (p2Q_calB E y₀) = p2Q_calB F (φ y₀) ∧
      PowerSeries.map φ (p2Q_calF E y₀) = p2Q_calF F (φ y₀) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p2Q_fser_eq_map, p2Q_fser_eq_map, p2Q_map_map_at]
  · rw [p2Q_calB_eq_map, p2Q_calB_eq_map, p2Q_map_map_at]
  · rw [p2Q_calF_eq_map, p2Q_calF_eq_map, p2Q_map_map_at]

/-! ## Transcendental points -/

/-- The variable `y` of `k⟦y⟧` is transcendental over `ℚ`. -/
theorem p2Q_transcendental_X (k : Type*) [Field k] [CharZero k] :
    Transcendental ℚ (X : k⟦X⟧) := by
  rw [transcendental_iff]
  intro p hp
  have h1 := hp
  rw [p2Q_aeval_X] at h1
  have h2 := Polynomial.coe_injective k (h1.trans Polynomial.coe_zero.symm)
  exact (Polynomial.map_eq_zero_iff (algebraMap ℚ k).injective).mp h2

/-- The variable `y` of the field `k((y))` of formal Laurent series. -/
def p2Q_yL (k : Type*) [Field k] : LaurentSeries k :=
  HahnSeries.single 1 1

/-- The variable of `k((y))` is the image of the variable of `k⟦y⟧`. -/
theorem p2Q_yL_eq (k : Type*) [Field k] :
    algebraMap k⟦X⟧ (LaurentSeries k) X = p2Q_yL k :=
  HahnSeries.ofPowerSeries_X

/-- The image of a transcendental element under an injective ring homomorphism is
transcendental. -/
theorem p2Q_transcendental_map {E F : Type*} [CommRing E] [CommRing F] [Algebra ℚ E]
    [Algebra ℚ F] (φ : E →+* F) (hφ : Function.Injective φ) {y₀ : E}
    (hy : Transcendental ℚ y₀) : Transcendental ℚ (φ y₀) := by
  rw [transcendental_iff_injective] at hy ⊢
  have h1 : ⇑(Polynomial.aeval (R := ℚ) (φ y₀)) = φ ∘ Polynomial.aeval (R := ℚ) y₀ := by
    funext p
    exact (congrArg (fun f : ℚ[X] →+* F ↦ f p) (p2Q_at_comp φ y₀)).symm
  rw [h1]
  exact hφ.comp hy

/-- The variable `y` of `k((y))` is transcendental over `ℚ`. -/
theorem p2Q_transcendental_yL (k : Type*) [Field k] [CharZero k] :
    Transcendental ℚ (p2Q_yL k) := by
  rw [← p2Q_yL_eq]
  exact p2Q_transcendental_map _ (IsFractionRing.injective k⟦X⟧ (LaurentSeries k))
    (p2Q_transcendental_X k)

/-- **thm:magnetic-transcendence at every transcendental point.** Let `R` be a domain
containing `ℚ` and `y₀ ∈ R` transcendental over `ℚ`. Then `f(t, y₀) = Σ_m B̃_m(y₀) t^m ∈ R⟦t⟧`
satisfies no algebraic differential equation in `t` with coefficients in `R[t]`. -/
theorem p2Q_fser_transcendental {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {y₀ : R}
    (hy : Transcendental ℚ y₀) : ¬ p2Q_DAlg (p2Q_fser R y₀) := by
  rw [p2Q_fser_eq_map, p2Q_DAlg_at_iff hy, ← p2Q_DAlg_at_iff (p2Q_transcendental_X ℚ),
    ← p2Q_fser_eq_map]
  exact p2Q_magnetic_transcendence_cleared ℚ

/-- **thm:magnetic-transcendence** (App. I l.160-164). Put `E₀ = k((y))` with `∂_t E₀ = 0`
(`k = ℂ` in the paper; `k` is any field of characteristic zero here). For every finite `r`, the
series `f` satisfies no nonzero polynomial equation over `E₀(t)` in `f, ∂_t f, …, ∂_t^r f`; the
equation is read in the field `E₀((t))`, which contains `E₀(t)` and `f`. -/
theorem p2Q_magnetic_transcendence (k : Type*) [Field k] [CharZero k] (r : ℕ)
    (P : MvPolynomial (Fin (r + 1)) (RatFunc (LaurentSeries k))) (hP : P ≠ 0) :
    MvPolynomial.eval₂ (p2Q_toLaurent (LaurentSeries k))
      (fun i : Fin (r + 1) ↦ HahnSeries.ofPowerSeries ℤ (LaurentSeries k)
        (spread_iterDeriv i (p2Q_fser (LaurentSeries k) (p2Q_yL k)))) P ≠ 0 := by
  intro h
  have h1 : p2Q_DAlgField (p2Q_fser (LaurentSeries k) (p2Q_yL k)) :=
    (p2Q_DAlgField_iff_fin _).mpr ⟨r, P, hP, h⟩
  rw [p2Q_DAlgField_iff] at h1
  exact p2Q_fser_transcendental (p2Q_transcendental_yL k) h1

end

end Ising3D
