import Ising.Shared.Anisotropic.NormalForms.NormalRow

/-!
# Truncation by degree and the nilpotent exponential

Tools for the construction of the resonant normal form (`CombAnisoAuxNormalExist.lean`).

* `combAN_degIdeal j`: the ideal of the series whose coefficients of total degree `≤ j` vanish,
  and the quotient map `combAN_degMk j`; agreement modulo degree `> j` (`combA_EqModDeg j`) is
  equality of the images of the entries (`combAN_eqModDeg_iff`).
* `combAN_Ord j P`: all coefficients of degree `< j` of the entries of `P` vanish;
  `combAN_ord_mul`: orders add under products.
* `combAN_map_expTrunc`: in the quotient by the coefficients of degree `> j` (`j ≤ N`), the
  exponential truncated at degree `N` of a matrix without constant term is the exponential of
  the nilpotent image (`IsNilpotent.exp`), so that `exp (a + b) = exp a exp b` for commuting
  `a, b` and `exp a exp (-a) = 1` are available.
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### Truncation by degree -/

/-- The ideal of the series whose coefficients of total degree `≤ j` vanish. -/
def combAN_degIdeal (j : ℕ) : Ideal BondSeries where
  carrier := {f | ∀ μ : Bond →₀ ℕ, μ.degree ≤ j → MvPowerSeries.coeff μ f = 0}
  add_mem' := by
    intro f g hf hg μ hμ
    rw [map_add, hf μ hμ, hg μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    rw [map_zero]
  smul_mem' := by
    classical
    intro c f hf μ hμ
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
    rw [hf p.2 (by omega), mul_zero]

/-- The quotient map by `combAN_degIdeal j`. -/
noncomputable abbrev combAN_degMk (j : ℕ) : BondSeries →+* BondSeries ⧸ combAN_degIdeal j :=
  Ideal.Quotient.mk (combAN_degIdeal j)

/-- Two series have the same image modulo degree `> j` iff their coefficients of degree `≤ j`
agree. -/
theorem combAN_degMk_eq_iff {j : ℕ} {f g : BondSeries} :
    combAN_degMk j f = combAN_degMk j g ↔
      ∀ μ : Bond →₀ ℕ, μ.degree ≤ j → MvPowerSeries.coeff μ f = MvPowerSeries.coeff μ g := by
  rw [Ideal.Quotient.eq]
  constructor
  · intro h μ hμ
    have := h μ hμ
    rwa [map_sub, sub_eq_zero] at this
  · intro h μ hμ
    show MvPowerSeries.coeff μ (f - g) = 0
    rw [map_sub, sub_eq_zero]
    exact h μ hμ

/-- Agreement modulo degree `> j` is equality of the images in the quotient. -/
theorem combAN_eqModDeg_iff {j : ℕ} {M N : combA_Mat Ω} :
    combA_EqModDeg j M N ↔ M.map (combAN_degMk j) = N.map (combAN_degMk j) := by
  constructor
  · intro h
    ext S' S
    exact combAN_degMk_eq_iff.mpr (h S' S)
  · intro h S' S
    exact combAN_degMk_eq_iff.mp (congrFun (congrFun h S') S)

/-- Agreement modulo degree `> j` implies agreement modulo degree `> i` for `i ≤ j`. -/
theorem combAN_eqModDeg_mono {i j : ℕ} (hij : i ≤ j) {M N : combA_Mat Ω}
    (h : combA_EqModDeg j M N) : combA_EqModDeg i M N :=
  fun S' S μ hμ ↦ h S' S μ (hμ.trans hij)

/-! ### Orders -/

/-- All coefficients of degree `< j` of the entries of `P` vanish. -/
def combAN_Ord (j : ℕ) (P : combA_Mat Ω) : Prop :=
  ∀ S' S (μ : Bond →₀ ℕ), μ.degree < j → MvPowerSeries.coeff μ (P S' S) = 0

/-- Orders are monotone. -/
theorem combAN_ord_mono {i j : ℕ} (hij : i ≤ j) {P : combA_Mat Ω} (h : combAN_Ord j P) :
    combAN_Ord i P :=
  fun S' S μ hμ ↦ h S' S μ (by omega)

/-- The zero matrix has every order. -/
theorem combAN_ord_zero (j : ℕ) : combAN_Ord j (0 : combA_Mat Ω) :=
  fun S' S μ _ ↦ by simp

/-- Orders of sums. -/
theorem combAN_ord_add {j : ℕ} {P Q : combA_Mat Ω} (hP : combAN_Ord j P) (hQ : combAN_Ord j Q) :
    combAN_Ord j (P + Q) :=
  fun S' S μ hμ ↦ by rw [Matrix.add_apply, map_add, hP S' S μ hμ, hQ S' S μ hμ, add_zero]

/-- Orders of negatives. -/
theorem combAN_ord_neg {j : ℕ} {P : combA_Mat Ω} (hP : combAN_Ord j P) : combAN_Ord j (-P) :=
  fun S' S μ hμ ↦ by rw [Matrix.neg_apply, map_neg, hP S' S μ hμ, neg_zero]

/-- Orders of differences. -/
theorem combAN_ord_sub {j : ℕ} {P Q : combA_Mat Ω} (hP : combAN_Ord j P) (hQ : combAN_Ord j Q) :
    combAN_Ord j (P - Q) := by
  rw [sub_eq_add_neg]
  exact combAN_ord_add hP (combAN_ord_neg hQ)

/-- Orders of scalar multiples by constants. -/
theorem combAN_ord_smul {j : ℕ} {P : combA_Mat Ω} (hP : combAN_Ord j P) (c : RatFunc ℚ) :
    combAN_Ord j ((MvPowerSeries.C c : BondSeries) • P) :=
  fun S' S μ hμ ↦ by rw [Matrix.smul_apply, smul_eq_mul, MvPowerSeries.coeff_C_mul,
    hP S' S μ hμ, mul_zero]

/-- Orders add under products. -/
theorem combAN_ord_mul {a b : ℕ} {P Q : combA_Mat Ω} (hP : combAN_Ord a P)
    (hQ : combAN_Ord b Q) : combAN_Ord (a + b) (P * Q) := by
  classical
  intro S' S μ hμ
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
  by_cases h1 : p.1.degree < a
  · rw [hP S' T p.1 h1, zero_mul]
  · rw [hQ T S p.2 (by omega), mul_zero]

/-- A matrix without constant term has order `1`. -/
theorem combAN_ord_one_of_noConst {P : combA_Mat Ω}
    (h : ∀ S' S, MvPowerSeries.constantCoeff (P S' S) = 0) : combAN_Ord 1 P := by
  intro S' S μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
  rw [this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h]

/-- The `k`-th power of a matrix of order `1` has order `k`. -/
theorem combAN_ord_pow {P : combA_Mat Ω} (h : combAN_Ord 1 P) (k : ℕ) : combAN_Ord k (P ^ k) := by
  induction k with
  | zero => exact fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ]
    exact combAN_ord_mul ih h

/-- A matrix of order `j + 1` vanishes modulo degree `> j`. -/
theorem combAN_map_eq_zero_of_ord {j : ℕ} {P : combA_Mat Ω} (h : combAN_Ord (j + 1) P) :
    P.map (combAN_degMk j) = 0 := by
  ext S' S
  rw [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact fun μ hμ ↦ h S' S μ (by omega)

/-- Two matrices agree modulo degree `> j` iff their difference has order `j + 1`. -/
theorem combAN_eqModDeg_iff_ord {j : ℕ} {M N : combA_Mat Ω} :
    combA_EqModDeg j M N ↔ combAN_Ord (j + 1) (M - N) := by
  constructor
  · intro h S' S μ hμ
    rw [Matrix.sub_apply, map_sub, h S' S μ (by omega), sub_self]
  · intro h S' S μ hμ
    have := h S' S μ (by omega)
    rwa [Matrix.sub_apply, map_sub, sub_eq_zero] at this

/-! ### The truncated exponential in the quotient -/

/-- The image of `C c • P` in the quotient. -/
theorem combAN_map_C_smul (j : ℕ) (c : RatFunc ℚ) (P : combA_Mat Ω) :
    ((MvPowerSeries.C c : BondSeries) • P).map (combAN_degMk j) =
      combAN_degMk j (MvPowerSeries.C c) • P.map (combAN_degMk j) := by
  ext S' S
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- The image of the constant `(k!)⁻¹` in the quotient acts as the rational scalar `(k!)⁻¹`. -/
theorem combAN_map_C_factorial_smul (j k : ℕ) (P : Matrix (combA_State Ω) (combA_State Ω)
    (BondSeries ⧸ combAN_degIdeal j)) :
    combAN_degMk j (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹)) • P =
      ((k.factorial : ℚ)⁻¹) • P := by
  have key : combAN_degMk j (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹)) =
      algebraMap ℚ (BondSeries ⧸ combAN_degIdeal j) ((k.factorial : ℚ)⁻¹) := by
    rw [← Ideal.Quotient.mk_algebraMap, MvPowerSeries.algebraMap_apply,
      map_inv₀ (algebraMap ℚ (RatFunc ℚ)), map_natCast]
  rw [key, algebraMap_smul]

/-- In the quotient modulo degree `> j`, `j ≤ N`, the exponential truncated at degree `N` of a
matrix without constant term is the nilpotent exponential of its image. -/
theorem combAN_map_expTrunc {j N : ℕ} (hjN : j ≤ N) {X : combA_Mat Ω} (hX : combAN_Ord 1 X) :
    (combA_expTrunc X N).map (combAN_degMk j) = IsNilpotent.exp (X.map (combAN_degMk j)) := by
  have hpow : (X.map (combAN_degMk j)) ^ (N + 1) = 0 := by
    rw [← Matrix.map_pow]
    exact combAN_map_eq_zero_of_ord (combAN_ord_mono (by omega) (combAN_ord_pow hX (N + 1)))
  rw [IsNilpotent.exp_eq_sum hpow, combA_expTrunc]
  rw [show (∑ k ∈ Finset.range (N + 1), (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) :
      BondSeries) • X ^ k).map (combAN_degMk j) = ∑ k ∈ Finset.range (N + 1),
      ((MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) : BondSeries) • X ^ k).map
        (combAN_degMk j) from by
    ext S' S
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [combAN_map_C_smul, combAN_map_C_factorial_smul, Matrix.map_pow]

/-- The image of a matrix of order `1` in the quotient is nilpotent. -/
theorem combAN_isNilpotent_map {j : ℕ} {X : combA_Mat Ω} (hX : combAN_Ord 1 X) :
    IsNilpotent (X.map (combAN_degMk j)) := by
  refine ⟨j + 1, ?_⟩
  rw [← Matrix.map_pow]
  exact combAN_map_eq_zero_of_ord (combAN_ord_pow hX (j + 1))

end Ising3D
