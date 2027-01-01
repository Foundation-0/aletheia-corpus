import Ising.Shared.Consequences.Arithmetic.ModRule
import Ising.Shared.Consequences.Correlations.Misc
import Ising.Shared.Consequences.Arithmetic.D4Laurent

/-!
# The artanh countermodel: statements C42, C43 of `Challenge_full.lean`
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

namespace Ising3D

/-- The slice `Δ_{j,k}(q)`: the coefficient of `u^j v^k` in `Δ = Σ Δ_{j,k}(q) u^j v^k`, as a power
series in `q`. For `Δ = f` these are the layers `R_{j,k}(q)`. -/
def slice (Δ : MvPowerSeries (Fin 3) ℚ) (j k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (expo a j k) Δ

/-- Vanishing on the three coordinate planes: no monomial with a zero exponent occurs, i.e.
`Δ_{j,0} = Δ_{0,k} = 0` and `Δ_{j,k}(0) = 0`. -/
def VanishesOnPlanes (Δ : MvPowerSeries (Fin 3) ℚ) : Prop :=
  ∀ m : Fin 3 →₀ ℕ, (∃ i, m i = 0) → MvPowerSeries.coeff m Δ = 0

/-- `R(1/q)` for a rational function `R(q)`. -/
def reciprocal (R : RatFunc ℚ) : RatFunc ℚ :=
  RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X)⁻¹ R

/-- The one-variable factor `h_n(x) = x (1 - x) (1 + x)⁻³ [x / (1 + x)²]ⁿ` of the artanh
countermodel. -/
def artanhFactor (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.X ^ (n + 1) * (1 - PowerSeries.X) *
    (PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k) ^ (2 * n + 3)

/-- `Z = h_n(q) h_n(u) h_n(v)`. -/
def artanhArgument (n : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  ∏ i : Fin 3, (artanhFactor n).subst (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℚ)

/-- The artanh countermodel `Δ = log((1 + Z)/(1 - Z))`. -/
def artanhModel (n : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  (PowerSeries.log ℚ).subst (artanhArgument n) - (PowerSeries.log ℚ).subst (-artanhArgument n)

/-! ### The one-variable factor `h_n` and the structure `Δ = G(Z)` -/

/-- `h_n = X^(n+1) u_n` with `u_n = (1 - X) (1 + X)^{-(2n+3)}`. -/
theorem artanhFactor_eq (n : ℕ) :
    artanhFactor n = PowerSeries.X ^ (n + 1) *
      ((1 - PowerSeries.X) * (PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k) ^ (2 * n + 3)) := by
  rw [artanhFactor, mul_assoc]

/-- The coefficients of `h_n^i` vanish below degree `(n + 1) i`. -/
theorem coeff_artanhFactor_pow_eq_zero {n i m : ℕ} (hm : m < (n + 1) * i) :
    PowerSeries.coeff m (artanhFactor n ^ i) = 0 := by
  rw [artanhFactor_eq, mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ (n + 1) * i ≤ m by omega]

/-- The coefficient of `q^(n+1)` in `h_n^i`. -/
theorem coeff_succ_artanhFactor_pow (n i : ℕ) :
    PowerSeries.coeff (n + 1) (artanhFactor n ^ i) = if i = 1 then 1 else 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
  · simp
  · rw [pow_one, artanhFactor_eq, PowerSeries.coeff_X_pow_mul']
    simp
  · rw [coeff_artanhFactor_pow_eq_zero (by nlinarith)]
    simp [show i ≠ 1 by omega]

/-- `Z^i = ∏ₗ h_n(xₗ)^i`. -/
theorem artanhArgument_pow (n i : ℕ) :
    artanhArgument n ^ i = ∏ l : Fin 3,
      (artanhFactor n ^ i).subst (MvPowerSeries.X l : MvPowerSeries (Fin 3) ℚ) := by
  rw [artanhArgument, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun l _ ↦
    (PowerSeries.subst_pow (PowerSeries.HasSubst.X l) _ i).symm

/-- The coefficients of `Z^i`. -/
theorem coeff_artanhArgument_pow (n i : ℕ) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff m (artanhArgument n ^ i) =
      ∏ l : Fin 3, PowerSeries.coeff (m l) (artanhFactor n ^ i) := by
  rw [artanhArgument_pow, coeff_prod_subst_X]

/-- `Z` has zero constant coefficient. -/
theorem constantCoeff_artanhArgument (n : ℕ) :
    MvPowerSeries.constantCoeff (artanhArgument n) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← pow_one (artanhArgument n),
    coeff_artanhArgument_pow]
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (coeff_artanhFactor_pow_eq_zero (by simp))

/-- The coefficients of `G = log(1 + X) - log(1 - X)`. -/
theorem coeff_seriesY₂ (i : ℕ) :
    PowerSeries.coeff i seriesY₂ = if Odd i then 2 / (i : ℚ) else 0 := by
  rw [seriesY₂_eq, show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) by rw [map_ofNat],
    PowerSeries.coeff_C_mul, artanhSeries, PowerSeries.coeff_mk]
  split_ifs <;> ring

/-- (S): `Δ = G(Z)`. -/
theorem artanhModel_eq (n : ℕ) : artanhModel n = seriesY₂.subst (artanhArgument n) := by
  have hZ : PowerSeries.HasSubst (artanhArgument n) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_artanhArgument n)
  have hX : PowerSeries.HasSubst (-(PowerSeries.X : ℚ⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hneg : (-(PowerSeries.X : ℚ⟦X⟧)).subst (artanhArgument n) = -artanhArgument n := by
    rw [← PowerSeries.coe_substAlgHom hZ, map_neg, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hZ]
  rw [artanhModel, seriesY₂, ← PowerSeries.coe_substAlgHom hZ, map_sub,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_comp_subst_apply hX hZ, hneg]

/-- The coefficients of `Δ`. -/
theorem coeff_artanhModel (n : ℕ) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff m (artanhModel n) = ∑ᶠ i : ℕ, PowerSeries.coeff i seriesY₂ *
      ∏ l : Fin 3, PowerSeries.coeff (m l) (artanhFactor n ^ i) := by
  rw [artanhModel_eq, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_artanhArgument n))]
  exact finsum_congr fun i ↦ by rw [coeff_artanhArgument_pow, smul_eq_mul]

/-- The coefficient of `q^a u^j v^k` in `Δ`. -/
theorem coeff_expo_artanhModel (n a j k : ℕ) :
    MvPowerSeries.coeff (expo a j k) (artanhModel n) =
      ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i seriesY₂ *
        (PowerSeries.coeff a (artanhFactor n ^ i) * PowerSeries.coeff j (artanhFactor n ^ i) *
          PowerSeries.coeff k (artanhFactor n ^ i)) := by
  rw [coeff_artanhModel, finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.prod_univ_three]; rfl
  · intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hij
    apply hi
    rw [Fin.prod_univ_three, show expo a j k 1 = j from rfl,
      coeff_artanhFactor_pow_eq_zero (m := j) (by nlinarith)]
    ring

/-- The slices of `Δ`: `Δ_{j,k} = Σ_{i ≤ j} c_i h_n^i`. -/
theorem slice_artanhModel (n j k : ℕ) :
    slice (artanhModel n) j k = ∑ i ∈ Finset.range (j + 1),
      (PowerSeries.coeff i seriesY₂ * PowerSeries.coeff j (artanhFactor n ^ i) *
        PowerSeries.coeff k (artanhFactor n ^ i)) • artanhFactor n ^ i := by
  ext a
  rw [slice, PowerSeries.coeff_mk, coeff_expo_artanhModel, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-! ### The rational slices -/

/-- The rational function `H_n(q) = q^(n+1) (1 - q) / (1 + q)^(2n+3)`, whose expansion is `h_n`. -/
def artanhFactorRat (n : ℕ) : RatFunc ℚ :=
  RatFunc.X ^ (n + 1) * (1 - RatFunc.X) / (1 + RatFunc.X) ^ (2 * n + 3)

/-- `(1 + X) Σ (-1)^k X^k = 1`. -/
theorem one_add_X_mul_mk_neg_one_pow :
    (1 + PowerSeries.X : ℚ⟦X⟧) * PowerSeries.mk (fun k ↦ (-1 : ℚ) ^ k) = 1 := by
  ext m
  rw [add_mul, one_mul, map_add]
  cases m with
  | zero => simp
  | succ m => simp [PowerSeries.coeff_succ_X_mul, pow_succ]

/-- The expansion of `H_n` is `h_n`. -/
theorem coe_artanhFactorRat (n : ℕ) :
    ((artanhFactorRat n : RatFunc ℚ) : ℚ⸨X⸩) = ((artanhFactor n : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  have hinv : ((PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (1 + HahnSeries.single 1 1)⁻¹ := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) one_add_X_mul_mk_neg_one_pow
    rw [map_mul, map_add, map_one, HahnSeries.ofPowerSeries_X] at h
    exact eq_inv_of_mul_eq_one_right h
  simp only [artanhFactorRat, artanhFactor, map_div₀, map_mul, map_pow, map_sub, map_one, map_add,
    RatFunc.coe_X, HahnSeries.ofPowerSeries_X, hinv]
  rw [div_eq_mul_inv, inv_pow]

/-- `C c = c` in `ℚ(q)`. -/
theorem ratFunc_C_eq_ratCast (c : ℚ) : RatFunc.C c = (c : RatFunc ℚ) := by
  rw [← RatFunc.algebraMap_eq_C, eq_ratCast]

/-- The expansion of `Σ cᵢ H_n^i` is `Σ cᵢ h_n^i`. -/
theorem coe_sum_C_mul_artanhFactorRat (n M : ℕ) (c : ℕ → ℚ) :
    ((∑ i ∈ Finset.range (M + 1), RatFunc.C (c i) * artanhFactorRat n ^ i : RatFunc ℚ) :
        ℚ⸨X⸩) =
      ((∑ i ∈ Finset.range (M + 1), c i • artanhFactor n ^ i : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  simp only [map_sum, map_mul, map_pow, coe_artanhFactorRat, map_ratCast,
    PowerSeries.smul_eq_C_mul, HahnSeries.ofPowerSeries_C, eq_ratCast]

/-- `reciprocal` is a ring endomorphism of `ℚ(q)` sending `q` to `1/q`. -/
theorem exists_ringHom_reciprocal :
    ∃ ψ : RatFunc ℚ →+* RatFunc ℚ, (∀ R, reciprocal R = ψ R) ∧
      ψ RatFunc.X * RatFunc.X = 1 := by
  have htr : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert RatFunc.transcendental_X (K := ℚ)
    exact Subsingleton.elim _ _
  have hinj : Function.Injective (Polynomial.aeval (R := ℚ) (RatFunc.X⁻¹ : RatFunc ℚ)) := by
    rw [← transcendental_iff_injective, Transcendental, IsAlgebraic.inv_iff]
    exact htr
  have hinj' : Function.Injective (Polynomial.eval₂RingHom (algebraMap ℚ (RatFunc ℚ))
      (RatFunc.X⁻¹ : RatFunc ℚ)) := by
    intro p q h
    apply hinj
    rwa [Polynomial.coe_eval₂RingHom, ← Polynomial.aeval_def, ← Polynomial.aeval_def] at h
  have hφ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj'
  refine ⟨RatFunc.liftRingHom _ hφ, fun R ↦ ?_, ?_⟩
  · conv_rhs => rw [← RatFunc.num_div_denom R]
    rw [RatFunc.liftRingHom_apply_div, reciprocal, RatFunc.eval, Polynomial.coe_eval₂RingHom]
  · have h := RatFunc.liftRingHom_apply_div _ hφ Polynomial.X 1
    rw [map_one, div_one, map_one, div_one, RatFunc.algebraMap_X, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] at h
    rw [h]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero

/-- `1 + q ≠ 0` in `ℚ(q)`. -/
theorem one_add_X_ne_zero : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add]
  refine RatFunc.algebraMap_ne_zero ?_
  rw [add_comm, ← Polynomial.C_1]
  exact Polynomial.X_add_C_ne_zero 1

/-- `Σ cᵢ H_n^i` is reciprocal-odd when only odd powers occur: `H_n(1/q) = -H_n(q)`. -/
theorem reciprocal_sum_C_mul_artanhFactorRat (n M : ℕ) (c : ℕ → ℚ)
    (hc : ∀ i, Even i → c i = 0) :
    reciprocal (∑ i ∈ Finset.range (M + 1), RatFunc.C (c i) * artanhFactorRat n ^ i) =
      -∑ i ∈ Finset.range (M + 1), RatFunc.C (c i) * artanhFactorRat n ^ i := by
  obtain ⟨ψ, hψ, hX⟩ := exists_ringHom_reciprocal
  have hH : ψ (artanhFactorRat n) = -artanhFactorRat n := by
    obtain ⟨a, ha⟩ : ∃ a, ψ RatFunc.X = a := ⟨_, rfl⟩
    rw [ha] at hX
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hX
    have h1 := one_add_X_ne_zero
    have key : RatFunc.X ^ (n + 1) * a ^ (2 * n + 3) = a ^ (n + 2) := by
      rw [show 2 * n + 3 = (n + 1) + (n + 2) by ring, pow_add a, ← mul_assoc, ← mul_pow,
        mul_comm RatFunc.X a, hX, one_pow, one_mul]
    simp only [artanhFactorRat, map_div₀, map_mul, map_pow, map_sub, map_one, map_add, ha]
    rw [show 1 + a = (1 + RatFunc.X) * a by linear_combination -hX,
      show 1 - a = -((1 - RatFunc.X) * a) by linear_combination -hX, ← neg_div,
      div_eq_div_iff (pow_ne_zero _ (mul_ne_zero h1 ha0)) (pow_ne_zero _ h1), mul_pow]
    linear_combination (1 - RatFunc.X) * (1 + RatFunc.X) ^ (2 * n + 3) * key
  rw [hψ, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, ratFunc_C_eq_ratCast, map_ratCast, hH]
  rcases Nat.even_or_odd i with he | ho
  · rw [hc i he, Rat.cast_zero, zero_mul, zero_mul, neg_zero]
  · rw [ho.neg_pow, mul_neg]

/-- `Σ_{i ≤ M} cᵢ H_n^i` has denominator dividing `(q + 1)^((2n+3) M)`. -/
theorem denom_sum_C_mul_artanhFactorRat_dvd (n M : ℕ) (c : ℕ → ℚ) :
    (∑ i ∈ Finset.range (M + 1), RatFunc.C (c i) * artanhFactorRat n ^ i).denom ∣
      (Polynomial.X + 1) ^ ((2 * n + 3) * M) := by
  have hR : ∑ i ∈ Finset.range (M + 1), RatFunc.C (c i) * artanhFactorRat n ^ i =
      algebraMap ℚ[X] (RatFunc ℚ) (∑ i ∈ Finset.range (M + 1), Polynomial.C (c i) *
        (Polynomial.X ^ ((n + 1) * i) * (1 - Polynomial.X) ^ i *
          (Polynomial.X + 1) ^ ((2 * n + 3) * (M - i)))) /
      algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.X + 1) ^ ((2 * n + 3) * M)) := by
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, RatFunc.algebraMap_C, mul_div_assoc,
      show (2 * n + 3) * M = (2 * n + 3) * i + (2 * n + 3) * (M - i) by
        rw [← mul_add, Nat.add_sub_cancel' hiM]]
    congr 1
    have h1 : (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by rw [add_comm]; exact one_add_X_ne_zero
    simp only [map_mul, map_pow, map_add, map_sub, map_one, RatFunc.algebraMap_X]
    rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ h1), artanhFactorRat, div_pow, mul_pow,
      ← pow_mul, ← pow_mul, add_comm 1 RatFunc.X]
  rw [hR]
  exact RatFunc.denom_div_dvd _ _

open scoped RatFunc in
/-- The expansion map `ℚ(q) → ℚ((q))` is injective. -/
theorem coe_ratFunc_injective : Function.Injective (fun R : RatFunc ℚ ↦ (R : ℚ⸨X⸩)) :=
  (algebraMap (RatFunc ℚ) ℚ⸨X⸩).injective

/-! ### Symmetry and integrality -/

/-- `Z` is `S₃`-symmetric. -/
theorem rename_artanhArgument (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    MvPowerSeries.rename σ (artanhArgument n) = artanhArgument n := by
  rw [artanhArgument, map_prod]
  simp_rw [rename_subst_powerSeries σ (PowerSeries.HasSubst.X _), MvPowerSeries.rename_X]
  exact Equiv.prod_comp σ fun i ↦
    (artanhFactor n).subst (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℚ)

/-- `Z` has integer coefficients. -/
theorem exists_map_eq_artanhArgument (n : ℕ) :
    ∃ Z : MvPowerSeries (Fin 3) ℤ, MvPowerSeries.map (Int.castRingHom ℚ) Z = artanhArgument n := by
  set hZ : ℤ⟦X⟧ := PowerSeries.X ^ (n + 1) * (1 - PowerSeries.X) *
    (PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k) ^ (2 * n + 3) with hhZ
  have hmk : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k) =
      PowerSeries.mk fun k ↦ (-1 : ℚ) ^ k := by
    ext m
    simp
  have hmap : PowerSeries.map (Int.castRingHom ℚ) hZ = artanhFactor n := by
    rw [hhZ, map_mul, map_mul, map_pow, map_pow, map_sub, map_one, PowerSeries.map_X, hmk,
      artanhFactor]
  set Zℤ : MvPowerSeries (Fin 3) ℤ := fun m ↦ ∏ l : Fin 3, PowerSeries.coeff (m l) hZ with hZℤ
  have hcoeff : ∀ m, MvPowerSeries.coeff m Zℤ = ∏ l : Fin 3, PowerSeries.coeff (m l) hZ :=
    fun _ ↦ rfl
  refine ⟨Zℤ, ?_⟩
  ext m
  rw [MvPowerSeries.coeff_map, hcoeff, map_prod, ← pow_one (artanhArgument n),
    coeff_artanhArgument_pow, pow_one, ← hmap]
  simp only [PowerSeries.coeff_map]

/-- `exp Δ = (1 + Z)/(1 - Z)` has integer coefficients. -/
theorem hasIntegerCoeffs_formalExp_artanhModel (n : ℕ) :
    HasIntegerCoeffs (formalExp (artanhModel n)) := by
  obtain ⟨Zℤ, hZmap⟩ := exists_map_eq_artanhArgument n
  have hZQ0 := constantCoeff_artanhArgument n
  have hZ0 : MvPowerSeries.constantCoeff Zℤ = 0 := by
    have h := congrArg MvPowerSeries.constantCoeff hZmap
    rw [MvPowerSeries.constantCoeff_map, hZQ0] at h
    simpa using h
  set W : MvPowerSeries (Fin 3) ℤ := MvPowerSeries.invOfUnit (1 - Zℤ) 1 with hW
  have hW1 : (1 - Zℤ) * W = 1 := MvPowerSeries.mul_invOfUnit _ _ (by simp [hZ0])
  set Z := artanhArgument n with hZdef
  have hWQ : (1 - Z) * MvPowerSeries.map (Int.castRingHom ℚ) W = 1 := by
    rw [← hZmap, ← map_one (MvPowerSeries.map (Int.castRingHom ℚ)), ← map_sub, ← map_mul, hW1]
  have h1Z : MvPowerSeries.constantCoeff (1 - Z) = 1 := by simp [hZQ0]
  have hWc : MvPowerSeries.constantCoeff (MvPowerSeries.map (Int.castRingHom ℚ) W) = 1 := by
    have h := congrArg MvPowerSeries.constantCoeff hWQ
    rwa [map_mul, h1Z, one_mul, map_one] at h
  have hΔ : artanhModel n = (PowerSeries.log ℚ).subst ((1 + Z) - 1) +
      (PowerSeries.log ℚ).subst (MvPowerSeries.map (Int.castRingHom ℚ) W - 1) := by
    rw [log_subst_of_mul_eq_one (1 - Z) _ h1Z hWQ, add_sub_cancel_left, sub_sub_cancel_left,
      ← sub_eq_add_neg, artanhModel]
  have ha : MvPowerSeries.constantCoeff ((PowerSeries.log ℚ).subst ((1 + Z) - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp [hZQ0]) _ PowerSeries.constantCoeff_log
  have hb : MvPowerSeries.constantCoeff
      ((PowerSeries.log ℚ).subst (MvPowerSeries.map (Int.castRingHom ℚ) W - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp [hWc]) _ PowerSeries.constantCoeff_log
  refine ⟨(1 + Zℤ) * W, ?_⟩
  rw [formalExp, hΔ, exp_subst_add ha hb, exp_log_subst_eq_self (by simp [hZQ0]),
    exp_log_subst_eq_self hWc, map_mul, map_add, map_one, hZmap]

/-- **C42** (artanh countermodel): `Δ = log((1 + Z)/(1 - Z))` is `S₃`-symmetric, vanishes on the
coordinate planes, has rational slices that are reciprocal-odd and regular at `q = 1`, and
`exp Δ` is integral; yet `Δ ≠ 0`. -/
theorem artanhModel_properties (n : ℕ) :
    IsSymm₃ (artanhModel n) ∧ VanishesOnPlanes (artanhModel n) ∧
      (∀ j k, ∃ R : RatFunc ℚ,
        (R : ℚ⸨X⸩) = ((slice (artanhModel n) j k : ℚ⟦X⟧) : ℚ⸨X⸩) ∧
          reciprocal R = -R ∧ R.denom.eval 1 ≠ 0) ∧
      HasIntegerCoeffs (formalExp (artanhModel n)) ∧ artanhModel n ≠ 0 := by
  refine ⟨fun σ ↦ ?_, ?_, fun j k ↦ ?_, hasIntegerCoeffs_formalExp_artanhModel n, ?_⟩
  · rw [artanhModel_eq, rename_subst_powerSeries _
      (PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_artanhArgument n)),
      rename_artanhArgument]
  · rintro m ⟨l, hl⟩
    have h0 : ∀ i : ℕ, PowerSeries.coeff i seriesY₂ *
        ∏ l : Fin 3, PowerSeries.coeff (m l) (artanhFactor n ^ i) = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [coeff_seriesY₂]
      · rw [Finset.prod_eq_zero (Finset.mem_univ l)
          (by rw [hl]; exact coeff_artanhFactor_pow_eq_zero (by positivity)), mul_zero]
    rw [coeff_artanhModel]
    simp only [h0, finsum_zero]
  · set c : ℕ → ℚ := fun i ↦ PowerSeries.coeff i seriesY₂ *
      PowerSeries.coeff j (artanhFactor n ^ i) * PowerSeries.coeff k (artanhFactor n ^ i) with hc
    refine ⟨∑ i ∈ Finset.range (j + 1), RatFunc.C (c i) * artanhFactorRat n ^ i, ?_, ?_, ?_⟩
    · rw [coe_sum_C_mul_artanhFactorRat, slice_artanhModel]
    · refine reciprocal_sum_C_mul_artanhFactorRat n j c fun i hi ↦ ?_
      simp [hc, coeff_seriesY₂, Nat.not_odd_iff_even.mpr hi]
    · obtain ⟨r, hr⟩ := denom_sum_C_mul_artanhFactorRat_dvd n j c
      intro h0
      have h := congrArg (Polynomial.eval 1) hr
      rw [Polynomial.eval_mul, h0, zero_mul] at h
      norm_num at h
  · intro h0
    have h1 : PowerSeries.coeff (n + 1) (artanhFactor n) = 1 := by
      simpa using coeff_succ_artanhFactor_pow n 1
    have h := coeff_expo_artanhModel n (n + 1) (n + 1) (n + 1)
    rw [h0, map_zero, Finset.sum_eq_single 1] at h
    · simp [h1, coeff_seriesY₂] at h
    · intro b _ hb
      simp [coeff_succ_artanhFactor_pow, hb]
    · intro h1
      simp at h1

/-- **C43** (artanh countermodel, scope): for `n ≥ 3` the countermodel preserves the pole-order
cap bounds and top layers at `q = -1`. Reading: a slice `Δ_{j,k}` is regular at `q = -1` when
`j + k < 3`, and for `j + k ≥ 3` its pole order there is strictly below the cap
`2(j + k) - 5` of Theorem TP (a) (`r = 2`). -/
theorem artanhModel_below_cap (n : ℕ) (hn : 3 ≤ n) (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice (artanhModel n) j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (j + k < 3 → R.denom.rootMultiplicity (-1) = 0) ∧
      (3 ≤ j + k → R.denom.rootMultiplicity (-1) + 5 < 2 * (j + k)) := by
  set M := min j k / (n + 1) with hM
  set c : ℕ → ℚ := fun i ↦ PowerSeries.coeff i seriesY₂ *
    PowerSeries.coeff j (artanhFactor n ^ i) * PowerSeries.coeff k (artanhFactor n ^ i) with hc
  have hMj : M ≤ j := (Nat.div_le_self _ _).trans (min_le_left j k)
  have hslice : slice (artanhModel n) j k =
      ∑ i ∈ Finset.range (M + 1), c i • artanhFactor n ^ i := by
    have hsub : Finset.range (M + 1) ⊆ Finset.range (j + 1) :=
      Finset.range_subset_range.mpr (by omega)
    rw [slice_artanhModel]
    symm
    refine Finset.sum_subset hsub fun i _ hi ↦ ?_
    have hlt : min j k < i * (n + 1) := by
      rw [Finset.mem_range, not_lt] at hi
      have h' : min j k / (n + 1) < i := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp h'
    have hci : c i = 0 := by
      rcases min_lt_iff.mp hlt with h | h
      · simp [hc, coeff_artanhFactor_pow_eq_zero (show j < (n + 1) * i by rwa [mul_comm])]
      · simp [hc, coeff_artanhFactor_pow_eq_zero (show k < (n + 1) * i by rwa [mul_comm])]
    rw [hci, zero_smul]
  have hReq : R = ∑ i ∈ Finset.range (M + 1), RatFunc.C (c i) * artanhFactorRat n ^ i := by
    apply coe_ratFunc_injective
    simp only
    rw [coe_sum_C_mul_artanhFactorRat, ← hslice]
    exact hR
  have hdvd := denom_sum_C_mul_artanhFactorRat_dvd n M c
  rw [← hReq] at hdvd
  have hmult : R.denom.rootMultiplicity (-1) ≤ (2 * n + 3) * M := by
    have hne : ((Polynomial.X + 1 : ℚ[X]) ^ ((2 * n + 3) * M)) ≠ 0 :=
      pow_ne_zero _ (by simpa using Polynomial.X_add_C_ne_zero (1 : ℚ))
    calc R.denom.rootMultiplicity (-1)
        ≤ ((Polynomial.X + 1 : ℚ[X]) ^ ((2 * n + 3) * M)).rootMultiplicity (-1) :=
          Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hne hdvd _
      _ = (2 * n + 3) * M := by
          rw [show (Polynomial.X + 1 : ℚ[X]) = Polynomial.X - Polynomial.C (-1) by simp,
            Polynomial.rootMultiplicity_X_sub_C_pow]
  have hMk : M * (n + 1) ≤ j ∧ M * (n + 1) ≤ k := by
    have h := Nat.div_mul_le_self (min j k) (n + 1)
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have h3 : M * 3 ≤ M * n := Nat.mul_le_mul_left M hn
  refine ⟨fun hjk ↦ ?_, fun hjk ↦ ?_⟩
  · have hM0 : M = 0 := Nat.div_eq_of_lt ((min_le_left j k).trans_lt (by omega))
    rw [hM0, mul_zero] at hmult
    omega
  · rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0, mul_zero] at hmult
      omega
    · have e1 : (2 * n + 3) * M = 2 * (M * n) + 3 * M := by ring
      have e2 : M * (n + 1) = M * n + M := by ring
      rw [e1] at hmult
      rw [e2] at hMk
      omega

end Ising3D
