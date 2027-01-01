import Ising.Shared.ClosedForms.Onsager.CountWin

/-!
# Counting lemma, part 2: the derivations `δ_i` and `∂/∂z_j`

A family `φ_e` of `ℂ`-linear maps on Laurent polynomials, indexed by coupling exponents, with
`φ_{e₁ + e₂}(x y) = φ_{e₁}(x) y + x φ_{e₂}(y)` acts coefficientwise on series and gives a
derivation of `onsager_Ser n m`. Two instances are used:

* the Euler derivation `δ_i = t_i ∂/∂t_i` (`φ_e` = multiplication by `e_i`), which agrees with
  `onsager_eulerPow (single i 1)` and preserves every window `W(d, L)`;
* the angle derivative `∂/∂z_j` acting coefficientwise (`φ_e = onsager_dz j`), which maps
  `W(d, L)` into `W(d, L + 1)`.

The file also records `δ^(a + a') = δ^a δ^a'`, the basic algebra of `onsager_eulerPow`.
-/

namespace Ising3D

/-- A family `φ_e` of linear maps on Laurent polynomials applied coefficientwise:
the coefficient of `t^e` of the image of `h` is `φ_e (coeff e h)`. -/
noncomputable def onsager_cnt_lift {n m : ℕ}
    (φ : (Fin n →₀ ℕ) → onsager_Angle m →ₗ[ℂ] onsager_Angle m) :
    onsager_Ser n m →ₗ[ℂ] onsager_Ser n m where
  toFun h e := φ e (MvPowerSeries.coeff e h)
  map_add' _ _ := MvPowerSeries.ext fun e ↦ map_add (φ e) _ _
  map_smul' c _ := MvPowerSeries.ext fun e ↦ map_smul (φ e) c _

/-- The coefficients of the coefficientwise operator. -/
theorem onsager_cnt_coeff_lift {n m : ℕ}
    (φ : (Fin n →₀ ℕ) → onsager_Angle m →ₗ[ℂ] onsager_Angle m) (h : onsager_Ser n m)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_cnt_lift φ h) = φ e (MvPowerSeries.coeff e h) :=
  rfl

/-- Leibniz rule for a coefficientwise operator whose components satisfy the graded Leibniz rule
`φ_{e₁ + e₂}(x y) = φ_{e₁}(x) y + x φ_{e₂}(y)`. -/
theorem onsager_cnt_lift_mul {n m : ℕ}
    (φ : (Fin n →₀ ℕ) → onsager_Angle m →ₗ[ℂ] onsager_Angle m)
    (hφ : ∀ e₁ e₂ x y, φ (e₁ + e₂) (x * y) = φ e₁ x * y + x * φ e₂ y)
    (x y : onsager_Ser n m) :
    onsager_cnt_lift φ (x * y) = onsager_cnt_lift φ x * y + x * onsager_cnt_lift φ y := by
  classical
  ext e : 1
  rw [map_add, onsager_cnt_coeff_lift, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, hφ]
  rfl

/-- The derivation of `onsager_Ser n m` obtained from a graded-Leibniz family `φ_e`. -/
noncomputable def onsager_cnt_der {n m : ℕ}
    (φ : (Fin n →₀ ℕ) → onsager_Angle m →ₗ[ℂ] onsager_Angle m)
    (hφ : ∀ e₁ e₂ x y, φ (e₁ + e₂) (x * y) = φ e₁ x * y + x * φ e₂ y) :
    Derivation ℂ (onsager_Ser n m) (onsager_Ser n m) :=
  Derivation.mk' (onsager_cnt_lift φ) fun a b ↦ by
    rw [onsager_cnt_lift_mul φ hφ, smul_eq_mul, smul_eq_mul]
    ring

/-- The coefficients of the derivation built from `φ`. -/
theorem onsager_cnt_coeff_der {n m : ℕ}
    (φ : (Fin n →₀ ℕ) → onsager_Angle m →ₗ[ℂ] onsager_Angle m)
    (hφ : ∀ e₁ e₂ x y, φ (e₁ + e₂) (x * y) = φ e₁ x * y + x * φ e₂ y)
    (h : onsager_Ser n m) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_cnt_der φ hφ h) = φ e (MvPowerSeries.coeff e h) :=
  rfl

/-! ### The Euler derivation -/

/-- The component of `δ_i` on the coefficient of `t^e`: multiplication by `e_i`. -/
noncomputable def onsager_cnt_eulerComp {n m : ℕ} (i : Fin n) (e : Fin n →₀ ℕ) :
    onsager_Angle m →ₗ[ℂ] onsager_Angle m :=
  LinearMap.mulLeft ℂ ((e i : ℕ) : onsager_Angle m)

/-- Graded Leibniz rule for multiplication by `e_i`. -/
theorem onsager_cnt_eulerComp_mul {n m : ℕ} (i : Fin n) (e₁ e₂ : Fin n →₀ ℕ)
    (x y : onsager_Angle m) :
    onsager_cnt_eulerComp i (e₁ + e₂) (x * y) =
      onsager_cnt_eulerComp i e₁ x * y + x * onsager_cnt_eulerComp i e₂ y := by
  simp only [onsager_cnt_eulerComp, LinearMap.mulLeft_apply, Finsupp.add_apply, Nat.cast_add]
  ring

/-- The Euler derivation `δ_i = t_i ∂/∂t_i` on `onsager_Ser n m`. -/
noncomputable def onsager_cnt_eulerD {n m : ℕ} (i : Fin n) :
    Derivation ℂ (onsager_Ser n m) (onsager_Ser n m) :=
  onsager_cnt_der (onsager_cnt_eulerComp i) (onsager_cnt_eulerComp_mul i)

/-- `δ^0` is the identity. -/
theorem onsager_cnt_eulerPow_zero {n m : ℕ} (F : onsager_Ser n m) :
    onsager_eulerPow 0 F = F := by
  ext e : 1
  simp [onsager_eulerPow, MvPowerSeries.coeff_apply]

/-- `δ^(a + a') = δ^a ∘ δ^a'`. -/
theorem onsager_cnt_eulerPow_add {n m : ℕ} (a a' : Fin n →₀ ℕ) (F : onsager_Ser n m) :
    onsager_eulerPow (a + a') F = onsager_eulerPow a (onsager_eulerPow a' F) := by
  ext e : 1
  simp only [onsager_eulerPow, MvPowerSeries.coeff_apply, Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib, mul_assoc]

/-- `δ^{e_i}` is the Euler derivation `δ_i`. -/
theorem onsager_cnt_eulerPow_single {n m : ℕ} (i : Fin n) (F : onsager_Ser n m) :
    onsager_eulerPow (Finsupp.single i 1) F = onsager_cnt_eulerD i F := by
  ext e : 1
  change (∏ k, ((e k : ℕ) : onsager_Angle m) ^ (Finsupp.single i 1 k)) *
    MvPowerSeries.coeff e F = ((e i : ℕ) : onsager_Angle m) * MvPowerSeries.coeff e F
  rw [← Finsupp.prod_pow, Finsupp.prod_single_index (by rw [pow_zero]), pow_one]

/-- `δ_i` preserves every window `W(d, L)`. -/
theorem onsager_cnt_eulerD_mem {n m d L : ℕ} (i : Fin n) {h : onsager_Ser n m}
    (hh : h ∈ onsager_cnt_win d L) : onsager_cnt_eulerD i h ∈ onsager_cnt_win d L := by
  intro e b hb
  refine hh e b fun h0 ↦ hb ?_
  change (((e i : ℕ) : onsager_Angle m) * MvPowerSeries.coeff e h).coeff b = 0
  rw [← nsmul_eq_mul]
  change (e i) • (MvPowerSeries.coeff e h).coeff b = 0
  rw [h0, smul_zero]

/-! ### The angle derivative -/

/-- `∂/∂z_j z^b = b_j z^{b - e_j}` on a single term. -/
theorem onsager_cnt_dz_single {m : ℕ} (j : Fin m) (b : Fin m →₀ ℤ) (r : ℂ) :
    onsager_dz j (AddMonoidAlgebra.single b r) =
      AddMonoidAlgebra.single (b - Finsupp.single j 1) (((b j : ℤ) : ℂ) * r) := by
  simp only [onsager_dz, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, AddMonoidAlgebra.coeffLinearEquiv_symm_apply]
  rw [Finsupp.smul_single, smul_eq_mul]
  rfl

/-- Leibniz rule for `∂/∂z_j` on Laurent polynomials. -/
theorem onsager_cnt_dz_mul {m : ℕ} (j : Fin m) (x y : onsager_Angle m) :
    onsager_dz j (x * y) = onsager_dz j x * y + x * onsager_dz j y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']
    abel
  | single b r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']
      abel
    | single c s =>
      rw [AddMonoidAlgebra.single_mul_single, onsager_cnt_dz_single, onsager_cnt_dz_single,
        onsager_cnt_dz_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single,
        show b - Finsupp.single j 1 + c = b + c - Finsupp.single j 1 by abel,
        show b + (c - Finsupp.single j 1) = b + c - Finsupp.single j 1 by abel,
        ← AddMonoidAlgebra.single_add]
      congr 1
      simp only [Finsupp.add_apply, Int.cast_add]
      ring

/-- Coefficients of `∂/∂z_j x`: the coefficient of `z^b` is `(b_j + 1)` times the coefficient
of `z^{b + e_j}` in `x`. -/
theorem onsager_cnt_dz_coeff {m : ℕ} (j : Fin m) (x : onsager_Angle m) (b : Fin m →₀ ℤ) :
    (onsager_dz j x).coeff b = (((b j : ℤ) : ℂ) + 1) * x.coeff (b + Finsupp.single j 1) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single c r =>
    rw [onsager_cnt_dz_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : c = b + Finsupp.single j 1
    · subst h
      simp only [add_sub_cancel_right, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same,
        Int.cast_add, Int.cast_one]
    · have h' : ¬ c - Finsupp.single j 1 = b := fun h' ↦ h (by rw [← h']; abel)
      simp only [h, h', ↓reduceIte, mul_zero]

/-- The angle derivative `∂/∂z_j`, acting coefficientwise, as a derivation of
`onsager_Ser n m`. -/
noncomputable def onsager_cnt_dzD {n m : ℕ} (j : Fin m) :
    Derivation ℂ (onsager_Ser n m) (onsager_Ser n m) :=
  onsager_cnt_der (fun _ ↦ onsager_dz j) fun _ _ x y ↦ onsager_cnt_dz_mul j x y

/-- `∂/∂z_j` maps the window `W(d, L)` into `W(d, L + 1)`. -/
theorem onsager_cnt_dzD_mem {n m d L : ℕ} (j : Fin m) {h : onsager_Ser n m}
    (hh : h ∈ onsager_cnt_win d L) : onsager_cnt_dzD j h ∈ onsager_cnt_win d (L + 1) := by
  intro e b hb
  change (onsager_dz j (MvPowerSeries.coeff e h)).coeff b ≠ 0 at hb
  rw [onsager_cnt_dz_coeff] at hb
  obtain ⟨h1, h2⟩ := hh e _ (right_ne_zero_of_mul hb)
  refine ⟨h1, fun k ↦ ?_⟩
  have hk := abs_le.1 (h2 k)
  have hs : |(Finsupp.single j 1 : Fin m →₀ ℤ) k| ≤ 1 := by
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  have hs' := abs_le.1 hs
  rw [Finsupp.add_apply] at hk
  rw [abs_le]
  push_cast
  constructor <;> omega

/-- `δ_i` maps `W(d, L)` into `W(d, L + 1)` (a weakening matching `∂/∂z_j`). -/
theorem onsager_cnt_eulerD_mem' {n m d L : ℕ} (i : Fin n) {h : onsager_Ser n m}
    (hh : h ∈ onsager_cnt_win d L) : onsager_cnt_eulerD i h ∈ onsager_cnt_win d (L + 1) :=
  onsager_cnt_win_mono le_rfl (Nat.le_succ L) (onsager_cnt_eulerD_mem i hh)

end Ising3D
