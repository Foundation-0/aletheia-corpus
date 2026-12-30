import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality
open scoped Kronecker

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  (ι : Type) [DecidableEq ι]

def scalarMatrix (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := regular ω (a • (1 : Matrix ι ι (𝓞 𝔽)))

private theorem regular_smul_one {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (x : S) :
    regular b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [regular, Matrix.kroneckerMap_apply]
  · simp [regular, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

variable {ι}

omit [DecidableEq n] in
private theorem repr_coe_eq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]

private theorem castMatrix_leftMulMatrix {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    intCastMatrix₂ ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [intCastMatrix₂, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← repr_coe_eq ω hb (a * ω i)]
  rfl

variable [Fintype ι]

theorem scalarMatrix_mul (a b : 𝓞 𝔽) : scalarMatrix ω ι (a * b) = scalarMatrix ω ι a * scalarMatrix ω ι b := by
  simp only [scalarMatrix, regular_smul_one, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]

theorem scalarMatrix_intCast (q : ℤ) : scalarMatrix ω ι (q : 𝓞 𝔽) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [scalarMatrix, regular_smul_one, hq, map_zsmul, map_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]

theorem castMatrix_scalarMatrix (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    intCastMatrix₂ ℚ (scalarMatrix ω ι a) = regular b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [scalarMatrix, regular_smul_one, regular_smul_one, ← castMatrix_leftMulMatrix ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [intCastMatrix₂, Matrix.kroneckerMap_apply]
  · simp [intCastMatrix₂, Matrix.kroneckerMap_apply, h]

theorem scalarMatrix_injective {a : 𝓞 𝔽} (ha : a ≠ 0) : Function.Injective (scalarMatrix ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have hrow : ∀ (v : ι × n → ℤ) (k : ι) (k' : n),
      (scalarMatrix ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [scalarMatrix, regular_smul_one, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← hrow, ← hrow, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'

private theorem supNorm_le_of_abs_le {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (supNorm t : ℝ) ≤ B := by
  have hle : supNorm t ≤ ⌊B⌋₊ :=
    Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)

omit [DecidableEq n] in
private theorem exists_abs_repr_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤ C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤
        c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set RB := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have hRB : ∀ (x : 𝓞 𝔽) j, |(RB.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply, integralBasis_repr_apply] at h
    have h' : |(RB.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (RB j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (RB.repr x j : ℝ) * ω.repr (RB j) k := by
    have h := congrArg (fun y => ω.repr y k) (RB.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  calc |∑ j, (RB.repr x j : ℝ) * ω.repr (RB j) k|
      ≤ ∑ j, |(RB.repr x j : ℝ) * ω.repr (RB j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (RB j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hRB x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (RB j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (RB j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring

theorem exists_log_supNorm_scalarMatrix_le :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (supNorm (scalarMatrix ω ι a)) ≤ lh a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := exists_abs_repr_le ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with hKdef
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(scalarMatrix ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have hprod : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have hha := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : scalarMatrix ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [scalarMatrix, regular_smul_one, Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left hprod hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [hKdef]; linarith) hha
    · have e : scalarMatrix ω ι a (k, k') (i, i') = 0 := by
        simp [scalarMatrix, regular_smul_one, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) hha
  have hsup := supNorm_le_of_abs_le (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ lh a := Real.log_nonneg (le_max_left _ _)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (supNorm (scalarMatrix ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have hha : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (supNorm (scalarMatrix ω ι a)) ≤ Real.log (K * house (a : 𝔽)) := Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) hha.ne'
      _ ≤ Real.log K + lh a := by
          gcongr
          exact Real.log_le_log hha (le_max_right _ _)
      _ = lh a + Real.log K := add_comm _ _

theorem sumLogRowSupport_le {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    sumLogRowSupport g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold sumLogRowSupport
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end AbcNumberFields.DegreeFree
