module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ArchimedeanNorm.Analytic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def thetaSeries (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((intVector n + α) ⬝ᵥ τ *ᵥ (intVector n + α)) +
    2 * Real.pi * I * ((intVector n + α) ⬝ᵥ (z + β)))

def residueVector (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem thetaFunction_eq_thetaSeries (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g M) :
    thetaFunction M τ z c = thetaSeries τ (residueVector M c.1) (residueVector M c.2) z := by
  unfold thetaFunction thetaSeries
  rfl

theorem thetaSeries_add_intVector_left (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : thetaSeries τ (α + intVector k) β z = thetaSeries τ α β z := by
  unfold thetaSeries
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((intVector n + α) ⬝ᵥ τ *ᵥ (intVector n + α)) +
      2 * Real.pi * I * ((intVector n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : intVector (n + k) + α = intVector n + (α + intVector k) := by
    ext j; simp [intVector]; ring
  rw [this]

theorem thetaSeries_add_intVector_right (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : thetaSeries τ α (β + intVector l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVector l)) * thetaSeries τ α β z := by
  unfold thetaSeries
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (intVector n ⬝ᵥ intVector l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [intVector, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((intVector n + α) ⬝ᵥ τ *ᵥ (intVector n + α)) +
        2 * Real.pi * I * ((intVector n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ intVector l)) *
        exp (2 * Real.pi * I * (intVector n ⬝ᵥ intVector l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem dotProduct_mulVec_comm_of_isSymm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem thetaSeries_eq_exp_mul_thetaSeries_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : thetaSeries τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        thetaSeries τ 0 0 (z + τ *ᵥ α + β) := by
  unfold thetaSeries
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := dotProduct_mulVec_comm_of_isSymm hτ α (intVector n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem thetaSeries_add_intVector (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : thetaSeries τ α β (z + intVector n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ intVector n)) * thetaSeries τ α β z := by
  rw [← thetaSeries_add_intVector_right]
  have hz : z + intVector n + β = z + (β + intVector n) := by abel
  unfold thetaSeries
  rw [hz]

theorem thetaSeries_add_mulVec_intVector {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : thetaSeries τ α β (z + τ *ᵥ intVector n) =
      exp (-(Real.pi * I * (intVector n ⬝ᵥ τ *ᵥ intVector n)) -
        2 * Real.pi * I * (intVector n ⬝ᵥ (z + β))) * thetaSeries τ α β z := by
  unfold thetaSeries
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (intVector n ⬝ᵥ τ *ᵥ intVector n)) -
        2 * Real.pi * I * (intVector n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((intVector m + α) ⬝ᵥ τ *ᵥ (intVector m + α)) +
        2 * Real.pi * I * ((intVector m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have hv : intVector (m + n) = intVector m + intVector n := by
    ext j; simp [intVector]
  have h1 := dotProduct_mulVec_comm_of_isSymm hτ (intVector m) (intVector n)
  have h2 := dotProduct_mulVec_comm_of_isSymm hτ α (intVector n)
  rw [hv]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma levelTheta_one_eq (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    levelTheta 1 τ u = thetaSeries τ 0 0 := by
  ext z
  unfold levelTheta thetaSeries
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((intVector m + 0) ⬝ᵥ τ *ᵥ (intVector m + 0)) +
      2 * Real.pi * I * ((intVector m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = intVector (m + u) := by
    ext j; simp [intVector]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma range_levelTheta_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (levelTheta 1 τ) = {thetaSeries τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, levelTheta_one_eq]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem exists_eq_mul_thetaSeries (hspan : LevelThetaSpan) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + intVector n) = exp (2 * Real.pi * I * (α ⬝ᵥ intVector n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ intVector n) =
      exp (-(Real.pi * I * (intVector n ⬝ᵥ τ *ᵥ intVector n)) -
        2 * Real.pi * I * (intVector n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * thetaSeries τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have hlin : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((hlin.const_mul _).const_add _).neg.cexp.mul hf'
  have hlev : IsLevelTheta 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + intVector m - e - β = (w - e - β) + intVector m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ intVector m - e - β = (w - e - β) + τ *ᵥ intVector m := by abel
      have hs := dotProduct_mulVec_comm_of_isSymm hτ.1 α (intVector m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := hspan g 1 τ one_pos hτ h hlev
  rw [range_levelTheta_one, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [thetaSeries_eq_exp_mul_thetaSeries_zero hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def residueOf (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma residueOf_cast (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((residueOf M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [residueOf]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma div_eq_residueVector_add (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      residueVector M (residueOf M hM u) + intVector (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [residueVector, intVector, residueOf_cast]
  rw [hu]
  field_simp

theorem thetaSeries_div_eq (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    thetaSeries τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (residueVector M (residueOf M hM u) ⬝ᵥ intVector (fun j => v j / (M : ℤ)))) *
        thetaFunction M τ z (residueOf M hM u, residueOf M hM v) := by
  rw [div_eq_residueVector_add M hM u, div_eq_residueVector_add M hM v,
    thetaSeries_add_intVector_left, thetaSeries_add_intVector_right, thetaFunction_eq_thetaSeries]

theorem differentiable_thetaSeries_div (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (thetaSeries τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : thetaSeries τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (residueVector M (residueOf M hM u) ⬝ᵥ intVector (fun j => v j / (M : ℤ)))) *
        thetaFunction M τ z (residueOf M hM u, residueOf M hM v) := by
    ext z; exact thetaSeries_div_eq M hM τ u v z
  rw [h]
  exact (ArchSqNormAnalytic.differentiable_thetaFunction hτ.2 _).const_mul _

theorem differentiable_thetaSeries_div_mulVec (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      thetaSeries τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (differentiable_thetaSeries_div M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end AbcNumberFields.ThetaHeights
