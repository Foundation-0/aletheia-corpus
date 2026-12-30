module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FanoPlane
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem tri_eq_hS (x y z : M.F) : tri p x y z = hS p (N3 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (N3 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, N3]
  rw [tri, hS, nodes]
  refine hInf_congr p _ _ _ _ fun v hv => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hv)
  rw [N3_injective.extend_apply]
  fin_cases i <;> simp [N3]

theorem nrm_hS_three (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    HCone.nrm (hS p (N3 K) ![x, y, z] s) = HCone.nrm (tri p x y z) := by
  rw [tri_eq_hS, hS_nrm hM p N3_injective _ s]

theorem smul_tri (W : LeveledPartitionPartyModel K) (g : GG) (x y z : W.M.F) : g • tri p x y z = tri p (g • x) (g • y) (g • z) := by
  rw [tri_eq_hS, tri_eq_hS, hS_smul p W g N3_injective]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem tri_zero : tri p (0 : M.F) 0 0 = 0 := by
  simp only [tri, ite_self, hInf_zero]

theorem tri_keep {n n' x y z : M.F} (hn : Fil.Opp n n') (hx : Fil.Keeps n n' x) (hy : Fil.Keeps n n' y)
    (hz : Fil.Keeps n n' z) (a b c : ℝ≥0) :
    tri p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = tri p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := hInf_keep p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [tri, tri]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem tri_pairs {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Fil.Opp x₁ y₁) (o₂ : Fil.Opp x₂ y₂) (o₃ : Fil.Opp x₃ y₃)
    (k₂₁ : Fil.Keeps x₂ y₂ x₁) (k₃₁ : Fil.Keeps x₃ y₃ x₁) (k₃₂ : Fil.Keeps x₃ y₃ x₂) :
    tri p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, Fil.Opp n n' → Fil.Keeps n n' 0 := fun h => h.keeps_iff_par.2 (par_zero _ _)
  have e₁ := tri_keep p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := tri_keep p o₂ k₂₁ (zero o₂) k₂₁ 0 1 1
  have e₃ := tri_keep p o₃ k₃₁ k₃₂ (o₃.keeps_box k₃₁ k₃₂) 1 1 0
  simp only [one_smul, HCone.zero_smul, box_zero, zero_box, tri_zero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem nrm_tri_pairs {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Fil.Opp x₁ y₁) (o₂ : Fil.Opp x₂ y₂) (o₃ : Fil.Opp x₃ y₃)
    (k₂₁ : Fil.Keeps x₂ y₂ x₁) (k₃₁ : Fil.Keeps x₃ y₃ x₁) (k₃₂ : Fil.Keeps x₃ y₃ x₂)
    (i₁₂ : HCone.ip x₁ x₂ = 0) (i₃₁ : HCone.ip x₃ x₁ = 0) (i₃₂ : HCone.ip x₃ x₂ = 0) :
    HCone.nrm (tri p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (HCone.nrm x₁ ^ 2 + HCone.nrm x₂ ^ 2 + HCone.nrm x₃ ^ 2) := by
  rw [tri_pairs p o₁ o₂ o₃ k₂₁ k₃₁ k₃₂, ← smul_box, ← smul_box, nrm_smul, mul_pow, nrm_box_sq, nrm_box_sq,
    HCone.coneInner_comm _ x₃, o₃.inner_box_left_of_keeps k₃₁ k₃₂, i₁₂, i₃₁, i₃₂]
  push_cast
  ring

end AbcFoundations.Heights.FanoPlane
