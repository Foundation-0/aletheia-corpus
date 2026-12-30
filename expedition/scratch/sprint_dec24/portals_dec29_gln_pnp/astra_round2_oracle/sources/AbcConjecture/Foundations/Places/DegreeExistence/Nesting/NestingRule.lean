module

public import AbcConjecture.Foundations.Places.DegreeExistence.Nesting.Basic

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Nest
open Arith
variable {A : Arith} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem act_fstProjMatrix_eq_fun (x : ι ⊕ κ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [act_apply, fstProjMatrix]

omit [Fintype ι] in
theorem act_inrMatrix_eq_elim (z : κ → A.M.W) : act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [act_apply, inrMatrix]

theorem inrMatrix_transpose_mul_self [DecidableEq κ] : (inrMatrix ι κ).transpose * inrMatrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inrMatrix, Matrix.one_apply, eq_comm]

theorem ker_fstProjMatrix (S : A.M.Sub (ι ⊕ κ)) : ker (fstProjMatrix ι κ) S = img (inrMatrix ι κ) (flat S) := by
  refine sub_ext fun x => ?_
  simp only [mem_inf, mem_comap, mem_bot, mem_map, act_fstProjMatrix_eq_fun, act_inrMatrix_eq_elim]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem img_inrMatrix_injective {T T' : A.M.Sub κ} (h : img (inrMatrix ι κ) T = img (inrMatrix ι κ) T') : T = T' := by
  classical
  have := congrArg (img (inrMatrix ι κ).transpose) h
  rwa [img_img, img_img, inrMatrix_transpose_mul_self, img, img, intCastMatrix_rat_one, map_one, map_one] at this

theorem length_eq_sharp_add_flat (S : A.M.Sub (ι ⊕ κ)) : FiniteLengthSystem.lg S = FiniteLengthSystem.lg (sharp S) + FiniteLengthSystem.lg (flat S) := by
  classical
  have hs : intCastMatrix₂ ℚ (inrMatrix ι κ).transpose * intCastMatrix₂ ℚ (inrMatrix ι κ) = 1 := by
    rw [← intCastMatrix_rat_mul, inrMatrix_transpose_mul_self, intCastMatrix_rat_one]
  rw [FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) S, ← length_map_of_split hs (flat S)]
  exact congrArg (_ + FiniteLengthSystem.lg ·) (ker_fstProjMatrix S)

theorem ker_img (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    ker s (img t S) = img t (ker (s * t) S) := by
  refine sub_ext fun z => ?_
  simp only [mem_inf, mem_comap, mem_bot, mem_map, intCastMatrix_rat_mul, act_mul]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section OffWaiting
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : fstProjMatrix ι κ' * p = fstProjMatrix ι κ) (h₂ : p * inrMatrix ι κ = inrMatrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem sharp_img : sharp (img p S) = sharp S := by
  rw [sharp, ← img, img_img, h₁]

include h₂

theorem flat_img : flat (img p S) = img q (flat S) := by
  apply img_inrMatrix_injective (ι := ι)
  rw [← ker_fstProjMatrix, ker_img, h₁, ker_fstProjMatrix, img_img, img_img, h₂]

theorem length_sub_length_img_eq_flat :
    FiniteLengthSystem.lg S - FiniteLengthSystem.lg (img p S) = FiniteLengthSystem.lg (flat S) - FiniteLengthSystem.lg (img q (flat S)) := by
  rw [length_eq_sharp_add_flat S, length_eq_sharp_add_flat (img p S), sharp_img h₁, flat_img h₁ h₂]
  ring

theorem tauAtE_wait (ℓ : Nat.Primes) :
    A.tauAtE ℓ (fstProjMatrix ι κ) S + A.tauAtE ℓ q (flat S) ≤ A.tauAtE ℓ (fstProjMatrix ι κ') (img p S) + A.tauAtE ℓ p S := by
  classical
  rw [← tauAtE_mul, h₁, ker_fstProjMatrix, ker_fstProjMatrix, flat_img h₁ h₂, bar_img_split ℓ inrMatrix_transpose_mul_self,
    bar_img_split ℓ inrMatrix_transpose_mul_self, map_map, h₂, ← map_map]
  exact add_le_add_right (rel_le_rel_map _ inrMatrix_transpose_mul_self _ _) _

theorem eTotalTorsion_fstProj_add_flat_le :
    A.eTotalTorsion (fstProjMatrix ι κ) S + A.eTotalTorsion q (flat S) ≤ A.eTotalTorsion (fstProjMatrix ι κ') (img p S) + A.eTotalTorsion p S :=
  eTotalTorsion_add_le (tauAtE_wait h₁ h₂ S)

end OffWaiting

def waitEquiv (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem fstProjMatrix_mul_stepMat (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    fstProjMatrix ι κ' * stepMat (waitEquiv ι e) (Sum.elim 0 v) = fstProjMatrix ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, fstProjMatrix, stepMat, waitEquiv, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, fstProjMatrix, stepMat, waitEquiv]

theorem stepMat_mul_inrMatrix (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    stepMat (waitEquiv ι e) (Sum.elim 0 v) * inrMatrix ι κ = inrMatrix ι κ' * stepMat e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, inrMatrix, stepMat, waitEquiv]

theorem nest {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.Closes κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.Closes ι (sharp S) a c X y) :
    ∃ X'', X' + A.eTotalTorsion (fstProjMatrix ι κ) S + X ≤ X'' ∧
      A.Closes (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : fstProjMatrix ι κ = bijectionMatrix ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [fstProjMatrix, bijectionMatrix, hi]
      · exact isEmptyElim k
    obtain ⟨h0, hrun⟩ := closes_of_renaming (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hrun using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' hv _ ih =>
    subst hT
    have h₁ := fstProjMatrix_mul_stepMat (ι := ι) e v
    have h₂ := stepMat_mul_inrMatrix (ι := ι) e v
    obtain ⟨X₁, hX, hrun⟩ := ih (img (stepMat (waitEquiv ι e) (Sum.elim 0 v)) S) (flat_img h₁ h₂ S).symm
      (by rwa [sharp_img h₁])
    have hstep := Closes.step (waitEquiv ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact hv k hj)
      (by convert hrun using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.eTotalTorsion (stepMat (waitEquiv ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.eTotalTorsion (stepMat e v) (flat S) + X' + A.eTotalTorsion (fstProjMatrix ι κ) S + X
          = A.eTotalTorsion (fstProjMatrix ι κ) S + A.eTotalTorsion (stepMat e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (eTotalTorsion_fstProj_add_flat_le h₁ h₂ S) _
        _ = A.eTotalTorsion (stepMat (waitEquiv ι e) (Sum.elim 0 v)) S +
            (X' + A.eTotalTorsion (fstProjMatrix ι κ') (img (stepMat (waitEquiv ι e) (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [length_sub_length_img_eq_flat h₁ h₂] at hstep
      convert hstep using 1
      simp only [waitEquiv, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end Nest
end AbcFoundations
