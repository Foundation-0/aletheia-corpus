import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits)

namespace ModelCancelFar

theorem eq_of_near {L : Type} [RkLat L] {x y : Fil L} (h : Near x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end ModelCancelFar

theorem modelCancelFar : ModelCancelFar := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk keeps h
  obtain ⟨o₁, opp₁, -, on₁, keeps₁⟩ := S.exists_opp_G (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, opp₂, -, on₂, -⟩ := S.exists_opp_G (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.zM (gam U) lam ι (ln (eA i : AA p m) j) = S.G (gam U) (m + 1) j (fm ι (eA i : AA p m)) :=
    fun j hj => (S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _)).trans (S.frameZeta_lineModule ok.pf isUnimodularVector_eA hj)
  have onG : ∀ j ≤ m + 1, JetTheory.LivesOn {nam p m ι i} (S.G (gam U) (m + 1) j (fm ι (eA i : AA p m))) := by
    intro j hj
    have := ((S.isNormalPoint_exactJet ok.pf hj).eqv.fix (unif_form_basis (ι := ι) (l := i))).on names_is_form_basis.ge
    simpa [JetTheory.Blk.LivesOnBlock, JetTheory.Blk.names] using this
  have top : S.zM (gam U) lam ι (sp (eA i : AA p m)) = S.G (gam U) (m + 1) (m + 1) (fm ι (eA i : AA p m)) :=
    (congrArg _ (line_top _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : Lvl W.M := ⟨_, o₁, opp₁⟩
  let n₂ : Lvl W.M := ⟨_, o₂, opp₂⟩
  obtain ⟨x₁, y₁⟩ := keeps n₁ (onG _ le_rfl) on₁
  obtain ⟨x₂, y₂⟩ := keeps n₂ (onG _ hk) on₂
  have base : Near (x ⊞₂ S.G (gam U) (m + 1) k (fm ι (eA i : AA p m)) ⊞₂ S.G (gam U) (m + 1) (m + 1) (fm ι (eA i)))
      (y ⊞₂ S.G (gam U) (m + 1) k (fm ι (eA i : AA p m)) ⊞₂ S.G (gam U) (m + 1) (m + 1) (fm ι (eA i))) 0 := by
    rw [h]
    exact Near.refl _ le_rfl
  have near₁ := Near.cancel opp₁ (opp₁.keeps_box x₁ (keeps₁ k hk)) (opp₁.keeps_box y₁ (keeps₁ k hk)) base
  exact ModelCancelFar.eq_of_near (near₁.cancel opp₂ x₂ y₂)

end AbcNumberFields.DegreeFree.Continued.Line
