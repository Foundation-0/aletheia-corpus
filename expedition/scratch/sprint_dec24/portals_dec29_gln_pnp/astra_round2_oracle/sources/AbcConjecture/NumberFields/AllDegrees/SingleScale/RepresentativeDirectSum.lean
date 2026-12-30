import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights UniformInequality
open AbcNumberFields.E (IVar Off mvF)

namespace RepBlock

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem off_self {τ : Type} (Z : τ → IVar) : Off Z Z 0 := by
  simp [Off, JetTheory.pr]

theorem pulls_inl [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    Pulls (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (blockRows w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [form, Fintype.sum_sum_type, blockRows]

theorem pulls_inr [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    Pulls (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (blockRows w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [form, Fintype.sum_sum_type, blockRows]

theorem frameAt_blockRows {A : Host} (P : A.FieldPair) (w : σ → 𝒜 → A.O) (w' : σ' → 𝒜' → A.O)
    (hw : FrameAt P w) (hw' : FrameAt P w') : FrameAt P (blockRows w w') := by
  unfold FrameAt IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (JetTheory.Kb (P.1 : ℕ))
    (JetTheory.Kb (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, blockRows]

end RepBlock

theorem repBlockOf : RepBlockOf := by
  intro exactPointLawsOf representativeMoveLawsOf A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hZ hZ' h
    h' ht
  have hF := RepBlock.frameAt_blockRows P w w' h.1 h'.1
  have mv1 : ∀ {τ : Type} [Fintype τ] (X : τ → IVar), mvF 1 X = X :=
    fun X => funext fun _ => JetTheory.FreshCopies.variableMap_one _
  have hl : S.RepAt P (Sum.elim Z Z') (blockRows w w' ∘ Sum.inl) a y e p := by
    have := (representativeMoveLawsOf S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hZ
      (by rw [mv1]; exact RepBlock.off_self Z) (RepBlock.pulls_inl w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.RepAt P (Sum.elim Z Z') (blockRows w w' ∘ Sum.inr) a' y' e' p := by
    have := (representativeMoveLawsOf S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [mv1]; exact RepBlock.off_self Z') (RepBlock.pulls_inr w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.RepAt P (Sum.elim Z Z') (blockRows w w') (blockWeights a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((exactPointLawsOf S P (blockRows w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.RepAt P (Sum.elim Z Z') (blockRows w w') (blockWeights (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((exactPointLawsOf S P (blockRows w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (representativeMoveLawsOf S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : blockWeights a (0 : σ' × Fin n → ℝ≥0) + blockWeights 0 a' = blockWeights a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [blockWeights]
  rwa [hw] at hsum

end AbcNumberFields.DegreeFree.Layer
