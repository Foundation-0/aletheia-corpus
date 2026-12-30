import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (IVar Off mvF)
open AbcNumberFields.E.Scale (app)

namespace StdRepExtendsToFamily

private theorem off_restrict {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → IVar) (p : ℝ) :
    Off (mvF 1 (Z ∘ Prod.map f id)) (app (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, mvF 1 (Z ∘ Prod.map f id) x ω ≠ app (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [mvF, app, JetTheory.varMove_eq_iff_mem_stabilizer.mpr (one_mem _)]
    rfl
  simp only [Off, Nat.cast_zero, zero_mul]
  exact (JetTheory.FiniteVariables.prob_eq_zero_of_forall_not h).le

end StdRepExtendsToFamily

theorem rpExtOf : StdRepExtensionOf := by
  intro pairCountingLawsOf exactPointLawsOf standardRepLaws₂ rowFacts A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hZ hf hint hab
    hzero hrep
  have hrows := (rowFacts K).1 σ
  have hsub : K.IsStandardRep Z (K.rows σ ∘ f) b y e i c := by
    have h := (standardRepLaws₂ K hK (Z ∘ Prod.map f id) (K.rows τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.rows σ ∘ f) 1 b y e i 0 c (fun _ => hZ _) (StdRepExtendsToFamily.off_restrict f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (pairCountingLawsOf K.S).mono hsub.2 le_rfl fun P hP hRep => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((exactPointLawsOf K.S P (K.rows σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hzero).2]
  exact hRep.2 E hE

end AbcNumberFields.DegreeFree.Layer.Bounded
