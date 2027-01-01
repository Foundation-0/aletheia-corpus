import ExteriorHigh.FlowRead
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {g : ℕ → Z}

/-- A ranking condition using only sets and finite parameters which will be transported. -/
def Ranking (M O K B u F : Z) :=
  ∀ p ∈ B, ∀ a ∈ M, pair p a ∈ F →
    Listing.OrdinalTest a ∧ ∀ q ∈ B, allowed M ![O,K,u] p q → ∃ b ∈ a, pair q b ∈ F

set_option maxHeartbeats 800000 in
theorem ranking_code : Expressible (fun M (v : Fin 5 → Z) =>
    Ranking M (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Ranking
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.conj (by unfold Listing.OrdinalTest; firstOrder)
  apply Expressible.boundedAll
  apply Expressible.impl
  · unfold allowed Succ
    firstOrder
  firstOrder

theorem restrict_rank (sub : Q ⊆ M) {o : Z}
    (c : Section.Certificate M (Positions M K)
      (Tower.relation allowed M ![omegaZ,K,seqZ g] (Positions M K) (Positions M K)) o F) :
    Ranking Q omegaZ K (Positions M K) (seqZ g) F := by
  intro p hp a ha e
  obtain ⟨v,h⟩ := c.2 p hp a (sub ha) e
  refine ⟨v,?_⟩
  rintro b hb ⟨i,u,j,l,s,d,r,t,y,hy,k,n⟩
  exact h b hb (relation_iff.mpr ⟨hp,hb,i,u,j,l,s,d,r,t,y,sub hy,k,n⟩)

theorem map_ranking (m : ModelsZF M) (q : ModelsZF Q)
    (j : Z → Z) (e : Elementary (fun _ => False) M Q j)
    (k : K ∈ M) (b : B ∈ M) (u : U ∈ M) (f : F ∈ M)
    (r : Ranking M omegaZ K B U F) :
    Ranking Q omegaZ (j K) (j B) (j U) (j F) := by
  have z : Ranking Q (j omegaZ) (j K) (j B) (j U) (j F) :=
    (ranking_code.transfer e m.trans q.trans ![omegaZ,K,B,U,F] (by
      intro i; fin_cases i
      exact m.omega_mem; exact k; exact b; exact u; exact f)).mp r
  rwa [Copy.omega e m q.trans] at z

end
end UniversalDet.ExteriorHigh.Flow
