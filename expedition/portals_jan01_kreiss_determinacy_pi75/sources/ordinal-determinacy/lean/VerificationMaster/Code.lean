import VerificationMaster.Bounded

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

namespace Code
variable {ι : Type}
def On (M w Y i F : Z) := ∃ P ∈ M, ClubCode.Space M w i P ∧ IsFunc P Y F
def Fun (M w d Y F : Z) := ∃ i ∈ d, On M w Y i F

def Related (r : Kind) (M w d Y F G : Z) :=
  ∃ i ∈ d, ∃ j ∈ d, ∃ l ∈ d, On M w Y i F ∧ On M w Y j G ∧
    (i = l ∨ i ∈ l) ∧ (j = l ∨ j ∈ l) ∧ ∃ C ∈ M, ClubCode.Club M w l C ∧
      ∀ s ∈ C, ∃ a ∈ M, ∃ b ∈ M, ∃ u ∈ Y, ∃ v ∈ Y,
        Restricts i s a ∧ Restricts j s b ∧ pair a u ∈ F ∧ pair b v ∈ G ∧ r.test u v

def Step (M w d Y H F : Z) := Fun M w d Y F ∧
  ∀ G ∈ M, Fun M w d Y G → ¬Related .ge M w d Y G F →
    ∃ T ∈ H, Fun M w d Y T ∧ Related .lt M w d Y T F ∧ ¬Related .diff M w d Y G T

def Stable (M w d Y F : Z) := ∀ H ∈ M, (∀ G ∈ M, Step M w d Y H G → G ∈ H) → F ∈ H

def Law (M w d Y A : Z) :=
  ∀ F ∈ M, ∀ i ∈ d, On M w Y i F → Stable M w d Y F →
    ∃ p ∈ M, p = pair i F ∧
      (GHCode.Chosen true M w Y p A ∨ GHCode.Chosen false M w Y p A)

theorem on_code (w y i f : ι) : Expressible (fun M v => On M (v w) (v y) (v i) (v f)) := by
  unfold On
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  firstOrder

theorem fun_code (w d y f : ι) :
    Expressible (fun M v => Fun M (v w) (v d) (v y) (v f)) := by
  unfold Fun
  apply Expressible.bounded
  apply on_code

set_option maxHeartbeats 1200000 in
theorem related_code (r : Kind) (w d y f g : ι) :
    Expressible (fun M v => Related r M (v w) (v d) (v y) (v f) (v g)) := by
  unfold Related
  iterate 3 apply Expressible.bounded
  apply Expressible.conj (on_code _ _ _ _)
  apply Expressible.conj (on_code _ _ _ _)
  iterate 2
    apply Expressible.conj
    · firstOrder
  apply Expressible.bound
  apply Expressible.conj (ClubCode.club_code _ _ _)
  cases r <;> unfold Restricts Kind.test <;> firstOrder

theorem step_code (w d y h f : ι) :
    Expressible (fun M v => Step M (v w) (v d) (v y) (v h) (v f)) := by
  unfold Step
  apply Expressible.conj (fun_code _ _ _ _)
  apply Expressible.univ
  apply Expressible.impl (fun_code _ _ _ _)
  apply Expressible.impl (Expressible.neg (related_code _ _ _ _ _ _))
  apply Expressible.bounded
  apply Expressible.conj (fun_code _ _ _ _)
  apply Expressible.conj (related_code _ _ _ _ _ _)
  exact Expressible.neg (related_code _ _ _ _ _ _)

theorem stable_code (w d y f : ι) :
    Expressible (fun M v => Stable M (v w) (v d) (v y) (v f)) := by
  unfold Stable
  apply Expressible.univ
  apply Expressible.impl
  · apply Expressible.univ
    apply Expressible.impl (step_code _ _ _ _ _)
    firstOrder
  firstOrder

theorem law_code (w d y a : ι) :
    Expressible (fun M v => Law M (v w) (v d) (v y) (v a)) := by
  unfold Law
  apply Expressible.univ
  apply Expressible.boundedAll
  apply Expressible.impl (on_code _ _ _ _)
  apply Expressible.impl (stable_code _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.disj
  · apply GHCode.chosen_code
  apply GHCode.chosen_code

end Code

end
end VerificationMaster.GH
