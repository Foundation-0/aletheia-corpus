import UniversalDet.CompanionInverse
import UniversalDet.ClubAgreement

/-!
# Invariance of the continuous reduction relation

The two outer models agree on the existence of a continuous reduction
for the same pair of old payoffs. The maps witnessing existence in the
two models need not be the same. The comparison game is in D.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet ClubGame
variable {D K W X Y A B : Z}

theorem wadge_challenge (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W)
    (hx : X ∈ D) (nx : X.Nonempty) (hy : Y ∈ D) :
    Wadge W X Y A B ↔ Wins W (prod X (packets D Y)) (challenge D X Y (packets D Y) A B) .second := by
  rw [wadge_iff m d sub hx nx hy]
  have hh := packets_in d hy
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,fun z hz e k => (challenge_at d sub old hx hy hh hz).mp k (h z hz e)⟩
  rintro ⟨t,ht,h⟩
  exact ⟨t,ht,fun z hz e => Classical.byContradiction fun k =>
    h z hz e ((challenge_at d sub old hx hy hh hz).mpr k)⟩

def SameWadge (D K W : Z) :=
  ∀ X ∈ D, X.Nonempty → ∀ Y ∈ D, ∀ A ∈ D, ∀ B ∈ D,
    Wadge K X Y A B ↔ Wadge W X Y A B

theorem same_wadge (d : ModelsZF D) (k : ModelsZF K) (le : D ⊆ K) (o : OldPlays D K)
    (m : ModelsZF W) (sub : D ⊆ W) (old : OldPlays D W) (s : Sides D K W) :
    SameWadge D K W := by
  intro X hx nx Y hy A ha B hb
  rw [wadge_challenge k d le o hx nx hy,wadge_challenge m d sub old hx nx hy]
  have hh := packets_in d hy
  have t := d.product hx hh
  obtain ⟨x,hu⟩ := nx
  obtain ⟨i,p,q⟩ := s _ t ⟨_,(move ⟨x,hu⟩ (pass d Y)).property⟩ _
    (challenge_payoff d hx hy hh ha hb)
  cases i
  · exact iff_of_false (exclusive k (le t) p) (exclusive m (sub t) q)
  exact iff_of_true p q

end
end UniversalDet.Companion
