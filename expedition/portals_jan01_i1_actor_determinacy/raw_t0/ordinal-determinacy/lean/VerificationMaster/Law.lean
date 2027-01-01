import VerificationMaster.Read

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

namespace Code
theorem stable_iff (m : ModelsZF M) (d : D ∈ M) (u : Sieve.probe (Sieve.inside M) D Y F) :
    Stable M omegaZ D Y F ↔ Sieve.stable (Sieve.inside M) D Y F := by
  constructor
  · intro k
    refine ⟨u,fun H h c => k H h ?_⟩
    exact fun _ l v => c _ ((step_iff m d l h).mp v)
  intro p H h c
  exact p.2 H h fun _ v => c _ (internal v.1.choose_spec)
    ((step_iff m d (internal v.1.choose_spec) h).mpr v)

theorem law_iff (m : ModelsZF M) (d : δ.toZFSet ∈ M) :
    Law M omegaZ δ.toZFSet Y A ↔ Decision M δ.toZFSet Y A := by
  constructor
  · intro h F I p t
    obtain ⟨f,v,rfl,rfl⟩ := parse m d p
    obtain ⟨x,_,rfl,c⟩ := h _ v.1 _ v.2 ((on_iff m d v.2 v.1).mpr p)
      ((stable_iff m d ⟨_,p⟩).mpr t)
    exact (either (f := f) m).mpr (c.imp (GHCode.chosen_iff true m v.1).mp
      (GHCode.chosen_iff false m v.1).mp)
  intro h F u I i p t
  have q := (on_iff m d i u).mp p
  have k := h _ _ q ((stable_iff m d ⟨_,q⟩).mp t)
  obtain ⟨f,v,rfl,rfl⟩ := parse m d q
  exact ⟨_,m.ordered f.inside u,rfl,((either (f := f) m).mp k).imp
    (GHCode.chosen_iff true m v.1).mpr (GHCode.chosen_iff false m v.1).mpr⟩
end Code

end
end VerificationMaster.GH
