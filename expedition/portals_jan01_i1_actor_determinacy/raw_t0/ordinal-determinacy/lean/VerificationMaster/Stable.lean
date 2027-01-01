import VerificationMaster.Constants

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

variable (b : Board M Y δ M) (d : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
include b d reps

/-- Taking a possible smaller value at a minimum score contradicts
the forced strict comparison demanded of an already constant witness. -/
theorem closed (c : ∀ f : Probe M Y δ, f.Visible M → (f.graph ∈ H ↔ b.Constant f))
    (p : Sieve.constantStep (Sieve.inside M) δ.toZFSet Y H F) : F ∈ H := by
  obtain ⟨⟨I,a⟩,step⟩ := p
  obtain ⟨f,hf,rfl,_⟩ := parse b.ground d a
  apply (c f hf.1).mpr
  obtain ⟨k,bottom⟩ := b.minimum f
  have q (i) : (b.score f k).toZFSet ∈ (b.tower.images i).map Y := by
    let j := b.tower.images i
    have o := Iteration.maps_ordinal j.elem b.ground.trans j.trans b.bound b.ordinal
    rcases (bottom i).eq_or_lt with y|y
    · rw [y]; exact b.score_lt hf.1 i
    exact o.isTransitive _ (b.score_lt hf.1 i) (Ordinal.toZFSet_mem_toZFSet_iff.mpr y)
  obtain ⟨g,hg,a⟩ := represent b d reps (b.score_old hf.1 k) q
  refine ⟨_,fun i => le_antisymm ?_ (bottom i)⟩
  by_contra! w
  obtain ⟨y,r,⟨J,h⟩,l,m⟩ := step _ ⟨_,given b.ground hg⟩
    ((possible b d hg hf).mpr ⟨i,(a i).trans_lt w⟩)
  obtain ⟨t,z,rfl,_⟩ := parse b.ground d h
  obtain ⟨α,e⟩ := (c t z.1).mp r
  obtain ⟨j,s⟩ := (agree b d hg z).mp m
  have r' := (below b d z hf).mp l k
  exact r'.ne ((e k).trans ((e j).symm.trans (s.symm.trans (a j))))

theorem stable_iff (hf : Good f) :
    Sieve.stable (Sieve.inside M) δ.toZFSet Y f.graph ↔ b.Constant f := by
  refine ⟨?_,stable b d reps hf⟩
  intro v
  obtain ⟨H,h,c⟩ := constants b d reps
  exact (c f hf.1).mp (v.2 H h (fun _ a => closed b d reps c a))

end
end VerificationMaster.GH
