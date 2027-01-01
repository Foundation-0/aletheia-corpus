import VerificationMaster.Constant

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

open GHCode

theorem constants (b : Board M Y δ M) (d : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower) :
    ∃ H ∈ M, ∀ f : Probe M Y δ, f.Visible M → (f.graph ∈ H ↔ b.Constant f) := by
  have m := b.ground
  obtain ⟨B,hb,space⟩ := make_space m d b.bound
  obtain ⟨R,hr,t⟩ := make_edges m b.bound hb
  have code : Expressible (fun W (v : Option (Fin 5) → Z) =>
      ∃ p ∈ v (some 2), ∃ x ∈ W, p = pair x (v none) ∧
        Least W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) p) := by
    apply Expressible.bounded
    apply Expressible.bound
    apply Expressible.conj
    · firstOrder
    apply least_code
  have hv : InModel M ![omegaZ,Y,B,R,(∅ : Z)] := by
    intro i; fin_cases i; exact m.omega_mem; exact b.bound; exact hb; exact hr; exact m.empty
  refine ⟨_,code.sep m (m.union _ (m.union _ hb)) _ hv,?_⟩
  intro f h
  constructor
  · intro q
    obtain ⟨p,l,x,_,v,r⟩ := (mem_sep.mp q).2
    obtain ⟨g,hg,rfl⟩ := (space.mem m hb).mp l
    obtain rfl := same m (pair_inj.mp (show pair g.support g.graph = pair x f.graph from v)).2
    exact (least_iff b hb space hr t d reps h).mp r
  intro a
  have v := visible m hb space h
  refine mem_sep.mpr ⟨?_,_,v,_,f.inside,rfl,(least_iff b hb space hr t d reps h).mpr a⟩
  exact mem_sUnion.mpr ⟨({f.support,f.graph} : Z),
    mem_sUnion.mpr ⟨_,v,by simp [label,pair]⟩,by simp⟩

end
end VerificationMaster.GH
