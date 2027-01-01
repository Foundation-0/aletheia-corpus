import VerificationMaster.Club

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

def Good (f : Probe M Y δ) := f.Visible M ∧ f.support ∈ δ.toZFSet

theorem singleton (m : ModelsZF M) (i : I ∈ M) (h : x ∈ I) :
    ({x} : Z) ∈ CountableIn M I := by
  have q := m.trans _ i h
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr
    (fun _ a => (mem_singleton.mp a).symm ▸ h),m.sing q⟩,.inr ?_⟩
  refine ⟨_,Boundary.graph_mem m m.omega_mem (q := fun _ => x) (by model),
    Boundary.graph_fn (fun _ _ => mem_singleton.mpr rfl),?_⟩
  intro y hy
  exact ⟨_,natZ_in_omega 0,pair_graphOn.mpr ⟨natZ_in_omega 0,mem_singleton.mp hy⟩⟩

theorem support_sub (m : ModelsZF M) (a : I ∈ M)
    (p : IsFunc (CountableIn M I) Y F) (q : IsFunc (CountableIn M J) Y F) : I ⊆ J := by
  intro x h
  obtain ⟨y,t,_⟩ := p.2 _ (singleton m a h)
  exact (countable_parts (pair_mem_prod.mp (q.1 t)).1).2 (mem_singleton.mpr rfl)

theorem support_eq (m : ModelsZF M) (p : f.graph = g.graph) :
    f.support = g.support := by
  have t := f.fn
  rw [p] at t
  exact ZFSet.ext fun _ => ⟨fun h => support_sub m f.inside t g.fn h,
    fun h => support_sub m g.inside g.fn t h⟩

theorem same (m : ModelsZF M) (p : f.graph = g.graph) : f = g := by
  have a := support_eq m p
  cases f; cases g; congr

theorem given (m : ModelsZF M) (h : Good f) :
    Sieve.testAt (Sieve.inside M) δ.toZFSet Y f.graph f.support :=
  ⟨h.2,_,(ct_iff m f.inside).mpr rfl,maps_iff.mpr ⟨h.1,f.fn⟩⟩

theorem parse (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (h : Sieve.testAt (Sieve.inside M) δ.toZFSet Y F I) :
    ∃ f : Probe M Y δ, Good f ∧ f.graph = F ∧ f.support = I := by
  obtain ⟨k,J,c,q⟩ := h
  have a := m.trans _ hd k
  obtain rfl := (ct_iff m a).mp c
  obtain ⟨w,t⟩ := maps_iff.mp q
  exact ⟨⟨_,_,a,(rank_lt_of_mem k).trans_eq (Ordinal.rank_toZFSet _),t⟩,⟨w,k⟩,rfl,rfl⟩

theorem common (a : Good f) (b : Good g) :
    ∃ I ∈ δ.toZFSet, Sieve.leOrd f.support I ∧ Sieve.leOrd g.support I := by
  rcases ((isOrdinal_toZFSet _).mem a.2).mem_trichotomous
    ((isOrdinal_toZFSet _).mem b.2) with p|p|p
  · exact ⟨_,b.2,.inr p,.inl rfl⟩
  · exact ⟨_,b.2,.inl p,.inl rfl⟩
  exact ⟨_,a.2,.inl rfl,.inr p⟩

end
end VerificationMaster.GH
