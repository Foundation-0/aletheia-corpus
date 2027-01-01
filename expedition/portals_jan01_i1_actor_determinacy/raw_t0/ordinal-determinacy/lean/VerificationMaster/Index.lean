import VerificationMaster.Filter

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}

def Fits (M D H : Z) := ∃ b ∈ D, Sieve.embeds (Sieve.inside M) H b

theorem subfits (m : ModelsZF M) (k : Fits M D X) (h : H ∈ M) (s : H ⊆ X) :
    Fits M D H := by
  obtain ⟨b,t,f,r,u⟩ := k
  obtain ⟨g,e⟩ := maps_iff.mp r
  have a : f ∈ M := g
  refine ⟨b,t,graphOn H (ev f),maps_iff.mpr
    ⟨graph_mem m h (by model),graph_fn fun _ i => value e (s i)⟩,?_⟩
  intro i j y p q
  obtain ⟨l,rfl⟩ := pair_graphOn.mp (at_iff.mp p)
  obtain ⟨k,v⟩ := pair_graphOn.mp (at_iff.mp q)
  exact u _ _ _ (at_iff.mpr (Boundary.entry e (s l)))
    (at_iff.mpr (v.symm ▸ Boundary.entry e (s k)))

theorem index (m : ModelsZFC M) (hw : W ∈ M)
    (hd : δ.toZFSet ∈ M) :
    ∃ l : Ord, δ ≤ l ∧ l.toZFSet ∈ M ∧ ∃ F ∈ M,
      IsFunc W l.toZFSet F ∧ Sieve.inj F := by
  obtain ⟨a,h,o,e,he⟩ := Listing.wellorder m.1 m.2 hw
  let F := filterPairs (prod W a) fun x y => pair y x ∈ letterZ e
  have m' := m.1
  have hf : F ∈ M := by
    have code : Forcing.Definable (α := Fin 1) (fun _ v x y => pair y x ∈ v 0) := by
      intro β v x y
      firstOrder
    exact internal_pairs m' (m'.product hw h) (@code) (v := fun _ => letterZ e) (fun _ => he)
  obtain ⟨⟨fn,onto⟩,_,u⟩ := Bounds.bijection e
  have b : IsFunc W a F := by
    refine ⟨sep_subset,?_⟩
    intro x t
    obtain ⟨y,l,q⟩ := onto x t
    refine ⟨y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,l⟩,q⟩,?_⟩
    intro z k
    obtain ⟨f,g⟩ := pair_filterPairs.mp k
    exact u z (pair_mem_prod.mp f).2 y l x t g q
  have j : Sieve.inj F := by
    intro i j x p q
    exact (isFunc_iff.mp fn).2.1 (pair_filterPairs.mp (at_iff.mp p)).2 (pair_filterPairs.mp (at_iff.mp q)).2
  rcases le_total δ a.rank with k|k
  · refine ⟨a.rank,k,?_,F,hf,?_,j⟩ <;> rwa [o.toZFSet_rank_eq]
  refine ⟨δ,le_rfl,hd,F,hf,⟨?_,b.2⟩,j⟩
  intro t z
  obtain ⟨x,tx,y,ty,rfl⟩ := mem_prod.mp (b.1 z)
  rw [←o.toZFSet_rank_eq] at ty
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ty
  exact pair_mem_prod.mpr ⟨tx,Ordinal.toZFSet_mem_toZFSet_iff.mpr (hi.trans_le k)⟩

def project (W F s : Z) := W.sep fun x => ev F x ∈ s

theorem projected (m : ModelsZF M) (hw : W ∈ M) (hf : F ∈ M)
    (hs : S ∈ M) (e : IsFunc W J F) (u : Sieve.inj F) (k : Fits M D S) :
    Fits M D (project W F S) := by
  obtain ⟨b,t,f,h,g⟩ := k
  obtain ⟨l,q⟩ := maps_iff.mp h
  have hf' : f ∈ M := l
  have w : project W F S ∈ M := Rel.sep m hw (by model)
  refine ⟨b,t,graphOn (project W F S) (fun x => ev f (ev F x)),maps_iff.mpr
    ⟨graph_mem m w (by model),graph_fn fun _ i => value q (mem_sep.mp i).2⟩,?_⟩
  intro i j y p r
  obtain ⟨a,rfl⟩ := pair_graphOn.mp (at_iff.mp p)
  obtain ⟨c,v⟩ := pair_graphOn.mp (at_iff.mp r)
  have eq := g _ _ _ (at_iff.mpr (Boundary.entry q (mem_sep.mp a).2))
    (at_iff.mpr (v.symm ▸ Boundary.entry q (mem_sep.mp c).2))
  exact u _ _ _ (at_iff.mpr (Boundary.entry e (mem_sep.mp a).1))
    (at_iff.mpr (eq.symm ▸ Boundary.entry e (mem_sep.mp c).1))

end
end VerificationMaster.SC
