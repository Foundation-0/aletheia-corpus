import VerificationMaster.Full
import Expanded.Strict.Blocks

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


theorem invert (m : ModelsZF M) (i : I ∈ M) (x : X ∈ M)
    (hf : F ∈ M) (o : Onto I X F) (u : Bounds.Injects I X F) :
    Sieve.equalSize (Sieve.inside M) X I := by
  let g := filterPairs (prod X I) fun y z => pair z y ∈ F
  have h : g ∈ M := by
    have code : Forcing.Definable (α := Fin 1) (fun _ v x y => pair y x ∈ v 0) := by
      intro β v x y
      firstOrder
    exact internal_pairs m (m.product x i) (@code) (v := fun _ => F) (fun _ => hf)
  refine ⟨g,maps_iff.mpr ⟨h,sep_subset,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,k⟩ := o.2 y hy
    refine ⟨z,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hy,hz⟩,k⟩,?_⟩
    intro b r
    obtain ⟨t,p⟩ := pair_filterPairs.mp r
    exact u.2 b (pair_mem_prod.mp t).2 z hz y hy p k
  · intro a b y p q
    exact (UniversalDet.isFunc_iff.mp o.1).2.1 (pair_filterPairs.mp (at_iff.mp p)).2
      (pair_filterPairs.mp (at_iff.mp q)).2
  intro z hz
  obtain ⟨y,hy,k⟩ := u.1 z hz
  exact ⟨y,at_iff.mpr (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hy,hz⟩,k⟩)⟩

theorem noclip (m : ModelsZF M) (c : Sieve.cardinal (Sieve.inside M) δ.toZFSet) :
    ¬ Fits M δ.toZFSet δ.toZFSet := by
  rintro ⟨b,t,f,g,u⟩
  obtain ⟨l,q⟩ := maps_iff.mp g
  have i : δ.toZFSet ∈ M := c.1.1
  have h := m.trans _ i t
  obtain ⟨F,hf,o,j⟩ := Expanded.Blocks.absorb m i h
    ((isOrdinal_toZFSet _).isTransitive _ t) l q
    ⟨(UniversalDet.isFunc_iff.mp q).2.2,fun _ _ _ _ _ _ p r => u _ _ _ (at_iff.mpr p) (at_iff.mpr r)⟩
  exact c.2 b t (invert m i h hf o j)

theorem cardinal (m : ModelsZFC M) (c : Sieve.cardinal (Sieve.inside M) δ.toZFSet) :
    CardinalIn M δ := by
  have hd : δ.toZFSet ∈ M := c.1.1
  refine ⟨hd,?_⟩
  rintro β t ⟨f,hf,q,u⟩
  have ht := Ordinal.toZFSet_mem_toZFSet_iff.mpr t
  have hb := m.1.trans _ hd ht
  obtain ⟨g,hg,b⟩ := section_exists m.1 m.2 hd hb hf ⟨q,u⟩
  refine noclip m.1 c ⟨_,ht,letterZ g,maps_iff.mpr ⟨hg,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨a.property,(g a).property⟩
  · intro i hi
    exact ⟨_,(letterZ_at g ⟨i,hi⟩ _).mpr rfl,fun y hy => ((letterZ_at g ⟨i,hi⟩ y).mp hy).symm⟩
  intro i j y p r
  obtain ⟨a,ha⟩ := mem_range.mp (at_iff.mp p)
  obtain ⟨d,hd⟩ := mem_range.mp (at_iff.mp r)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp ha
  obtain ⟨rfl,e⟩ := pair_inj.mp hd
  exact (UniversalDet.isFunc_iff.mp q).2.1 (b a) (e ▸ b d)

theorem uncountable (m : ModelsZF M) (c : Sieve.uncountable (Sieve.inside M) δ.toZFSet) :
    Ordinal.omega0 < δ := by
  have hd : δ.toZFSet ∈ M := c.1.1.1
  by_contra! h
  refine c.2 ⟨hd,omegaZ,omega_iff.mpr ⟨m.omega_mem,rfl⟩,graphOn δ.toZFSet id,
    maps_iff.mpr ⟨graph_mem m hd (by unfold id; model),graph_fn ?_⟩,?_⟩
  · intro i hi
    obtain ⟨a,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (t.trans_le h)
  intro i j z p q
  exact (pair_graphOn.mp (at_iff.mp p)).2.symm.trans (pair_graphOn.mp (at_iff.mp q)).2

theorem smaller (m : ModelsZF M) (c : Sieve.cardinal (Sieve.inside M) δ.toZFSet)
    (s : Fits M δ.toZFSet D) (t : D.IsTransitive) (h : κ.toZFSet ∈ D) :
    κ < δ := by
  by_contra! a
  refine noclip m c (subfits m s c.1.1 ?_)
  intro z k
  obtain ⟨l,i,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  exact t _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr (i.trans_le a))

end
end VerificationMaster.SC
