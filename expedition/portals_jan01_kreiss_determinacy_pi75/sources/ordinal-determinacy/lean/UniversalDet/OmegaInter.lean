import UniversalDet.OmegaDiagonal

/-! Binary club intersections and unboundedness of traces. -/
namespace UniversalDet.Omega
noncomputable section
open ZFSet Order
variable {W C D S T : Z} {κ α : Ord}

def hits (C x y : Z) : Prop := ∃ z ∈ y, x ∈ z ∧ z ∈ C

def steps (κ : Ord) (C D : Z) := filterPairs (prod κ.toZFSet κ.toZFSet)
  fun x y => x ∈ y ∧ hits C x y ∧ hits D x y

theorem steps_mem (c : Club W κ C) (d : Club W κ D) (m : ModelsZF W) (b : Big W κ) :
    steps κ C D ∈ W := by
  let k := fun j : Fin 2 => some (some (some j))
  have code : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      v (some none) ∈ v none ∧ hits (v (k 0)) (v (some none)) (v none) ∧
        hits (v (k 1)) (v (some none)) (v none)) := by
    unfold hits
    firstOrder
  obtain ⟨p,hp⟩ := code
  have hv : InModel W ![C,D] := by intro i; fin_cases i; exact c.mem; exact d.mem
  have a := m.product b.card.1 b.card.1
  apply m.filter a _ _ hv p
  intro x hx y hy z hz
  exact hp W m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![C,D])))
    (((hv.cons (m.trans _ a hz)).cons hx).cons hy)

theorem steps_total (c : Club W κ C) (d : Club W κ D) :
    ∀ x ∈ κ.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ steps κ C D := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨i,hi,ai,u⟩ := c.unbounded a ha
  obtain ⟨j,hj,ij,v⟩ := d.unbounded i hi
  obtain ⟨k,hk,jk,_⟩ := c.unbounded j hj
  have y := Ordinal.toZFSet_mem_toZFSet_iff.mpr hk
  refine ⟨_,y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,y⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (ai.trans (ij.trans jk)),?_,?_⟩⟩
  · exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (ij.trans jk),
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ai,u⟩
  · exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr jk,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (ai.trans ij),v⟩

theorem Club.of_hits (c : Club W κ C) (lt : α < κ) (lim : IsSuccLimit α)
    (h : ∀ x ∈ α.toZFSet, ∃ y ∈ α.toZFSet, x ∈ y ∧ ∃ z ∈ α.toZFSet, hits C y z) :
    α.toZFSet ∈ C := by
  apply c.closed α lt lim
  intro β hβ
  obtain ⟨y,_,l,z,hz,t,ht,yt,u⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
  have tr := (isOrdinal_toZFSet α).isTransitive
  have e := tr _ hz ht
  obtain ⟨v,hv,rfl⟩ := Ordinal.mem_toZFSet_iff.mp e
  exact ⟨v,hv,Ordinal.toZFSet_mem_toZFSet_iff.mp ((isOrdinal_toZFSet v).isTransitive _ yt l),u⟩

theorem Club.meet (c : Club W κ C) (d : Club W κ D) (m : ModelsZFC W) (b : Big W κ)
    (lt : α < κ) :
    ∃ a < κ, α < a ∧ CofOmega W a ∧ a.toZFSet ∈ C ∧ a.toZFSet ∈ D := by
  obtain ⟨a,ha,l,w,h⟩ := walk m b (steps_mem c d m.1 b) (steps_total c d)
    (fun _ _ _ _ e => (pair_filterPairs.mp e).2.1) lt
  refine ⟨a,ha,l,w,c.of_hits ha w.1 ?_,d.of_hits ha w.1 ?_⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,xy,k⟩ := h x hx
    exact ⟨y,hy,xy,z,hz,(pair_filterPairs.mp k).2.2.1⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,xy,k⟩ := h x hx
    exact ⟨y,hy,xy,z,hz,(pair_filterPairs.mp k).2.2.2⟩

theorem Club.inter (c : Club W κ C) (d : Club W κ D) (m : ModelsZFC W) (b : Big W κ) :
    Club W κ (C ∩ D) := by
  refine ⟨m.1.intersection c.mem d.mem,fun _ e => c.sub (mem_inter.mp e).1,?_,?_⟩
  · intro β hβ
    obtain ⟨a,ha,l,_,u,v⟩ := c.meet d m b hβ
    exact ⟨a,ha,l,mem_inter.mpr ⟨u,v⟩⟩
  intro a ha lim h
  refine mem_inter.mpr ⟨c.closed a ha lim ?_,d.closed a ha lim ?_⟩
  · intro β hβ
    obtain ⟨j,hj,l,e⟩ := h β hβ
    exact ⟨j,hj,l,(mem_inter.mp e).1⟩
  · intro β hβ
    obtain ⟨j,hj,l,e⟩ := h β hβ
    exact ⟨j,hj,l,(mem_inter.mp e).2⟩

theorem Trace.inter (s : Trace W κ S) (t : Trace W κ T) (m : ModelsZFC W) (b : Big W κ) :
    Trace W κ (S ∩ T) := by
  obtain ⟨C,c,r⟩ := s
  obtain ⟨D,d,k⟩ := t
  refine ⟨_,c.inter d m b,?_⟩
  intro a ha e w
  exact mem_inter.mpr ⟨r a ha (mem_inter.mp e).1 w,k a ha (mem_inter.mp e).2 w⟩

theorem Trace.unbounded (s : Trace W κ S) (m : ModelsZFC W) (b : Big W κ) (lt : α < κ) :
    ∃ a < κ, α < a ∧ CofOmega W a ∧ a.toZFSet ∈ S := by
  obtain ⟨C,c,r⟩ := s
  obtain ⟨a,ha,l,w,u,_⟩ := c.meet c m b lt
  exact ⟨a,ha,l,w,r a ha u w⟩

end
end UniversalDet.Omega
