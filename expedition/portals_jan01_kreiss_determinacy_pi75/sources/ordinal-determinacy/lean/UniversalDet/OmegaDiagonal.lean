import UniversalDet.OmegaBounds

/-!
# Diagonal intersections

At a limit of an internal increasing walk, every club indexed
strictly below that limit was hit cofinally often. The same argument
works for every limit point of the diagonal intersection.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet
variable {W I F G : Z} {κ α : Ord}

def diagonal (W : Z) (κ : Ord) (I F : Z) : Z :=
  κ.toZFSet.sep fun x => ∀ i ∈ x, i ∈ I → ∀ S ∈ W, pair i S ∈ F → x ∈ S

theorem diagonal_mem (m : ModelsZF W) (b : Big W κ) (hi : I ∈ W) (hf : F ∈ W) :
    diagonal W κ I F ∈ W := by
  have h : Expressible (fun M (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v none, i ∈ v (some 0) → ∀ S ∈ M, pair i S ∈ v (some 1) → v none ∈ S) := by
    firstOrder
  exact h.sep m b.card.1 ![I,F] (by intro j; fin_cases j; exact hi; exact hf)

theorem Clubs.unbounded (c : Clubs W κ I G) (m : ModelsZFC W) (b : Big W κ)
    (lt : α < κ) :
    ∃ a < κ, α < a ∧ CofOmega W a ∧ a.toZFSet ∈ diagonal W κ I G := by
  obtain ⟨a,ha,l,w,h⟩ := walk m b (c.jumps_mem m.1 b) (c.jump m b)
    (fun _ _ _ _ e => (pair_filterPairs.mp e).2.1) lt
  refine ⟨a,ha,l,w,mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,?_⟩⟩
  intro i ia hi C _ e
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ia
  apply (c.club _ hi C e).closed a ha w.1
  intro β hβ
  obtain ⟨y,hy,z,hz,xy,k⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt hβ hj))
  obtain ⟨u,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  have jump := (pair_filterPairs.mp k).2
  have zu := Ordinal.toZFSet_mem_toZFSet_iff.mp xy
  have ji := (le_max_right β j).trans_lt zu
  obtain ⟨t,ht,r⟩ := jump.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ji)
  obtain ⟨D,_,p,yt,tD⟩ := r hi
  obtain rfl := (c.fn.2 _ hi).unique p e
  obtain ⟨v,hv,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((isOrdinal_toZFSet a).isTransitive _ hz ht)
  exact ⟨v,hv,((le_max_left β j).trans_lt zu).trans (Ordinal.toZFSet_mem_toZFSet_iff.mp yt),tD⟩

theorem Clubs.diagonal (c : Clubs W κ I G) (m : ModelsZFC W) (b : Big W κ) :
    Club W κ (Omega.diagonal W κ I G) := by
  refine ⟨diagonal_mem m.1 b c.index c.mem,sep_subset,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,l,_,d⟩ := c.unbounded m b hx
    exact ⟨a,ha,l,d⟩
  intro a ha lim high
  refine mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,?_⟩
  intro i ia hi C hc p
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ia
  apply (c.club _ hi C p).closed a ha lim
  intro β hβ
  obtain ⟨x,hx,k,e⟩ := high _ (max_lt hβ hj)
  exact ⟨x,hx,(le_max_left β j).trans_lt k,(mem_sep.mp e).2 _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right β j).trans_lt k)) hi C hc p⟩

theorem Family.diagonal (f : Family W κ I F) (m : ModelsZFC W) (b : Big W κ) :
    Trace W κ (Omega.diagonal W κ I F) := by
  obtain ⟨G,c,r⟩ := f.refine m b
  refine ⟨_,c.diagonal m b,?_⟩
  intro a ha e w
  refine mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,?_⟩
  intro i ia hi S _ p
  obtain ⟨C,q,_⟩ := c.fn.2 _ hi
  have ca := (mem_sep.mp e).2 i ia hi C (c.club _ hi _ q).mem q
  exact r _ hi C q S p _ ha ca w

end
end UniversalDet.Omega
