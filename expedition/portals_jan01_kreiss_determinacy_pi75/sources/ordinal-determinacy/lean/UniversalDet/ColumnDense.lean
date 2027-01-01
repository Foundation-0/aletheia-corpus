import UniversalDet.ColumnFill
import UniversalDet.ForcingZF

/-! Extending one column by one entry, and meeting the corresponding
dense set. All partial enumerations belong to the ground model. -/
namespace UniversalDet.Columns
open ZFSet Iteration Order Search.Code.Collapse Forcing
noncomputable section
variable {M p f x y z a b g : Z} {γ δ : Ord}

theorem adjoin_unique (u : UniqueValues f) (unused : x ∉ args f) :
    UniqueValues (insert (pair x y) f) := by
  intro i a b ha hb
  rcases mem_insert_iff.mp ha with h|h
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    rcases mem_insert_iff.mp hb with e|e
    · exact (pair_inj.mp e).2.symm
    · exact (unused ⟨_,e⟩).elim
  · rcases mem_insert_iff.mp hb with e|e
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact (unused ⟨_,h⟩).elim
    · exact u h e

theorem adjoin_small (m : ModelsZF M) (hk : γ.toZFSet ∈ M) (lim : IsSuccLimit γ)
    (hx : x ∈ M) (s : SmallDomain M γ (args p)) :
    SmallDomain M γ (args (insert (pair x y) p)) := by
  obtain ⟨α,hα,F,hF,u,c⟩ := s
  have hi := m.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα)
  have hu : UniqueValues (takeBelow α.toZFSet F) :=
    fun {_ _ _} r t => u (take_pair.mp r).1 (take_pair.mp t).1
  have unused : α.toZFSet ∉ args (takeBelow α.toZFSet F) := by
    rintro ⟨_,h⟩
    exact (lt_irrefl α) (Ordinal.toZFSet_mem_toZFSet_iff.mp (take_pair.mp h).2)
  refine ⟨α+1,lim.succ_lt hα,_,m.adjoin (m.ordered hi hx) (take_mem m hi hF),
    adjoin_unique hu unused,?_⟩
  rintro a ⟨b,hab⟩
  have hl := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ α)
  rcases mem_insert_iff.mp hab with e|e
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨_,hl,mem_insert _ _⟩
  · obtain ⟨j,hj,hja⟩ := c a ⟨b,e⟩
    exact ⟨j,(isOrdinal_toZFSet (α+1)).mem_trans hj hl,
      mem_insert_of_mem _ (take_pair.mpr ⟨hja,hj⟩)⟩

namespace Ground
variable (r : Ground M γ δ)
include r

theorem empty (pos : 0 < γ) : (∅ : Z) ∈ order M γ δ := by
  apply r.mem.mpr
  refine ⟨r.model.empty,?_,⟨0,pos,∅,r.model.empty,?_,?_⟩,?_⟩
  · exact fun {_ _ _} h => (notMem_empty _ h).elim
  · exact fun {_ _ _} h => (notMem_empty _ h).elim
  · rintro _ ⟨_,h⟩
    exact (notMem_empty _ h).elim
  · exact fun _ h => (notMem_empty _ h).elim

theorem add (lim : IsSuccLimit γ) (hp : Good M γ δ p)
    (ha : a ∈ γ.toZFSet) (hb : b ∈ δ.toZFSet) (hz : z ∈ M)
    (ad : Admissible omegaZ b z.rank.toZFSet) (unused : pair a b ∉ args p) :
    insert (pair (pair a b) z) p ∈ order M γ δ := by
  have hx := r.model.ordered (r.model.trans _ r.row ha) (r.model.trans _ r.height hb)
  apply r.mem.mpr
  refine ⟨r.model.adjoin (r.model.ordered hx hz) hp.1,adjoin_unique hp.2.1 unused,
    adjoin_small r.model r.row lim hx hp.2.2.1,?_⟩
  intro t ht
  rcases mem_insert_iff.mp ht with rfl | h
  · exact ⟨a,ha,b,hb,z,hz,rfl,ad⟩
  · exact hp.2.2.2 t h

theorem hit (lim : IsSuccLimit γ) (pos : 0 < γ) (card : CardinalIn M γ)
    (gen : Generic M (order M γ δ) (reverse (order M γ δ)) g)
    (hb : b ∈ δ.toZFSet) (hz : z ∈ M)
    (ad : Admissible omegaZ b z.rank.toZFSet) :
    ∃ i ∈ γ.toZFSet, pair (pair i b) z ∈ ⋃₀ g := by
  let meets := fun p : Z => ∃ i ∈ γ.toZFSet, ∃ x ∈ M, x = pair i b ∧ pair x z ∈ p
  have code : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ W, x = pair i (v (some 1)) ∧ pair x (v (some 2)) ∈ v none) := by
    firstOrder
  have hbm := r.model.trans _ r.height hb
  have hd : (order M γ δ).sep meets ∈ M :=
    code.sep r.model r.internal ![γ.toZFSet,b,z] (by
      intro i; fin_cases i; exact r.row; exact hbm; exact hz)
  have d : ∀ p ∈ g, ∃ q ∈ (order M γ δ).sep meets,
      Search.Code.relates (reverse (order M γ δ)) q p := by
    intro p hp
    have he := gen.cond p hp
    have good := r.mem.mp he
    obtain ⟨i,hi,unused⟩ := fresh r.model card pos good hb r.height
    have hq := r.add lim good hi hb hz ad unused
    exact ⟨_,mem_sep.mpr ⟨hq,i,hi,_,r.model.ordered (r.model.trans _ r.row hi) hbm,
      rfl,mem_insert _ _⟩,reverse_mem.mpr ⟨hq,he,fun _ k => mem_insert_of_mem _ k⟩⟩
  obtain ⟨p,hp,h⟩ := r.base.meet gen hd d
  obtain ⟨i,hi,_,_,rfl,k⟩ := (mem_sep.mp h).2
  exact ⟨i,hi,mem_sUnion_of_mem k hp⟩

theorem unique (gen : Generic M (order M γ δ) (reverse (order M γ δ)) g) :
    UniqueValues (⋃₀ g) := by
  intro x y z hy hz
  obtain ⟨p,hp,h⟩ := mem_sUnion.mp hy
  obtain ⟨q,hq,k⟩ := mem_sUnion.mp hz
  obtain ⟨s,hs,l,t⟩ := gen.directed p hp q hq
  exact (r.mem.mp (gen.cond s hs)).2.1 ((reverse_mem.mp l).2.2 h) ((reverse_mem.mp t).2.2 k)

end Ground
end
end UniversalDet.Columns
