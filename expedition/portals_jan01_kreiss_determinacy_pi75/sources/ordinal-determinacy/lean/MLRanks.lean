import MLNormals

/-! The exact external Mitchell rank in a transitive ZFC model.
    The rank equation is proved in both directions. -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA Search.Code.Foundation
variable {W I U V R a b : Z}

def AtRank (W I U a : Z) :=
  ∃ y ∈ W, Label W (normals W I) (edges W I) U y ∧ a = y.rank.toZFSet

theorem no_path (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal) :
    NoPath W (normals W I) (edges W I) := by
  apply accessible w hi o (fun _ h => ((normal_member w.1 hi).mp h).toIsMeasure)
  intro V v U _ k
  exact (reduces_iff w.1 hi ((normal_member w.1 hi).mp v).toIsMeasure).mpr
    (pair_filterPairs.mp k).2

theorem existence (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal) (u : OrdNormal W I U) :
    ∃ a ∈ W, a.IsOrdinal ∧ AtRank W I U a := by
  have h := TA.good w.1 (dc_zfc w) (normals_in w.1 hi) (edges_mem w.1 hi)
    (no_path w hi o) ((normal_member w.1 hi).mpr u)
  obtain ⟨y,t,p⟩ := (good_iff.mp h).2
  exact ⟨_,w.1.rankOrdinal t,isOrdinal_toZFSet _,y,t,p,rfl⟩

theorem unique (m : ModelsZF W) (hi : I ∈ W) (u : OrdNormal W I U)
    (r : AtRank W I U a) (s : AtRank W I U b) : a = b := by
  obtain ⟨x,h,p,rfl⟩ := r
  obtain ⟨y,k,q,rfl⟩ := s
  rw [Label.unique m ((normal_member m hi).mpr u) h k p q]

theorem increase (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (u : OrdNormal W I U) (v : OrdNormal W I V)
    (r : AtRank W I U a) (s : AtRank W I V b) (p : Mitchell W I U V) : a ∈ b := by
  obtain ⟨y,k,q,rfl⟩ := s
  obtain ⟨x,h,t⟩ := q.next ((normal_member m hi).mpr v) k
    ((normal_member m hi).mpr u) ((edge_iff m hi o u v).mpr p)
  have e := unique m hi u r ⟨x,m.trans _ k h,t,rfl⟩
  exact e.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem h)

theorem recursion (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (v : OrdNormal W I V) (s : AtRank W I V b) (x : Z) :
    x ∈ b ↔ ∃ U, OrdNormal W I U ∧ Mitchell W I U V ∧
      ∃ a, AtRank W I U a ∧ (x = a ∨ x ∈ a) := by
  obtain ⟨y,k,q,rfl⟩ := s
  constructor
  · intro h
    obtain ⟨γ,d,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨z,l,e⟩ := ZFSet.lt_rank_iff.mp d
    obtain ⟨U,n,p,t⟩ := q.prev ((normal_member m hi).mpr v) k l
    have u := (normal_member m hi).mp n
    refine ⟨U,u,(edge_iff m hi o u v).mp p,_,⟨z,m.trans _ k l,t,rfl⟩,?_⟩
    exact e.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr
  rintro ⟨U,u,p,a,r,d⟩
  have e := increase m hi o u v r ⟨y,k,q,rfl⟩ p
  exact d.elim (fun h => h.symm ▸ e) (fun h => (isOrdinal_toZFSet _).mem_trans h e)

theorem full_graph (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal) :
    ∃ A ∈ W, ∃ R ∈ W, A.IsOrdinal ∧ IsFunc (normals W I) A R ∧ StrictLabels W I R ∧
      ∀ U, OrdNormal W I U → ∀ a, pair U a ∈ R ↔ AtRank W I U a := by
  let S := normals W I
  let E := edges W I
  have hs := normals_in w.1 hi
  have he := edges_mem w.1 hi
  obtain ⟨L,h,e⟩ := allLabels w.1 hs he
  have ha := w.1.rankOrdinal h
  have t := rankTable_mem w.1 hs he ha
  have listed (U : Z) (u : OrdNormal W I U) (a : Z) :
      pair U a ∈ rankTable W S E L.rank.toZFSet ↔ AtRank W I U a := by
    rw [rank_entry w.1 ha]
    refine ⟨And.right,?_⟩
    intro r
    obtain ⟨y,l,q,rfl⟩ := r
    have n := (normal_member w.1 hi).mpr u
    have g := good_iff.mpr ⟨n,y,l,q⟩
    have v := (e y).mpr ⟨l,U,g,q⟩
    exact ⟨⟨n,Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem v)⟩,y,l,q,rfl⟩
  refine ⟨_,ha,_,t,isOrdinal_toZFSet _,⟨by unfold rankTable filterPairs; exact sep_subset,?_⟩,
    ?_,listed⟩
  · intro U n
    have u := (normal_member w.1 hi).mp n
    obtain ⟨a,_,_,r⟩ := existence w hi o u
    exact ⟨a,(listed U u _).mpr r,fun b d => unique w.1 hi u ((listed U u _).mp d) r⟩
  exact fun U V a b u v j l => increase w.1 hi o u v ((listed U u a).mp j) ((listed V v b).mp l)

#print axioms recursion
#print axioms full_graph
end
end UniversalDet.MitchellChoice.Descent
