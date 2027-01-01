import MLRanks
import MLCohen

/-! Define the trace-and-rank family over W using a finite environment
    whose entries are available already in D. -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA Search.Code.Foundation
variable {W M I O S C E U V F A T B r : Z}

def Presents (W I O C S E : Z) :=
  (∀ A ∈ W, A ∈ C ↔ ∀ i ∈ A, i ∈ I) ∧
  (∀ U ∈ W, U ∈ S ↔ Law W I O U) ∧
  (∀ t ∈ E, ∃ V ∈ S, ∃ U ∈ S, t = pair V U) ∧
  (∀ V ∈ S, ∀ U ∈ S, pair V U ∈ E ↔
    ∃ F ∈ W, (∀ t ∈ F, ∃ i ∈ I, ∃ A ∈ C, t = pair i A) ∧ Works I C U V F)

theorem presents_code {α : Type} (i o c s e : α) :
    Expressible (fun W v => Presents W (v i) (v o) (v c) (v s) (v e)) := by
  unfold Presents
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.iff
    · firstOrder
    apply law_code
  unfold Works AtBit Slice
  firstOrder

theorem presents_iff (m : ModelsZF W) (hi : I ∈ W) (hc : C ∈ W) (hs : S ∈ W) (_he : E ∈ W) :
    Presents W I omegaZ C S E ↔ C = powers W I ∧ S = normals W I ∧ E = edges W I := by
  have rel (V U : Z) (v : V ∈ normals W I) (u : U ∈ normals W I) :
      pair V U ∈ edges W I ↔ ∃ F ∈ W, (∀ t ∈ F, ∃ i ∈ I, ∃ A ∈ powers W I, t = pair i A) ∧
        Works I (powers W I) U V F := by
    rw [edges,pair_filterPairs,pair_mem_prod,and_iff_right ⟨v,u⟩]
    apply exists_congr
    intro F
    rw [mem_powers,and_assoc]
    exact and_congr_right fun _ => and_congr
      ⟨fun h _ k => mem_prod.mp (h k),fun h _ k => mem_prod.mpr (h _ k)⟩ Iff.rfl
  have sub : edges W I ⊆ prod (normals W I) (normals W I) := by
    unfold edges filterPairs
    exact sep_subset
  constructor
  · rintro ⟨c,s,b,l⟩
    have ce : C = powers W I := by
      ext A
      rw [mem_powers]
      exact ⟨fun a => ⟨m.trans _ hc a,(c _ (m.trans _ hc a)).mp a⟩,fun a => (c _ a.1).mpr a.2⟩
    have se : S = normals W I := by
      ext A
      rw [normal_member m hi]
      exact ⟨fun a => (law_iff m hi (m.trans _ hs a)).mp ((s _ (m.trans _ hs a)).mp a),
        fun a => (s _ a.internal).mpr ((law_iff m hi a.internal).mpr a)⟩
    subst C S
    refine ⟨rfl,rfl,?_⟩
    ext t
    constructor
    · intro a
      obtain ⟨V,v,U,u,rfl⟩ := b _ a
      exact (rel V U v u).mpr ((l _ v _ u).mp a)
    intro a
    obtain ⟨V,v,U,u,rfl⟩ := mem_prod.mp (sub a)
    exact (l _ v _ u).mpr ((rel V U v u).mp a)
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨fun A a => mem_powers.trans (and_iff_right a),
    fun U u => (normal_member m hi).trans (law_iff m hi u).symm,fun _ v => mem_prod.mp (sub v),
    fun V v U u => rel V U v u⟩

def Query (W I O A T r U : Z) :=
  ∃ C ∈ W, ∃ S ∈ W, ∃ E ∈ W, Presents W I O C S E ∧ U ∈ S ∧ Slice U A T ∧
    ∃ y ∈ W, Label W S E U y ∧ RankIs W y r

theorem query_code {α : Type} (i o a t r u : α) :
    Expressible (fun W v => Query W (v i) (v o) (v a) (v t) (v r) (v u)) := by
  unfold Query
  iterate 3 apply Expressible.bound
  apply Expressible.conj
  · apply presents_code
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · unfold Slice
    firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · unfold Foundation.Label Foundation.Labels
    firstOrder
  apply rank_is

theorem query_iff (m : ModelsZF W) (hi : I ∈ W) (hr : r ∈ W) :
    Query W I omegaZ A T r U ↔ OrdNormal W I U ∧ U ∩ A = T ∧ AtRank W I U r := by
  constructor
  · rintro ⟨C,c,S,s,E,e,q,u,v,y,l,p,k⟩
    obtain ⟨rfl,rfl,rfl⟩ := (presents_iff m hi c s e).mp q
    exact ⟨(normal_member m hi).mp u,(TA.slice_iff.mp v).symm,y,l,p,(rankIs_iff m l hr).mp k⟩
  rintro ⟨u,v,y,l,p,k⟩
  have h := m.power _ hi
  have t := normals_in m hi
  have w := edges_mem m hi
  exact ⟨_,h,_,t,_,w,(presents_iff m hi h t w).mpr ⟨rfl,rfl,rfl⟩,
    (normal_member m hi).mpr u,TA.slice_iff.mpr v.symm,y,l,p,(rankIs_iff m l hr).mpr k⟩

def family (W I A T r : Z) :=
  (normals W I).sep (Query W I omegaZ A T r)

theorem member (m : ModelsZF W) (hi : I ∈ W) (hr : r ∈ W) :
    U ∈ family W I A T r ↔ OrdNormal W I U ∧ U ∩ A = T ∧ AtRank W I U r := by
  rw [family,mem_sep,normal_member m hi,query_iff m hi hr]
  exact and_iff_right_of_imp And.left

theorem named (m : ModelsZF M) (w : ModelsZF W) (s : M ⊆ W)
    (hi : I ∈ M) (ha : A ∈ M) (ht : T ∈ M) (hr : r ∈ M) :
    family W I A T r ∈ W ∧ NamedFamily M W (family W I A T r) := by
  have e : Expressible (fun Y (v : Option (Fin 5) → Z) =>
      Query Y (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) :=
    query_code _ _ _ _ _ _
  let v := ![I,omegaZ,A,T,r]
  have small : InModel M v := by
    intro i; fin_cases i
    exact hi
    exact m.omega_mem
    exact ha
    exact ht
    exact hr
  have big : InModel W v := fun i => s (small i)
  refine ⟨e.sep w (normals_in w (s hi)) v big,?_⟩
  obtain ⟨φ,c⟩ := e
  refine ⟨5,φ,v,small,?_⟩
  intro U u
  exact (member w (s hi) (s hr)).trans ((query_iff w (s hi) (s hr)).symm.trans
    (c W w.trans (fun _ => False) _ (big.cons u)).symm)

#print axioms named
end
end UniversalDet.MitchellChoice.Descent
