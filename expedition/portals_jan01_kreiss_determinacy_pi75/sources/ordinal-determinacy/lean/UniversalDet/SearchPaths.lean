import UniversalDet.SearchRibbon

/-! Path reflection and the rank dichotomies for the actual trees.
Internal paths may change when the ambient universe changes. -/
namespace UniversalDet.Search.Code
noncomputable section
open Descriptive
variable {M J X Ω U : Z}

namespace Foundation
open ZFSet
variable {T V : tree (El X × El Ω)}

theorem joint (m : ModelsZF M) (ac : ChoiceIn M)
    (hx : X ∈ M) (ho : Ω ∈ M) (hj : J ∈ M)
    (ht : treeZ T ∈ M) (hv : treeZ V ∈ M)
    {x : Play (El X)} {u v : Play (El Ω)} (guard : ∀ a ∈ J, playZ x ⊆ a)
    (a : Branch T x u) (b : Branch V x v) :
    ∃ (y : Play (El X)) (p q : Play (El Ω)), old M y ∧ old M p ∧ old M q ∧
      Branch T y p ∧ Branch V y q ∧ ∀ a ∈ J, playZ y ⊆ a := by
  let S := Space (treeZ T) (treeZ V)
  have hs : S ∈ M := m.product m.omega_mem (m.product ht hv)
  let d : Play (El S) := fun n => ⟨_,ribbon_in a b n⟩
  have step (n : ℕ) : ZFSet.pair (d n).val (d (n+1)).val ∈ Edges M S X Ω J :=
    (edges_iff _ _).mpr (ribbon_edge m hx ho x u v guard n)
  obtain ⟨f,hf,h0,h⟩ := chain_reflection m ac hs (edges_in m hs hx ho hj) d step
  have start : ∃ s t z, (f 0).val = mark (natZ 0) s t z := by
    rw [h0]
    exact ⟨_,_,_,rfl⟩
  obtain ⟨y,p,q,hr,hg⟩ := decode_chain f (fun i => (edges_iff _ _).mp (h i)) start
  obtain ⟨hy,hp,hq⟩ := old_ribbon m hx ho f hf y p q hr
  have mem (n : ℕ) : ZFSet.pair (initial y n) (initial p n) ∈ treeZ T ∧
      ZFSet.pair (initial y n) (initial q n) ∈ treeZ V := by
    have hmem := (f n).property
    rw [hr n] at hmem
    exact pair_mem_prod.mp (pair_mem_prod.mp hmem).2
  refine ⟨y,p,q,hy,hp,hq,?_,?_,hg⟩
  · intro n
    rw [← mem_treeZ,initial_pair]
    exact (mem n).1
  · intro n
    rw [← mem_treeZ,initial_pair]
    exact (mem n).2

theorem section_project (m : ModelsZF M) (ac : ChoiceIn M)
    (hx : X ∈ M) (ho : Ω ∈ M) (ht : treeZ T ∈ M)
    {x : Play (El X)} {u : Play (El Ω)} (h : old M x) (b : Branch T x u) :
    Projects T (old M) x := by
  have g (a : Z) (ha : a ∈ ({playZ x} : Z)) : playZ x ⊆ a := by
    rw [mem_singleton.mp ha]
  obtain ⟨y,p,_,_,hp,_,hy,_,fix⟩ := joint m ac hx ho (m.sing h) ht ht g b b
  have eq : y = x := by
    funext n
    exact Subtype.ext ((at_nat x n).mp
      (fix _ (mem_singleton.mpr rfl) ((at_nat y n).mpr rfl))).symm
  exact ⟨p,hp,eq ▸ hy⟩

end Foundation

theorem section_dichotomy (m : ModelsZF M) (ac : ChoiceIn M)
    (hx : X ∈ M) (ho : Ω ∈ M)
    {f : Decoder Ω U} {T : tree (El X × Letter (El U))}
    (ht : treeZ (renameTree f T) ∈ M) {x : Play (El X)} (h : old M x) :
    PathOrRank (sectionAt T x) (witnessScope f (old M)) := by
  by_cases b : ∃ w, Path (sectionAt T x) w
  · obtain ⟨w,hw⟩ := b
    have br := (section_path _ _ _).mp hw
    have p := Foundation.section_project m ac hx ho ht h
      ((rename_branch f T x (f.symm ∘ w)).mpr (by simpa [Function.comp_def] using br))
    obtain ⟨z,hz,he⟩ := (rename_projects f T (old M) x).mp p
    exact Or.inl ⟨z,hz,(section_path _ _ _).mpr he⟩
  · exact Or.inr (ranked_of_no_path _ (fun w hw => b ⟨w,hw⟩))

theorem sync_dichotomy (m : ModelsZF M) (ac : ChoiceIn M)
    (hx : X ∈ M) (ho : Ω ∈ M) {I : Play (El X) → Prop}
    (all : ∀ x, old M x → I x)
    {f : Decoder Ω U} {t : PairTrees (El X) (Letter (El U)) (Letter (El U))}
    (ht : TreePairIn M (renamePair f t)) :
    PathOrRank (synchronized t) (tripleScope I
      (witnessScope f (old M)) (witnessScope f (old M))) := by
  by_cases b : ∃ w, Path (synchronized t) w
  · obtain ⟨w,hw⟩ := b
    obtain ⟨a,c⟩ := (synchronized_path _ _).mp hw
    have j := Foundation.joint m ac hx ho m.empty ht.1 ht.2
      (x := fun n => (w n).1) (fun _ h => (ZFSet.notMem_empty _ h).elim)
      ((rename_branch f t.positive _ (fun n => f.symm (w n).2.1)).mpr
        (by simpa [Function.comp_def] using a))
      ((rename_branch f t.negative _ (fun n => f.symm (w n).2.2)).mpr
        (by simpa [Function.comp_def] using c))
    obtain ⟨x,p,q,hx',hp,hq,h1,h2,_⟩ := j
    obtain ⟨u,hu,ub⟩ := (rename_projects f t.positive (old M) x).mp ⟨p,hp,h1⟩
    obtain ⟨v,hv,vb⟩ := (rename_projects f t.negative (old M) x).mp ⟨q,hq,h2⟩
    exact Or.inl ⟨fun i => (x i,u i,v i),⟨all _ hx',hu,hv⟩,
      (synchronized_path _ _).mpr ⟨ub,vb⟩⟩
  · exact Or.inr (ranked_of_no_path _ (fun w hw => b ⟨w,hw⟩))

end
end UniversalDet.Search.Code
