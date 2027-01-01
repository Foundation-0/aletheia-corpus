import ExteriorHigh.Follow
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive

def Node (X U n p q : Z) := IsFunc n X p ∧ IsFunc n U q

def Tree (M O X U T : Z) :=
  (∀ z ∈ T, ∃ n ∈ O, ∃ p ∈ M, ∃ q ∈ M, z = pair p q ∧ Node X U n p q) ∧
  ∀ n ∈ O, ∀ p ∈ M, ∀ q ∈ M, pair p q ∈ T → Node X U n p q →
    ∀ k ∈ n, (∀ i ∈ n, i ∈ k ∨ i = k) →
    ∀ a ∈ M, ∀ b ∈ M, Node X U k a b →
      (∀ z ∈ a, z ∈ p) → (∀ z ∈ b, z ∈ q) → pair a b ∈ T

theorem node (l : List (Letter X × Letter U)) :
    Node X U (natZ l.length) (posZ (l.map Prod.fst)) (posZ (l.map Prod.snd)) := by
  constructor
  · simpa only [List.length_map] using posZ_isFunc (l.map Prod.fst)
  · simpa only [List.length_map] using posZ_isFunc (l.map Prod.snd)

theorem length_of {l : List (Letter X)} {n : Z} (h : IsFunc n X (posZ l)) :
    n = natZ l.length := by
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,_⟩ := h.2 _ hi
    exact (pair_mem_prod.mp ((posZ_isFunc l).1 hx)).1
  intro hi
  obtain ⟨x,hx,_⟩ := (posZ_isFunc l).2 _ hi
  exact (pair_mem_prod.mp (h.1 hx)).1

theorem init_sub (l : List (Letter X)) (x : Letter X) :
    posZ l ⊆ posZ (l ++ [x]) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff l z).mp hz
  exact (posZ_iff _ _ _).mpr ⟨by simp; omega, by rw [List.getElem_append_left hi]⟩

theorem tree_code (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M)
    (t : tree (Letter X × Letter U)) : Tree M omegaZ X U (treeZ t) := by
  constructor
  · intro z hz
    obtain ⟨⟨l,_⟩,rfl⟩ := mem_range.mp hz
    exact ⟨_,natZ_in_omega _,_,posZ_internal m hx _,_,posZ_internal m hu _,rfl,node l⟩
  intro n _ p _ q _ h hn k hk cov a _ b _ ab s r
  obtain ⟨⟨l,hl⟩,e⟩ := mem_range.mp h
  change nodeZ l = pair p q at e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  have eq := length_of hn.1
  rw [List.length_map] at eq
  subst n
  induction l using List.reverseRecOn with
  | nil => exact False.elim (by obtain ⟨i,hi,_⟩ := natZ_cases hk; simp at hi)
  | append_singleton l x _ =>
    rw [List.length_append,List.length_singleton,natZ_step] at hk cov
    have ek : k = natZ l.length := by
      rcases mem_insert_iff.mp hk with e|h
      · exact e
      rcases cov _ (mem_insert_iff.mpr (Or.inl rfl)) with a|a
      · exact False.elim (ZFSet.mem_asymm h a)
      · exact a.symm
    subst k
    rw [List.map_append,List.map_singleton] at s r
    have i := init_sub (l.map Prod.fst) x.1
    have j := init_sub (l.map Prod.snd) x.2
    have f := (isFunc_iff.mp (posZ_isFunc (l.map Prod.fst ++ [x.1]))).2.1
    have g := (isFunc_iff.mp (posZ_isFunc (l.map Prod.snd ++ [x.2]))).2.1
    rw [Match.agree ab.1 (node l).1 f (fun _ z => s _ z) i,
        Match.agree ab.2 (node l).2 g (fun _ z => r _ z) j]
    exact (mem_treeZ t l).mpr (t.prop hl)

theorem read_tree (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M)
    (h : Tree M omegaZ X U T) : ∃ t : tree (Letter X × Letter U), treeZ t = T := by
  let t : tree (Letter X × Letter U) :=
    ⟨{l | nodeZ l ∈ T},by
      intro l x k
      have e := h.2 _ (natZ_in_omega _) _ (posZ_internal m hx _) _ (posZ_internal m hu _)
        k (node (l ++ [x]))
      rw [List.length_append,List.length_singleton,natZ_step] at e
      apply e _ (mem_insert_iff.mpr (Or.inl rfl)) (fun _ i => (mem_insert_iff.mp i).symm)
        _ (posZ_internal m hx _) _ (posZ_internal m hu _) (node l)
      · rw [List.map_append,List.map_singleton]
        exact fun _ hz => init_sub _ _ hz
      rw [List.map_append,List.map_singleton]
      exact fun _ hz => init_sub _ _ hz⟩
  refine ⟨t,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨⟨l,hl⟩,rfl⟩ := mem_range.mp hz
    exact hl
  intro hz
  obtain ⟨n,hn,p,_,q,_,rfl,a,b⟩ := h.1 _ hz
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  obtain ⟨l,u,rfl⟩ := posZ_onto a
  obtain ⟨r,v,rfl⟩ := posZ_onto b
  rw [← nodeZ_zip (u.trans v.symm)] at hz ⊢
  exact (mem_treeZ t _).mpr hz

end
end UniversalDet.ExteriorHigh
