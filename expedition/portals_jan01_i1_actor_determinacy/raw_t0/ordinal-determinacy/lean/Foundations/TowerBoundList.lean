import Foundations.TowerReflectCut

/-! A dense set of conditions whose samples solve every demand in
a ground countable list. A transitive support automatically contains
the supports of the captured conditions. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def Solves (M L a : Z) := ∀ D ∈ L, ∃ q ∈ D, Captures M a q

def boundsList (M : Z) (κ : Ord) (L : Z) :=
  (space M κ).sep fun p => ∃ X ∈ M, ∃ A ∈ M, p = pair X A ∧
    (∀ y ∈ X, ∀ z ∈ y, z ∈ X) ∧ ∀ a ∈ A, Solves M L a

theorem boundsList_mem (m : ModelsZF M) (sk : SupercompactIn M κ)
    (hl : L ∈ CountableIn M I) : boundsList M κ L ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 1) → Z) =>
      ∃ X ∈ W, ∃ A ∈ W, v none = pair X A ∧
        (∀ y ∈ X, ∀ z ∈ y, z ∈ X) ∧ ∀ a ∈ A, Solves W (v (some 0)) a) := by
    unfold Solves Captures Restricts
    firstOrder
  exact c.sep m (space_mem m sk.2.1.1) ![L] (by intro i; fin_cases i; exact (countable_parts hl).1)

theorem boundsList_dense (m : ModelsZFC M) (sk : SupercompactIn M κ)
    (unb : UnboundedSupercompacts M) (hl : L ∈ CountableIn M I) (nl : L.Nonempty)
    (d : ∀ D ∈ L, D ⊆ space M κ ∧ DenseSet M κ D) : DenseSet M κ (boundsList M κ L) := by
  intro p hp
  let T := (Samples M κ).sep fun a => Captures M a p ∧ Solves M L a
  have h : Positive M (rankIn M κ) T := by
    refine ⟨?_,sep_subset,?_⟩
    · have c : Expressible (fun W (v : Option (Fin 2) → Z) =>
          Captures W (v none) (v (some 0)) ∧ Solves W (v (some 1)) (v none)) := by
        unfold Solves Captures Restricts
        firstOrder
      exact c.sep m.1 (countable_in m.1 (m.1.rank_mem sk.2.1.1)) ![p,L] (by
        intro i; fin_cases i; exact low (mem_sep.mp hp).1; exact (countable_parts hl).1)
    intro C c
    obtain ⟨a,ha,l,q⟩ := walk_capture m sk unb hl nl d hp c
    exact ⟨_,ha,mem_sep.mpr ⟨c.domain ha,l,q⟩⟩
  obtain ⟨X,hx,t,A,k,s⟩ := reflect_cut m.1 sk unb h
  have w := k.condition m.1 sk hx
  refine ⟨_,mem_sep.mpr ⟨w,_,low hx,_,k.member,rfl,fun _ r _ z => t _ r z,
    fun _ e => (mem_sep.mp (s e)).2.2⟩,?_⟩
  obtain ⟨Y,_,B,rfl,_⟩ := unpack m.1 hp
  have l := fun a (ha : a ∈ A) => (captures_iff m.1 hp).mp (mem_sep.mp (s ha)).2.1
  obtain ⟨a,ha⟩ := k.exists m (low hx)
  have i := fst_in t ((countable_parts (k.domain ha)).2 (l _ ha).1)
  exact (below m.1 w hp).mpr ⟨t _ i,fun _ r => (l _ r).2⟩

theorem Run.bounds (u : Run M κ g) (unb : UnboundedSupercompacts M)
    (hl : L ∈ CountableIn M I) (nl : L.Nonempty)
    (d : ∀ D ∈ L, D ⊆ space M κ ∧ DenseSet M κ D) :
    ∃ X A, pair X A ∈ g ∧ X.IsTransitive ∧ ∀ a ∈ A, Solves M L a := by
  obtain ⟨p,hp⟩ := u.gen.nonempty
  obtain ⟨q,hq,h⟩ := u.hit (boundsList_mem u.model.1 u.card hl) hp (by
    intro r hr _
    obtain ⟨s,hs,k⟩ := boundsList_dense u.model u.card unb hl nl d _ hr
    have l := (mem_sep.mp hs).1
    exact ⟨_,l,k,_,hs,u.forcing.reflexive l⟩)
  obtain ⟨X,_,A,_,rfl,t,v⟩ := (mem_sep.mp hq).2
  exact ⟨_,_,h,fun _ w _ => t _ w _,v⟩

end
end UniversalDet.Foundations.Tower
