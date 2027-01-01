import Foundations.TowerSeedRead

/-! Presaturation for arbitrary lists of sets which the generic meets.
To reduce to dense lists, enlarge the support to contain a witness,
or certify that no witness is compatible. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest Persist
variable {P n o t : Z}

def Shows (M P R F i q : Z) :=
  (∃ r ∈ P, pair i r ∈ F ∧ pair q r ∈ R ∧ ∃ X ∈ M, ∃ A ∈ M, q = pair X A ∧ r ∈ X) ∨
    ¬ ∃ r ∈ P, pair i r ∈ F ∧ Common P R r q

def showRow (M P R F i : Z) := P.sep (Shows M P R F i)

theorem row_mem (m : ModelsZF M) (hp : P ∈ M) (hr : R ∈ M)
    (hf : F ∈ M) (hi : i ∈ omegaZ) : showRow M P R F i ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 4) → Z) =>
      Shows W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none)) := by
    unfold Shows Common
    firstOrder
  exact c.sep m hp ![P,R,F,i] (by
    intro j; fin_cases j; exact hp; exact hr; exact hf; exact m.trans _ m.omega_mem hi)

theorem rows_list (m : ModelsZFC M) (hp : P ∈ M) (hr : R ∈ M) (hf : F ∈ M) :
    ∃ L ∈ CountableIn M (P.powerset ∩ M), ∀ D,
      D ∈ L ↔ ∃ i ∈ omegaZ, D = showRow M P R F i := by
  let J := P.powerset ∩ M
  let E := filterPairs (prod omegaZ J) fun i D => ∀ q ∈ P, q ∈ D ↔ Shows M P R F i q
  have hj := m.1.power _ hp
  have w := m.1.omega_mem
  have he : E ∈ M := by
    let z := fun i : Fin 3 => some (some (some i))
    have a : InModel M ![P,R,F] := by intro j; fin_cases j; exact hp; exact hr; exact hf
    apply table_mem m.1 (m.1.product w hj) _ a _
      (fun W u => ∀ q ∈ u (z 0), q ∈ u none ↔
        Shows W (u (z 0)) (u (z 1)) (u (z 2)) (u (some none)) q)
    · unfold Shows Common
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨G,hg,g,l⟩ := Omega.select m w hj he (by
    intro i hi
    have t : showRow M P R F i ∈ J := mem_inter.mpr
      ⟨mem_powerset.mpr sep_subset,row_mem m.1 hp hr hf hi⟩
    exact ⟨_,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,t⟩,fun _ r =>
      mem_sep.trans (and_iff_right r)⟩⟩)
  have eq (i D) (h : pair i D ∈ G) : D = showRow M P R F i := by
    have s := mem_powerset.mp (mem_inter.mp (pair_mem_prod.mp (g.1 h)).2).1
    have u := (pair_filterPairs.mp (l h)).2
    ext q
    exact ⟨fun a => mem_sep.mpr ⟨s a,(u _ (s a)).mp a⟩,
      fun a => (u _ (mem_sep.mp a).1).mpr (mem_sep.mp a).2⟩
  have c := values_list m.1 w hj hg (Limit.Packing.Lists.idle m.1 w) (isFunc_unique g)
  refine ⟨_,count_of_lists m.1 (values_mem m.1 w hj hg) sep_subset c,?_⟩
  intro D
  constructor
  · intro h
    obtain ⟨i,hi,l⟩ := (mem_sep.mp h).2
    exact ⟨_,hi,eq _ _ l⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨D,h,_⟩ := g.2 _ hi
  rw [← eq _ _ h]
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (g.1 h)).2,_,hi,h⟩

theorem row_dense (m : ModelsZFC M) (sk : SupercompactIn M κ) (F i : Z) :
    DenseSet M κ (showRow M (space M κ) (order M κ) F i) := by
  intro p hp
  have b := base m.1 sk.2.1.1
  by_cases z : ∃ r ∈ space M κ, pair i r ∈ F ∧ Common (space M κ) (order M κ) r p
  · obtain ⟨r,hr,e,q,hq,l,t⟩ := z
    obtain ⟨Y,hy,A,rfl,h⟩ := unpack m.1 hq
    let X := Y ∪ ({r} : Z)
    have k := Magidor.cut m.1 sk
    have hx : X ∈ rankIn M κ := k.un hy (single k (mem_sep.mp hr).1)
    have s : Y ⊆ X := fun _ a => mem_union.mpr (.inl a)
    have v := h.lift m (low hy) (low hx) s
    have a := expand m sk hx hq s
    exact ⟨_,mem_sep.mpr ⟨v.condition m.1 sk hx,.inl ⟨_,hr,e,b.chain a l,_,low hx,_,
      v.member,rfl,mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩⟩,b.chain a t⟩
  exact ⟨_,mem_sep.mpr ⟨hp,.inr z⟩,b.reflexive hp⟩

theorem Run.bounded_hits (u : Run M κ g) (unb : UnboundedSupercompacts M) (hf : F ∈ M)
    (h : ∀ i ∈ omegaZ, ∃ q ∈ g, pair i q ∈ F) :
    ∃ X ∈ rankIn M κ, X.IsTransitive ∧ ∀ i ∈ omegaZ, ∃ q ∈ X, q ∈ g ∧ pair i q ∈ F := by
  have b := u.forcing
  obtain ⟨L,l,w⟩ := rows_list u.model b.order.conditions b.order.order hf
  have d (i) (a : i ∈ omegaZ) : showRow M (space M κ) (order M κ) F i ∈ L :=
    (w _).mpr ⟨_,a,rfl⟩
  obtain ⟨X,hx,t,k⟩ := u.presaturated unb l ⟨_,d _ (natZ_in_omega 0)⟩ (by
    intro D hd
    obtain ⟨i,_,rfl⟩ := (w _).mp hd
    exact ⟨sep_subset,row_dense u.model u.card _ _⟩)
  refine ⟨_,hx,t,?_⟩
  intro i hi
  obtain ⟨q,hq,gq,xq⟩ := k _ (d _ hi)
  obtain ⟨r,hr,e⟩ := h _ hi
  obtain ⟨s,hs,a,c⟩ := u.gen.directed _ hr _ gq
  have z := (mem_sep.mp hq).2.resolve_right
    (fun n => n ⟨_,u.gen.cond _ hr,e,_,u.gen.cond _ hs,a,c⟩)
  obtain ⟨p,hp,w,l,Y,_,A,_,rfl,y⟩ := z
  exact ⟨_,t _ (fst_in t xq) y,u.gen.upward _ gq _ hp l,w⟩

end
end UniversalDet.Foundations.Tower
