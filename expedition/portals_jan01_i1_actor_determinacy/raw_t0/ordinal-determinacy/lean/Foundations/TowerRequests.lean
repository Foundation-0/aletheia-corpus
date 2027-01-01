import Foundations.TowerFall

/-! Each request decides two consecutive values of a name and reads
a membership edge at every sample capturing the deciding condition. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest Persist
variable {P n o t : Z}

def DropAt (M a x y : Z) :=
  ∃ u ∈ M, ∃ v ∈ M, Reads M x a u ∧ Reads M y a v ∧ v ∈ u

def DecidesStep (M P R o V S T p i q : Z) :=
  ¬ Common P R p q ∨
    (pair q p ∈ R ∧ ∃ j ∈ o, Succ i j ∧ ∃ x ∈ S, ∃ y ∈ S,
      (∃ z ∈ M, z = pair i x ∧ pair q z ∈ T) ∧
      (∃ z ∈ M, z = pair j y ∧ pair q z ∈ T) ∧
      ∀ a ∈ V, Captures M a q → DropAt M a x y)

theorem decides_code (l r o v s t p i q : ι) :
    Expressible (fun W u => DecidesStep W (u l) (u r) (u o) (u v) (u s) (u t)
      (u p) (u i) (u q)) := by
  unfold DecidesStep Common Succ Captures DropAt Reads Restricts
  firstOrder

def request (M P R o V S T p i : Z) := P.sep (DecidesStep M P R o V S T p i)

theorem request_mem (m : ModelsZF M) (hp : P ∈ M) (hr : R ∈ M) (hv : V ∈ M)
    (hs : S ∈ M) (ht : T ∈ M) (k : p ∈ M) (hi : i ∈ omegaZ) :
    request M P R omegaZ V S T p i ∈ M := by
  let z := fun i : Fin 8 => some i
  apply (decides_code (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) none).sep m hp
    ![P,R,omegaZ,V,S,T,p,i]
  intro j; fin_cases j
  exact hp; exact hr; exact m.omega_mem; exact hv; exact hs; exact ht; exact k
  exact m.trans _ m.omega_mem hi

theorem requests_list (m : ModelsZFC M) (hp : P ∈ M) (hr : R ∈ M) (hv : V ∈ M)
    (hs : S ∈ M) (ht : T ∈ M) (k : p ∈ M) :
    ∃ L ∈ CountableIn M (P.powerset ∩ M), ∀ D,
      D ∈ L ↔ ∃ i ∈ omegaZ, D = request M P R omegaZ V S T p i := by
  let J := P.powerset ∩ M
  let E := filterPairs (prod omegaZ J) fun i D =>
    ∀ q ∈ P, q ∈ D ↔ DecidesStep M P R omegaZ V S T p i q
  have hj := m.1.power _ hp
  have w := m.1.omega_mem
  have he : E ∈ M := by
    let z := fun i : Fin 7 => some (some (some i))
    have a : InModel M ![P,R,omegaZ,V,S,T,p] := by
      intro j; fin_cases j; exact hp; exact hr; exact w; exact hv; exact hs; exact ht; exact k
    apply table_mem m.1 (m.1.product w hj) _ a _
      (fun W u => ∀ q ∈ u (z 0), q ∈ u none ↔ DecidesStep W (u (z 0)) (u (z 1))
        (u (z 2)) (u (z 3)) (u (z 4)) (u (z 5)) (u (z 6)) (u (some none)) q)
    · apply Expressible.boundedAll
      apply Expressible.iff (by firstOrder)
      exact decides_code _ _ _ _ _ _ _ _ _
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨G,hg,g,l⟩ := Omega.select m w hj he (by
    intro i hi
    have t : request M P R omegaZ V S T p i ∈ J := mem_inter.mpr
      ⟨mem_powerset.mpr sep_subset,request_mem m.1 hp hr hv hs ht k hi⟩
    exact ⟨_,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,t⟩,fun _ r =>
      mem_sep.trans (and_iff_right r)⟩⟩)
  have eq (i D) (h : pair i D ∈ G) : D = request M P R omegaZ V S T p i := by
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

end
end UniversalDet.Foundations.Tower
