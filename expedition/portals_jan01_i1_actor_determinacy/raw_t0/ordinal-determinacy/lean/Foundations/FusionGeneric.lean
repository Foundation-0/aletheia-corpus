import Foundations.FusionCount

/-! Rasiowa–Sikorski inside the tower extension. -/
namespace UniversalDet.Foundations.Fusion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}

theorem walk (v : ModelsZFC V) (b : Base V B R) (he : E ∈ CountableIn V E)
    (ne : E.Nonempty) (nb : B.Nonempty)
    (d : ∀ x ∈ B, ∀ y ∈ E, ∃ z ∈ B, relates R z x ∧ z ∈ y) :
    ∃ f : Play (Letter B), playZ f ∈ V ∧
      (∀ i, relates R (f (i+1)).val (f i).val) ∧ ∀ y ∈ E, ∃ i : ℕ, (f i).val ∈ y := by
  have e := (countable_parts he).1
  have a := b.order.conditions
  let O := filterPairs (prod B E) fun x y => x ∈ y
  have o : O ∈ V := by
    apply table_mem v.1 (v.1.product a e) ![B] (by intro i; fin_cases i; exact a) _
      (fun _ u => u (some none) ∈ u none)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨f,hf,k,r⟩ := cover_countable b (dc_zfc v) o he ne nb (by
    intro x hx y hy
    obtain ⟨z,hz,l,t⟩ := d _ hx _ hy
    exact ⟨_,hz,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hz,hy⟩,t⟩⟩)
  refine ⟨_,hf,k,?_⟩
  intro y hy
  obtain ⟨i,t⟩ := r _ hy
  exact ⟨i,(pair_filterPairs.mp t).2⟩

theorem produce (v : ModelsZFC V) (s : M ⊆ V) (b : Base M P R)
    (h : Lists V omegaZ (openSets M P R)) (hp : p ∈ P) :
    ∃ G ∈ V, Generic M P R G ∧ p ∈ G := by
  let B := Poveda.sectionAt P R p
  have a : Base V P R := ⟨v.1,s b.order.conditions,s b.order.order,
    b.order.domain,b.order.refl,b.order.trans⟩
  have c := Poveda.section_base a hp
  have he := count_of_lists v.1 (s (openSets_in b.model b.order.conditions b.order.order))
    (fun _ k => k) h
  obtain ⟨f,hf,k,r⟩ := walk v c he ⟨_,Persist.dense_self b⟩
    ⟨_,(Poveda.section_top a hp).1⟩ (by
      intro x hx y hy
      obtain ⟨u,l⟩ := mem_sep.mp hx
      obtain ⟨z,hz,t⟩ := (openSets_iff.mp hy).2.2.1 _ u
      have j : z ∈ B := mem_sep.mpr ⟨b.left t,b.chain t l⟩
      exact ⟨_,j,Successor.imposed.mpr ⟨t,j,hx⟩,hz⟩)
  let G := P.sep fun x => ∃ i ∈ omegaZ, ∃ z ∈ B, pair i z ∈ playZ f ∧ pair z x ∈ R
  have e : Expressible (fun _ (u : Option (Fin 4) → Z) =>
    ∃ i ∈ u (some 0), ∃ z ∈ u (some 1), pair i z ∈ u (some 2) ∧
      pair z (u none) ∈ u (some 3)) := by firstOrder
  have hg : G ∈ V := e.sep v.1 a.order.conditions ![omegaZ,B,playZ f,R] (by
    intro i; fin_cases i; exact v.1.omega_mem; exact c.order.conditions; exact hf; exact a.order.order)
  have inc {x} (i : ℕ) (l : relates R (f i).val x) : x ∈ G :=
    mem_sep.mpr ⟨b.right l,_,natZ_in_omega i,_,(f i).property,(at_nat f i).mpr rfl,l⟩
  have dec {x} (hx : x ∈ G) : ∃ i, relates R (f i).val x := by
    obtain ⟨i,hi,z,_,eq,l⟩ := (mem_sep.mp hx).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨n,by rwa [(at_nat f n).mp eq]⟩
  have step {i j : ℕ} (l : i ≤ j) : relates R (f j).val (f i).val := by
    induction l with
    | refl => exact b.reflexive (mem_sep.mp (f i).property).1
    | @step j _ ih => exact b.chain (Successor.imposed.mp (k j)).1 ih
  have g' (i) := inc i (step (le_refl i))
  have p' := inc 0 (mem_sep.mp (f 0).property).2
  refine ⟨_,hg,⟨⟨_,p'⟩,fun _ u => (mem_sep.mp u).1,?_,?_,?_⟩,p'⟩
  · intro x hx y _ l
    obtain ⟨i,u⟩ := dec hx
    exact inc i (b.chain u l)
  · intro x hx y hy
    obtain ⟨i,u⟩ := dec hx
    obtain ⟨j,t⟩ := dec hy
    exact ⟨_,g' (max i j),b.chain (step (le_max_left _ _)) u,b.chain (step (le_max_right _ _)) t⟩
  intro D hd d
  obtain ⟨i,t⟩ := r _ (openSets_iff.mpr ⟨hd,d⟩)
  exact ⟨_,g' i,t⟩

end
end UniversalDet.Foundations.Fusion
