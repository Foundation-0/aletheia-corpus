import Foundations.BlendHull

/-! Countability of a two-input hull inside its ambient ground. -/
namespace UniversalDet.Foundations.Blend
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Limit.Packing

theorem product_count (m : ModelsZFC M) (x : X ∈ CountableIn M A)
    (y : Y ∈ CountableIn M B) : prod X Y ∈ CountableIn M (prod A B) := by
  have a := count_binary m (count_mono x (fun _ i => mem_union.mpr (.inl i) : A ⊆ A ∪ B))
    (count_mono y (fun _ i => mem_union.mpr (.inr i)))
  obtain ⟨hx,s⟩ := countable_parts x
  obtain ⟨hy,t⟩ := countable_parts y
  have l := lists_square m.1 (m.1.un hx hy) (lists_of_count m.1 a)
  refine count_of_lists m.1 (m.1.product hx hy) ?_ (l.adjust (fun _ i => i) ?_)
  · intro z h
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨s i,t j⟩
  intro z h
  obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp h
  exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl i),mem_union.mpr (.inr j)⟩

theorem mix_count (m : ModelsZFC M) (hu : U ∈ M) (r : Γ ∈ CountableIn M (ops M U))
    (x : X ∈ CountableIn M U) (y : Y ∈ CountableIn M U) : mix U Γ X Y ∈ CountableIn M U := by
  have c := product_count m r (product_count m x y)
  obtain ⟨h,s⟩ := countable_parts r
  have j := mix_mem m.1 hu h (countable_parts x).1 (countable_parts y).1
  apply count_of_lists m.1 j mix_sub
  let T := prod Γ (prod X Y)
  let L := filterPairs (prod T U) fun t z =>
    ∃ f ∈ Γ, ∃ p ∈ prod X Y, t = pair f p ∧ pair p z ∈ f
  have ht := (countable_parts c).1
  have hp := m.1.product (countable_parts x).1 (countable_parts y).1
  have u : L ∈ M := by
    let k := fun i : Fin 2 => some (some (some i))
    apply Tower.table_mem m.1 (m.1.product ht hu) ![Γ,prod X Y] (by intro i; fin_cases i; exact h; exact hp)
      _ (fun _ v => ∃ f ∈ v (k 0), ∃ p ∈ v (k 1), v (some none) = pair f p ∧ pair p (v none) ∈ f)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  apply (lists_of_count m.1 c).chain _ m.1 m.1.omega_mem ht j
  refine ⟨L,u,?_,?_⟩
  · intro t a b l n
    obtain ⟨_,_,e,_,_,rfl,i⟩ := pair_filterPairs.mp l
    obtain ⟨_,_,_,_,_,k,q⟩ := pair_filterPairs.mp n
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact isFunc_unique (book_iff.mp (s e)).2 i q
  intro z k
  obtain ⟨a,_,b,_,d,_,e,l⟩ := mem_sep.mp k
  have p := pair_mem_prod.mpr ⟨d,e⟩
  have t := pair_mem_prod.mpr ⟨b,p⟩
  exact ⟨_,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,a⟩,_,b,_,p,rfl,l⟩⟩

end
end UniversalDet.Foundations.Blend
