import Foundations.TowerHulls

/-! Close the sample under a table assigning countably many outputs to
each ordered pair. All the iterations and their unions live in M. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

def Step (M V F a b : Z) :=
  (∀ x ∈ a, x ∈ b) ∧ ∀ x ∈ a, ∀ y ∈ a, ∀ p ∈ M, p = pair x y →
    ∀ c ∈ V, pair p c ∈ F → ∀ z ∈ c, z ∈ b

def steps (M V F : Z) := filterPairs (prod V V) (Step M V F)

theorem steps_mem (m : ModelsZF M) (hv : V ∈ M) (hf : F ∈ M) :
    steps M V F ∈ M := by
  let i := fun j : Fin 2 => some (some (some j))
  have h : InModel M ![V,F] := by intro j; fin_cases j; exact hv; exact hf
  apply table_mem m (m.product hv hv) _ h _
    (fun W v => Step W (v (i 0)) (v (i 1)) (v (some none)) (v none))
  · unfold Step
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem steps_total (m : ModelsZFC M) (hu : U ∈ M) (hf : F ∈ M) (u : UniqueValues F)
    (a : Z) (ha : a ∈ CountableIn M U) :
    ∃ b ∈ CountableIn M U, pair a b ∈ steps M (CountableIn M U) F := by
  let V := CountableIn M U
  let I := prod a a
  have ia := (countable_parts ha).1
  have hi := m.1.product ia ia
  have hv := countable_in m.1 hu
  have l := lists_square m.1 ia (lists_of_count m.1 ha)
  have h := count_union m (values_mem m.1 hi hv hf)
    (values_list m.1 hi hv hf l u) (fun _ e => (mem_sep.mp e).1)
  have b := count_binary m ha h
  refine ⟨_,b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ha,b⟩,fun _ t => mem_union.mpr (.inl t),?_⟩⟩
  rintro x hx y hy p _ rfl c hc e z hz
  exact mem_union.mpr (.inr (mem_sUnion.mpr
    ⟨_,mem_sep.mpr ⟨hc,_,pair_mem_prod.mpr ⟨hx,hy⟩,e⟩,hz⟩))

theorem chain_mono {f : ℕ → Z} (inc : ∀ n, f n ⊆ f (n+1)) {i j : ℕ} (h : i ≤ j) :
    f i ⊆ f j := by
  induction h with
  | refl => exact fun _ e => e
  | step h ih => exact fun _ e => inc _ (ih e)

theorem step_union {f : ℕ → Z} (k : ∀ n, Step M V F (f n) (f (n+1))) :
    Step M V F (⋃₀ (ZFSet.range f)) (⋃₀ (ZFSet.range f)) := by
  have inc : ∀ n, f n ⊆ f (n+1) := fun n {_} => (k n).1 _
  refine ⟨fun _ r => r,?_⟩
  intro x hx y hy p hp e c hc t z hz
  obtain ⟨i,l⟩ := chain_iff.mp hx
  obtain ⟨j,r⟩ := chain_iff.mp hy
  exact chain_iff.mpr ⟨max i j+1,(k (max i j)).2 _
    (chain_mono inc (le_max_left i j) l) _ (chain_mono inc (le_max_right i j) r) _ hp e _ hc t _ hz⟩

def family (M U D F : Z) := (CountableIn M U).sep fun a =>
  (∀ x ∈ D, x ∈ a) ∧ Step M (CountableIn M U) F a a

theorem family_mem (m : ModelsZF M) (hu : U ∈ M) (hd : D ∈ CountableIn M U) (hf : F ∈ M) :
    family M U D F ∈ M := by
  have hv := countable_in m hu
  have c : Expressible (fun W (v : Option (Fin 3) → Z) =>
      (∀ x ∈ v (some 0), x ∈ v none) ∧ Step W (v (some 1)) (v (some 2)) (v none) (v none)) := by
    unfold Step
    firstOrder
  exact c.sep m hv ![D,CountableIn M U,F] (by
    intro i; fin_cases i; exact (countable_parts hd).1; exact hv; exact hf)

theorem family_club (m : ModelsZFC M) (hu : U ∈ M) (hd : D ∈ CountableIn M U)
    (hf : F ∈ M) (u : UniqueValues F) : ClosedUnbounded M U (family M U D F) := by
  refine ⟨family_mem m.1 hu hd hf,by unfold family; exact sep_subset,?_,?_⟩
  · intro a ha
    have hv := countable_in m.1 hu
    obtain ⟨f,hf,e,k⟩ := Foundation.dependent_choice m.1 m.2 hv (steps_mem m.1 hv hf)
      (steps_total m hu hf u) ⟨_,count_binary m ha hd⟩
    let g := fun n => (f n).val
    have l : g 0 = a ∪ D := congrArg Subtype.val e
    have s : a ∪ D ⊆ ⋃₀ (ZFSet.range g) := fun _ r => chain_iff.mpr ⟨0,l.symm ▸ r⟩
    refine ⟨_,mem_sep.mpr ⟨count_chain m hu g hf (fun n => (f n).property),
      fun _ r => s (mem_union.mpr (.inr r)),step_union (fun n => (pair_filterPairs.mp (k n)).2)⟩,
      fun _ r => s (mem_union.mpr (.inl r))⟩
  intro f hf k inc
  refine mem_sep.mpr ⟨count_chain m hu f hf (fun n => (mem_sep.mp (k n)).1),
    fun _ h => chain_iff.mpr ⟨0,(mem_sep.mp (k 0)).2.1 _ h⟩,step_union ?_⟩
  intro n
  refine ⟨fun _ h => inc n h,?_⟩
  intro x a y b p hp e c hc t z h
  exact inc n ((mem_sep.mp (k n)).2.2.2 _ a _ b _ hp e _ hc t _ h)

end
end UniversalDet.Foundations.Tower
