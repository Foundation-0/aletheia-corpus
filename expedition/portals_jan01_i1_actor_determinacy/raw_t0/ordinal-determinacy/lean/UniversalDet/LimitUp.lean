import UniversalDet.LimitLegal

/-!
# Upward transfer of the structural order laws

Closure and homogeneity are interpreted in the indicated ground.
The projected meet property and the restriction calculation are
first-order assertions about the two set orders.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D E P R A B : Z} {π : Z → Z} {i : Ord}

theorem empty_image (e : Map D E π) : π ∅ = ∅ := by
  have h : (0 : Ord).toZFSet ∈ D :=
    e.left _ e.omega (Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos)
  simpa only [e.zero,Ordinal.toZFSet_zero] using e.ord h

theorem laws_code : Expressible (fun _ (v : Fin 2 → Z) => Laws (v 0) (v 1)) := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => Thin (v 1) (v 0) ∧
      (∀ p ∈ v 0, relates (v 1) p p) ∧ ∀ p ∈ v 0, ∀ q ∈ v 0, ∀ t ∈ v 0,
        relates (v 1) p q → relates (v 1) q t → relates (v 1) p t) := by
    unfold Thin relates
    firstOrder
  obtain ⟨φ,h⟩ := c
  refine ⟨φ,fun W tr u v hv => (h W tr u v hv).trans ?_⟩
  dsimp only
  rw [thin_iff]
  exact ⟨fun ⟨sub,refl,hcRel⟩ => ⟨sub,refl,fun p q t a b => hcRel _ (pair_mem_prod.mp
    (sub a)).1 _ (pair_mem_prod.mp (sub a)).2 _ (pair_mem_prod.mp (sub b)).2 a b⟩,
    fun ⟨sub,refl,hcRel⟩ => ⟨sub,refl,fun _ _ _ _ _ _ => hcRel _ _ _⟩⟩

theorem inner_hom_code : Expressible (fun W (v : Fin 3 → Z) =>
    RelativeHomogeneous W (v 0) (v 1) (v 2)) := by
  unfold RelativeHomogeneous PrefixCompatible
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply perm_formula
  · firstOrder

theorem Basic.ascend (w : Basic D i P R) (e : Map D E π)
    (d : ModelsZF D) (hi : i.toZFSet ∈ D) : Basic E (up π i) (π P) (π R) := by
  have hp := w.base.conditions
  have hr := w.base.order
  have law : Laws (π P) (π R) := (e.finite laws_code (v := ![P,R])
    (by intro k; fin_cases k; exact hp; exact hr)).mp (laws w.base)
  refine ⟨law.order (e.elem.maps hp) (e.elem.maps hr),?_,?_,?_,?_⟩
  · have h := (e.top hp hr d.empty).mp w.top
    rwa [empty_image e] at h
  · have h : RelativeHomogeneous E (π P) (π R) (π {∅}) :=
      (e.finite inner_hom_code (v := ![P,R,{∅}]) (by
        intro k; fin_cases k; exact hp; exact hr; exact d.sing d.empty)).mp w.hom
    rwa [e.singleton d.empty (d.sing d.empty),empty_image e] at h
  · have t : Expressible (fun W (v : Fin 3 → Z) => Lists W (v 0) (v 1) (v 2)) := by
      unfold Lists Succ
      firstOrder
    have h : Lists E (π P) (π R) (π omegaZ) := (e.finite t (v := ![P,R,omegaZ])
      (by intro k; fin_cases k; exact hp; exact hr; exact e.omega)).mp (lists_iff.mpr w.closed)
    rwa [e.fix,lists_iff] at h
  · have t : Expressible (fun _ (v : Fin 2 → Z) =>
        ∀ p ∈ v 0, Stages.Tidy (v 1) p) := by
      apply Expressible.boundedAll
      apply Stages.tidy_code
    have h : ∀ p ∈ π P, Stages.Tidy (π i.toZFSet) p := (e.finite t (v := ![P,i.toZFSet])
      (by intro k; fin_cases k; exact hp; exact hi)).mp w.tidy
    rwa [e.ord hi] at h

theorem Nested.ascend (w : Nested i P R A B) (e : Map D E π)
    (d : ModelsZF D) (n : ModelsZF E) (hi : i.toZFSet ∈ D)
    (hp : P ∈ D) (hr : R ∈ D) (ha : A ∈ D) (hb : B ∈ D) :
    Nested (up π i) (π P) (π R) (π A) (π B) := by
  have hv : InModel D ![P,R,A,B] := by
    intro k; fin_cases k; exact hp; exact hr; exact ha; exact hb
  refine ⟨projects_iff.mp ((e.finite projection_code hv).mp (projects_iff.mpr w.proj)),?_,?_,
    (Successor.paste_transfer e hp hr ha hb).mp w.paste⟩
  · have t : Expressible (fun _ (v : Fin 4 → Z) =>
        ∀ p ∈ v 2, ∀ q ∈ v 2, relates (v 1) p q → relates (v 3) p q) := by
      unfold relates
      firstOrder
    exact (e.finite t hv).mp w.reflects
  · have t : Expressible (fun W (v : Fin 3 → Z) =>
        ∀ p ∈ v 0, ∃ q ∈ v 1, IsSlice W (v 2) p q) := by
      unfold IsSlice
      firstOrder
    have h : ∀ p ∈ π P, ∃ q ∈ π A, IsSlice E (π i.toZFSet) p q :=
      (e.finite t (v := ![P,A,i.toZFSet]) (by
        intro k; fin_cases k; exact hp; exact ha; exact hi)).mp
        (fun _ h => ⟨_,w.take _ h,(slice_iff d (d.trans _ hp h)).mpr rfl⟩)
    rw [e.ord hi] at h
    intro p h'
    obtain ⟨q,hq,s⟩ := h _ h'
    rwa [← (slice_iff n (n.trans _ (e.elem.maps hp) h')).mp s]

end
end UniversalDet.Limit.Family
