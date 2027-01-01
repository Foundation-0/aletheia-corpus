import Comparison.Uncollapsed

/-! Mitchell comparison for uniform normal measures. The only input
to the converse beyond ZF is linearity on this one pair. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


def trims (L F i B : Z) := (∀ x ∈ B, x ∈ i) ∧ ∃ T ∈ L, pair i T ∈ F ∧ B ∈ T

theorem Ketonen.mitchell (k : Ketonen D I U V) (m : ModelsZF D) (hi : I ∈ D) (o : I.IsOrdinal)
    (u : IsMeasure D I U) (v : OrdNormal D I V) : Mitchell D I U V := by
  obtain ⟨F,hf,fn,tests⟩ := k
  let L := measures D I
  have hx : powers D I ∈ D := m.power _ hi
  have p : Definable (α := Fin 2) (fun _ t => trims (t 0) (t 1)) := by
    intro β g i B; unfold trims; firstOrder
  obtain ⟨G,hg,gn,g⟩ := section_graph m hi hx (@p) (v := ![L,F])
    (by intro i; fin_cases i; exact measures_internal m hi; exact hf)
  let C := powers D (powers D I)
  have r : Rep D I C G := ⟨m.power _ hx,hg,gn⟩
  have eq (A : Z) (h : A ∈ powers D I) : test I C G A = test I L F A := by
    ext i
    by_cases t : i ∈ I
    · obtain ⟨T,ht,e⟩ := (isFunc_iff.mp fn).2.2 _ t
      have b : A ∩ i ∈ powers D I := mem_powers.mpr
        ⟨m.intersection (mem_powers.mp h).1 (m.trans _ hi t),
          fun _ j => (mem_powers.mp h).2 (mem_inter.mp j).1⟩
      change i ∈ test I (powers D (powers D I)) G A ↔ i ∈ test I (measures D I) F A
      rw [test_iff gn (g i t),test_iff fn e,mem_sep,and_iff_right b]
      constructor
      · rintro ⟨_,Y,_,z,a⟩
        exact (fn.2 _ t).unique z e ▸ a
      · exact fun l => ⟨fun _ z => (mem_inter.mp z).2,_,ht,e,l⟩
    exact iff_of_false (fun l => t (mem_sep.mp l).1) (fun l => t (mem_sep.mp l).1)
  refine ⟨_,_,r,?_⟩
  intro K f a
  have member (A : Z) (h : A ∈ powers D I) (z : CutClass V f A) : Belongs V f G ↔ A ∈ U := by
    rw [z.test_iff m hi v.toIsMeasure (mem_powers.mp h).1 a r,eq A h,tests A h]
  constructor
  · intro b
    have sub : ∃ S ∈ V, ∀ i ∈ S, ∀ x, pair i x ∈ f → x ⊆ i := by
      obtain ⟨S,s,q⟩ := b
      refine ⟨_,s,?_⟩
      intro i e x l
      exact (mem_sep.mp (q i e _ l _ (g _ ((v.toIsMeasure.parts s).2 e)))).2.1
    obtain ⟨A,h,z⟩ := v.collapse m hi o a sub
    exact ⟨_,(member _ h z).mp b,z⟩
  · rintro ⟨A,h,z⟩
    exact (member _ (u.onAlgebra h) z).mpr h

theorem mitchell_iff (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : OrdNormal D I V) :
    Mitchell D I U V ↔ Ketonen D I U V := by
  refine ⟨fun h => ?_,fun k => k.mitchell m hi o u v⟩
  have r := h.reduces m hi u v
  have ne : U ≠ V := by
    rintro rfl
    exact no_reduction m o u r
  exact (compare m dc ta hi o u v.toIsMeasure ne).resolve_right
    (fun k => no_reduction m o u (r.trans m hi o (k.reduces m hi)))

theorem WellOrdered.restrict {P Q : Z → Prop} {E R : Z → Z → Prop}
    (p : WellOrdered P E) (sub : ∀ U, Q U → P U)
    (eq : ∀ U V, Q U → Q V → (R U V ↔ E U V)) : WellOrdered Q R := by
  obtain ⟨⟨a,b,c⟩,d⟩ := p
  refine ⟨⟨fun U u h => a _ (sub _ u) ((eq _ _ u u).mp h),?_,?_⟩,?_⟩
  · intro U V T u v t e f
    exact (eq _ _ u t).mpr (b _ _ _ (sub _ u) (sub _ v) (sub _ t)
      ((eq _ _ u v).mp e) ((eq _ _ v t).mp f))
  · intro U V u v ne
    exact (c _ _ (sub _ u) (sub _ v) ne).imp (eq _ _ u v).mpr (eq _ _ v u).mpr
  · intro S k ne
    obtain ⟨U,u,e⟩ := d S (fun _ t => sub _ (k _ t)) ne
    exact ⟨_,u,fun V v => (e _ v).imp_right (eq _ _ (k _ u) (k _ v)).mpr⟩

theorem mitchell_order (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) : WellOrdered (OrdNormal D I) (Mitchell D I) :=
  (ketonen_order m dc ta hi o).restrict (fun _ u => u.toIsMeasure)
    (fun _ _ u v => mitchell_iff m dc ta hi o u.toIsMeasure v)

theorem mitchell_cardinals (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ∀ κ : Ord, CardinalIn D κ →
      WellOrdered (OrdNormal D κ.toZFSet) (Mitchell D κ.toZFSet) :=
  fun _ h => mitchell_order m dc ta h.1 (isOrdinal_toZFSet _)

end
end UniversalDet.TA
