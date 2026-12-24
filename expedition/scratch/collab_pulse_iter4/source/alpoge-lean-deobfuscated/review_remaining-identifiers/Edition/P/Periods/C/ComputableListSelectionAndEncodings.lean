/- Reading edition
Proves that greedy list selection is computable and retains representatives of discarded
elements, and transports period polynomial encodings across isomorphisms.
-/

import P.Periods.E.EffectivePeriodEncodingIsomorphism
import P.Periods.C.ComputableAbelianVarietyListings

namespace PeriodLatticeRealization

open AbelianVarietyGalois

section
variable {X : Type} (T : X → X → Bool)

def dedupByRelation (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem greedy_selection_spec (l : List X) : (dedupByRelation T l).Sublist l ∧ ((dedupByRelation T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ dedupByRelation T l ∨ ∃ y ∈ dedupByRelation T l, T x y = true := by
  induction l with
  | nil => simp [dedupByRelation]
  | cons a l ih =>
    have e : dedupByRelation T (a :: l) = bif (dedupByRelation T l).any (T a) then dedupByRelation T l else a :: dedupByRelation T l := rfl
    cases h : (dedupByRelation T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem computable_list_any {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (Computable2.tailComplementSum.toPaired .snd))
  refine (Computable2.tailComplementSum.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (Computable2.tailComplementSum.cond2 c (.const true) (Computable2.tailComplementSum.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem computable_greedy_selection {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => dedupByRelation (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := Computable2.tailComplementSum.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (Computable2.tailComplementSum.toPaired .fst).pair ((Computable2.tailComplementSum.toPaired (Computable2.tailComplementSum.snd .fst)).pair .snd)
  have d := computable_list_any (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (Computable2.tailComplementSum.toPaired .snd) k
  exact (Computable2.tailComplementSum.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (Computable2.tailComplementSum.cond2 d k c) (.const [])).of_eq fun _ => rfl

end

open private importedCharts.comap2 importedCharts.has_chart_coordinates_comap_iff from P.Periods.P.PeriodEquivalenceAndProjectivePresentations in
open CategoryTheory in
theorem QuotientRepresentation.of_isomorphic {K : ComplexSubfield} {x : VarietyEncoding} {A B : AbelianVariety3 K} (h : QuotientRepresentation x B) (i : Isomorphic2 A B) :
    QuotientRepresentation x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : GeometricPoint2 A, (φ P).schemeHom = P.schemeHom ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, importedCharts.comap2 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [importedCharts.has_chart_coordinates_comap_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (importedCharts.has_chart_coordinates_comap_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (importedCharts.has_chart_coordinates_comap_iff c f _ y).2 ?_⟩
    have : P.schemeHom = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end PeriodLatticeRealization
