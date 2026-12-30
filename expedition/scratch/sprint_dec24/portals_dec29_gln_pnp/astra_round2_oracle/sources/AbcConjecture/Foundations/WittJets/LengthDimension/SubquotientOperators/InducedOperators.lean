module

public import AbcConjecture.Foundations.HadamardValuedLattices
import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.Powers
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.Endomorphisms
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.SubquotientOps
open FiniteLengthSystem PP

variable {R : Type} [CommRing R]

section System
variable {M : PP.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem exists_congrGraph (t : Matrix κ κ M.defEnd) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - actEnd t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.comapMat (Matrix.fromCols (-t) 1)).comap
    (sel R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.mem_comap_selection_iff.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [actEnd_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem exists_sqMat (hBA : B ≤ A) (t : Matrix κ κ M.defEnd) (hA : A.mapMat t ≤ A) (hB : B.mapMat t ≤ B) :
    ∃ g : (PP.sq A B hBA).defEnd, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨actEnd t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (PP.sq A B hBA).W :=
    Submodule.mapQ _ _ ((actEnd t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := exists_congrGraph t B
  have rows : B.rows (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.mem_rows.1 hx _) (hB ⟨_, Sub.mem_rows.1 hx _, rfl⟩))
  have lift : sqLift (sqRes hBA X) = X ⊓ A.rows _ := by
    rw [sqLift_sqRes, sup_eq_left.2 (le_inf rows (TateTwistSubquotients.rows_mono hBA))]
  refine ⟨⟨g, _, (sqRes hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := ChainGraded.exists_rep (hBA := hBA) y
  refine (ChainGraded.mk_mem_iff (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.mem_rows.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨actEnd t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : FiniteLengthSystem.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev cls (x : a.1) : (M.subquotientSystem b a h).toPP.W := Submodule.Quotient.mk x

theorem cls_eq_zero {x : a.1} : cls h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem mem_subquotientRestrict {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.subquotientSystem b a h).toPP.W} :
    y ∈ (subquotientRestrict h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => cls h x := by
  have key : ∀ x : a.1, (fun _ => cls h x) ∈ (subquotientRestrict h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (ChainGraded.mk_mem_iff (hBA := h) (S := subquotientRestrict h Unit S) fun _ => x).trans
      ((TateTwistSubquotients.mem_above (T := subquotientRestrict h Unit S) (x := x.1)).symm.trans ?_)
    rw [TateTwistSubquotients.above_subquotientRestrict, Sub.pow_unit, Sub.pow_unit, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => cls h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def Induces (f : M.toPP.defEnd) (g : (M.subquotientSystem b a h).toPP.defEnd) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (cls h x) = cls h y

theorem exists_induces (f : M.toPP.defEnd) (ha : a.mapEnd f ≤ a) (hb : b.mapEnd f ≤ b) : ∃ g, Induces h f g := by
  have act : ∀ x : Unit → M.toPP.W, actEnd (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [actEnd_apply]
  obtain ⟨g, hg⟩ := exists_sqMat h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (cls h) (Subtype.ext ((act x.1).trans e)))⟩

theorem subquotient_end_ext {g g' : (M.subquotientSystem b a h).toPP.defEnd} (e : ∀ x, g.1 (cls h x) = g'.1 (cls h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem induces_algebraMap (r : R) : Induces h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace Induces
variable {h} {f f' : M.toPP.defEnd} {g g' : (M.subquotientSystem b a h).toPP.defEnd}

theorem apply (hg : Induces h f g) (ha : a.mapEnd f ≤ a) (x : a.1) :
    g.1 (cls h x) = cls h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem unique (hg : Induces h f g) (hg' : Induces h f g') (ha : a.mapEnd f ≤ a) : g = g' :=
  subquotient_end_ext h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : Induces h f g) (hg' : Induces h f' g') (ha' : a.mapEnd f' ≤ a) : Induces h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : Induces h f g) (hg' : Induces h f' g') (ha : a.mapEnd f ≤ a) (ha' : a.mapEnd f' ≤ a) :
    Induces h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem mapEnd_subquotientRestrict (hg : Induces h f g) (ha : a.mapEnd f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (subquotientRestrict h Unit S).mapEnd g = subquotientRestrict h Unit (S.mapEnd f) := by
  have hfS : S.mapEnd f ≤ a := ((Sub.gc_mapEnd f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_subquotientRestrict h hS).1 hz
    exact (mem_subquotientRestrict h hfS).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (mem_subquotientRestrict h hfS).1 hy
    exact ⟨_, (mem_subquotientRestrict h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem eq_zero_iff (hg : Induces h f g) (ha : a.mapEnd f ≤ a) : g = 0 ↔ a.mapEnd f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (cls_eq_zero h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => subquotient_end_ext h fun x => (hg.apply ha x).trans ((cls_eq_zero h).2 (l ⟨x.1, x.2, rfl⟩))
end Induces

end AbcFoundations.WittJets.AutomorphicFormDictionary.SubquotientOps
