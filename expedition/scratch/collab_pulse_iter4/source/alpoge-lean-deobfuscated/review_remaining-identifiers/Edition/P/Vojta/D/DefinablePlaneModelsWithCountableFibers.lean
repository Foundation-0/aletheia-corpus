/- Reading edition
Combines bounded polynomial representations, definable place evaluations and countability
arguments to obtain definable existential curve conditions with countable fibers.
-/

import P.Vojta.C.CurveFrameRulesAndAssemblyStatements
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.Vojta.PlaneModelFibers

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem box_injective : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def boxPoly (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem coeff_box_poly2 (a : Box n → k) (t : Box n) : (boxPoly a).coeff (box t) = a t := by
  simp [boxPoly, coeff_monomial, box_injective.eq_iff]

theorem aeval_box_polynomial (a : Box n → k) (z : Fin 2 → K) :
    aeval z (boxPoly a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [boxPoly, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem box_poly_ne_zero {a : Box n → k} (h : a ≠ 0) : boxPoly a ≠ 0 := fun e =>
  h (funext fun t => by rw [← coeff_box_poly2 a t, e]; rfl)

theorem imported_model_of_bounded_plane_presentation {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurveData.IsBoundedPlanePresentation n z G) :
    ImportedModel (fun t : Box n => G.coeff (box t)) z := by
  have e : boxPoly (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact coeff_box_poly2 _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (exists_box_eq m (le 0) (le 1))
      rw [this, boxPoly, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← aeval_box_polynomial, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [boxPoly]

def EnumeratesPlacesWithValues (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → Place5 k K) : Prop :=
  Set.range Q = progressionPlaces X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem countable_projection_of_countable_fibers {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem countable_tuples_with_range {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : GaussianRayAgreement}

theorem sub2 {W W' : Γ.P → Type} {y} (h : IsDefinableFamily Γ W y) (e : ∀ π, W' π → W π) :
    IsDefinableFamily Γ W' fun π x j => y π x (e π j) := IsDefinableFamily.intro fun _ ρ j => h.pullback4 ρ fun π => e _ (j π)

theorem pull {C X s b} (h : BasePointFreePencilTrick Γ C X s b) (ρ : Hom Γ' Γ) : BasePointFreePencilTrick Γ' (ρ.pullback5 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.components2, h.parameterCoords.pull ρ⟩

theorem few_optimal_box {P : Type} [HasSize P] {n : P → ℕ} (h : ShiftChainCondition n) : IsAdmissible8 fun π => Box (n π) :=
  (IsAdmissible8.fin (h.add (.const 1))).abelianProd (IsAdmissible8.fin (h.add (.const 1)))

variable (gadget : EffectiveFormInputs)
include gadget

theorem definable_place_enumeration (wl : CurveDefinabilityRules) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : BasePointFreePencilTrick Γ C X s b) (hL : ShiftChainCondition L) (hM : ShiftChainCondition M)
    (hξ : IsDefinableFamily Γ (fun π => Fin (M π)) ξ) (hQ : uniformlyDefinablePlaces Γ C (fun π => Fin (M π)) Q) :
    UniformlyDefinable Γ fun π x => EnumeratesPlacesWithValues (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  gadget.defs.and (wl.progressionPlaces h hL hM hQ) (gadget.defs.forallIndex (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => gadget.liftData5.eq (hξ.pullback4 ρ j) (gadget.pl.val (h.cur.pull ρ) (hQ.pullback4 ρ j) (h.x.pull ρ)))

theorem definable_place_value_table {C} {I J : Γ.P → Type} {A Q f} (h : UniformlyFilteredDefinable Γ C) (hI : IsAdmissible8 I) (hIndexJ : IsAdmissible8 J)
    (hA : IsDefinableFamily Γ (fun π => I π × J π) A) (hQ : uniformlyDefinablePlaces Γ C J Q) (hf : uniformlyDefinableFunctions Γ C I f) :
    UniformlyDefinable Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  gadget.defs.forallIndex (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.abelianProd hIndexJ)
    fun _ ρ j => gadget.liftData5.eq (hA.pullback4 ρ j)
      (gadget.pl.val (h.pull ρ) (hQ.pullback4 ρ fun π => (j π).2) (hf.pullback4 ρ fun π => (j π).1))

theorem uniform_box_bound_of_plane_model_fibers (wl : CurveDefinabilityRules) {P : Type} [HasSize P] {V κ : P → Type} {n : P → ℕ} (hn : ShiftChainCondition n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → PlaneCurveField → Prop)
    (hS : ∀ (Γ : GaussianRayAgreement) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, ShiftChainCondition ρ → IsDefinableFamily Γ (fun π => V (ρ π)) y →
      UniformlyFilteredDefinable Γ C → UniformlyDefinable Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, HasUniformBoxBound (a π) fun y => S π y C) :
    IsDefinableRelation V (fun π y => ∃ C : PlaneCurveField, C.HasBoundedRelation3 (2 * n π) ∧ ImportedModel (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, HasUniformBoxBound (a π) fun y => ∃ C : PlaneCurveField, C.HasBoundedRelation3 (2 * n π) ∧ ImportedModel (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : IsUniformCurveRelation ((GaussianRayAgreement.base_proof P).adjoinCoordinates V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.components2 ((gadget.defs.var (Γ := .base_proof P) V).pull ρ) hC
  refine ⟨gadget.cur.ex (Γ := (GaussianRayAgreement.base_proof P).adjoinCoordinates V)
    (R := fun π x C => ImportedModel (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((ShiftChainCondition.const 2).mul hn)
    fun Γ ρ C hC => gadget.defs.and (wl.model hC (hn.comp ρ.components2)
      (sub2 ((gadget.defs.var (Γ := .base_proof P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := gadget.cur.list _ (box_poly_ne_zero h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aeval_box_polynomial _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end ArithmeticCore.Vojta.PlaneModelFibers
