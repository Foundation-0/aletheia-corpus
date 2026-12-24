/- Reading edition
Proves a recursive step for a field extension from Jacobian-normalized derivations, a
lower comparison and regular elements, and assembles the corresponding framework
statement.
-/

import P.UniformPoints.B.BoundedFieldRegularSections
import P.AdditionalResults.G.GradedHilbertDegreeBounds
import P.UniformPoints.C.ComputableSizeAndBasisLemmas

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FieldDescentRecursion
open MvPolynomial Set IntermediateField GT UniformBounds2.GradedDegreeBounds
open Coordinates4 (Qbar)

theorem grading_rep (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : UniformBounds2.FinitenessOverClosure K R) (fr : UniformBounds2.GridBoundary F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : Regular2 D m s) (hw : ∀ i, Regular2 D m (s * w i)) (top : adjoin K (range w) = ⊤) : recursiveStep δ F L := by
  have htPos2 := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := htPos2 ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', hDSpec, -⟩ := (hDualDerivations F L f _ (j ∘ z) (vertexProduct j b fr.2)).1
  have e := hDerivationBaseChange K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ hDSpec
  have mem : ∀ g, Regular2 D m g → j g ∈ UniformBounds2.inWidth D' m := fun g h => e.ge (Submodule.subset_span ⟨g, BoundedFieldRepresentations.mem_cubicResidual_of_regular h, rfl⟩)
  have hjsNeZero : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, hDivBound, hDegBound⟩ := BoundedFieldRepresentations.level2 m0 ((derivation_space_properties_proof F L f _ _ D' hDSpec m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, hjsNeZero⟩,
    isAlgebraic_of_eq_top (top_le_iff.1 (htPos2.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ hjsNeZero, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, hDivBound.trans le, hDegBound⟩

theorem recursive_step_statement_of_inputs (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.RecursiveStepStatement := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, hDeltaGrowth, hδ⟩ := size
  refine ⟨_, one2 cG hDeltaGrowth, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du hDual hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have hSuccLe : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ Regular2 D m g := Set.ext_iff.1 hψ
  obtain ⟨hDim, f1⟩ := fg_and_adjoin_span_ratios ht
  obtain ⟨s, hs, s0, w, hw, hwSpan, top⟩ := gen hn.1 b hDim (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, hEFin⟩ := copyIndex K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', hEPrime, mE'⟩ := exists_prime_field_copy (k := Qbar) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 K R hDim Qbar
  have htPos2 := up j fr.1 top
  have f : (⊤ : IntermediateField Qbar L).FG := htPos2 ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : recursiveStep (δ σ) Qbar (⊤ : IntermediateField Qbar L) := grading_rep hDualDerivations hDerivationBaseChange derivation_space_properties_proof
    ((((topEquiv (F := Qbar) (E := L)).symm : L →ₐ[Qbar] (⊤ : IntermediateField Qbar L)).restrictScalars K).comp j) ge
    ⟨up _ (fg_top_subtype f).2 fr.1, (topEquiv (F := Qbar) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have hAlgIndep := algebraicIndependent_base_change (F := Qbar) j hwSpan
  obtain ⟨a, c, hBoundedData, hDerivSum, hFactorEq, nb⟩ := hermitianDomain2 hn.1 hSuccLe (j ∘ w) htPos2 hAlgIndep
  refine exists_isHomogeneous_aeval_ne_zero_vanishing_on_zeros j (hBaseChange.1 K Qbar L R j hDim ge fr).2.1 (fun j => {g | Regular2 D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => mul_monomial_form O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw hAlgIndep hDual
    fun P₀ hP0 g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un Qbar (δ σ) (n + 1) hSuccLe ∅ algebraicIndependent_empty E' (hEPrime.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact hP0.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, hBoundedData, hDerivSum, hFactorEq, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (hEFin (y i))⟩⟩
end UniformPoints2.FieldDescentRecursion
