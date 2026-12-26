/- Reading edition
Builds a bounded specialization of a finitely generated field by combining integrality of
scaled coordinates, polynomial expressions for transcendental generators and injectivity
of evaluation on small-height elements.
-/

import P.SpecialPoints.A.AlgebraicPointsAndHeightTransfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds2.EffectiveResidueSeparation
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H PureShimura2.H.HeightBoundedAlgebraics
open GrowthBounds hiding permutation_expansion_mono
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness polyEval2 rat_poly_eval_eq_aeval polyEval_mem_of_gens_mem
attribute [local irreducible] GrowthBounds.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : integralClosureSubring T →+* ℂ} {S : Fin m → ℂ}

theorem minpoly_nat_degree_le_finrank_of_mem {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem succ_mul_le_tower_one (hX : GrowthBounds.ScaleAtLeast65536 X) : (X + 1) * X ≤ E 1 X := tower_bound_of_le hX
theorem weight_le_finrank_adjoin (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    indexWeight T (N * ξ i) ≤ Module.finrank (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := finiteDimensional_adjoin_range (K := baseKernel T) ξ
  have q := IntermediateField.subset_adjoin (baseKernel T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (baseKernel T) (Set.range ξ) = F at *
  exact minpoly_nat_degree_le_finrank_of_mem (K := baseKernel T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem model_scaled_coord_integral (hX : GrowthBounds.ScaleAtLeast65536 X) (M : ImportedModel S X Z T ξ ev N) (i : Fin m) : Condition T (N * ξ i) (E 1 X) :=
  Condition.mono (block_statements_of_torsion_inputs (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (weight_le_finrank_adjoin M.basis i) M.rank)) (succ_mul_le_tower_one hX)
theorem exists_poly_expressing_basis (M : ImportedModel S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, Height3.productCoeff f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, rename_bound _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem tower_one_le_nested_bound {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (E_mono 1 h).trans ((E_comp _ _ _).trans_le (E_mono_index ?_ _))
  rw [mul_add_one]; omega
theorem eq_zero_of_val_eq_zero_small {k : ℕ} (hX : GrowthBounds.ScaleAtLeast65536 X) (M : ImportedModel S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : Condition T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  eq_zero_of_independent_values ((hX.E 1).E i) (indep_mono3 M.indep (by rw [E_comp, E_comp]; exact E_mono_index (by omega) _)) a h
theorem exists_good_specialization {s : κ → ℂ} {ξ : κ → L} (hX : GrowthBounds.ScaleAtLeast65536 X) (hT : IsTranscendenceBasis ℚ T) (hPos13 : 0 < N) (hNPos4 : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, Condition T (N * ξ i) X) (right_base_of_compatible_forms : ∀ i, ∃ f : MvPolynomial κ ℤ, Height3.productCoeff f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, Condition T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, Condition T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ BoundedSpecialization2 s G pt X Z := by
  obtain ⟨j, hj⟩ := hInfStep hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (intPolyEval ξ).range := fun i => let ⟨f, _, b⟩ := right_base_of_compatible_forms i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, Condition ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := right_base_of_compatible_forms i
    rw [← b]; exact integral_of_bounded_poly hX a
  have rel : ∀ f : MvPolynomial κ ℤ, Height3.productCoeff f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    change_support_weight_bound hX (fun a h => g' a (((h.up 1).up 1).up 1)) c hPos13 hNPos4 int
  have alg : ∀ P : MvPolynomial κ ℂ, productCoeff X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    eval_eq_zero_of_specialization_eq_zero hX c hPos13 hNPos4 int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, hPos13, fun i => (int i).mem_of_mem_polyImage, p1⟩, ev, rfl, ⟨r1, hNPos4⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem bounded_specialization_exists : boundedSpecializationExists := by
  intro κ _ s k R hR c
  replace hR : GrowthBounds.ScaleAtLeast65536 R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, hNSpec, hNBound, hNAux, M⟩ := exists_model_for_points _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono hNBound
  have b : 2 ^ X ≤ E 1 X := le_E_one_of_Le h₀ (Le.pow (j := 97) .discriminant_estimates_le_bound (.pairSub le_rfl))
  have l := hNBound.trans (le_E 1 X)
  have hIterE : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [E_comp]
  obtain ⟨G, pt, q, g⟩ := exists_good_specialization (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (hNSpec.trans (c.trans l))
    (c.trans l) (fun i => model_scaled_coord_integral h₀ M (e i)) (fun i => (exists_poly_expressing_basis M e i).imp fun _ h => ⟨permutation_expansion_mono h.1 (le_E 1 X), h.2⟩)
    (_root_.funext fun i => (M.ev_eq_matrix_expression (e i)).trans (congrArg s (e.symm_apply_apply i))) (eq_zero_of_val_eq_zero_small h₀ M (Nat.le_add_right k 5))
    fun a h => eq_zero_of_val_eq_zero_small h₀ M (i := 4) (by omega) a (h.mono hIterE.le)
  exact ⟨G, pt, _, l, tower_one_le_nested_bound c hNAux, q.le.trans (hNSpec.trans c), g⟩

end PureShimuraBounds2.EffectiveResidueSeparation
