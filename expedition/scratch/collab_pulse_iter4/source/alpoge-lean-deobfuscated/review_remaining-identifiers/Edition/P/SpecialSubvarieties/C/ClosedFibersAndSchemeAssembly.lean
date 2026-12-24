/- Reading edition
Shows that the vanishing locus of a rank-bounded integral polynomial family is closed,
then combines many structural inputs to derive the final scheme-level statement for a
given scheme.
-/

import P.SpecialSubvarieties.O.OptimalCountsFromVanishingBounds
import P.SpecialSubvarieties.L.LeastSpecialContainersAtZero
import P.SpecialSubvarieties.P.ProductsOfDefinableSubvarieties

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.OptimalSubvarietyBounds
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial
open Siegel2.F (coordForm)
open ZilberPink3 (RankPresentation StepFiber)
open PureShimuraBounds2 (A)

theorem stepFiber_closed_of_rank_presentation {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : RankPresentation R 𝒢) :
    Siegel2.F.Closed2 Y (coordForm θ) (StepFiber Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem scheme_conclusion_of_branch_inputs (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (am : ExpansionContextExists) (fx : GrowthBounds.IsTrivialOn) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (scale2 : PureShimuraBounds2.U.auxiliaryStatement2) (slotDegree : ProductClosedTransfer) (lm : RationalPeriodMapEventually) (projectiveNumerator : ProductOptimalTransfer)
    (hLocalInput12 : KeyVanishingStatement) (S : Scheme2) (zp : SpecialSetConclusion S) : optimalBoundsExist S := fun g r M B h => by
  obtain ⟨𝒯, hModWitness⟩ := h.mod
  obtain ⟨b₀, d⟩ := exists_coordinate_relation_bound fx hModWitness (top a t l1 h)
  have k : ∀ j, ∃ isSpecial neighborhood, PowerOfTwoConstraints (B.X r) (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) (SpecialSet2 M ⊥) (uniformAuxiliaryCoordinateData M ⊥) j ((g + r) ^ 2 + B.E.n) isSpecial neighborhood ∧ ∀ R, ∃ c,
      ∀ 𝒢, RankPresentation R 𝒢 → OptimalCountBound2 (BoxCombinatorics.piPower j (B.X r)) (BoxCombinatorics.scale2 (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) isSpecial c
        (StepFiber (BoxCombinatorics.piPower j (B.X r)) (BoxCombinatorics.scale2 (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := scale2 B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := MixedShimura2.EventuallyOnPositiveMultiples.conj2 (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.level2.1 m0
    have hMulRight := h.level2.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' hMulRight (r * j) B' _ _ _ ((S.C B'.D).base _ m hMulRight).1
    obtain ⟨c, hWitness, hWitnessBound⟩ := h'.level2.2.2.1
    obtain ⟨⟨hFirstHeightBound, hSecondHeightBound⟩, -⟩ := a.b.hDefMatrix _ (r * j) _ c hWitness hWitnessBound
    obtain ⟨𝒟, ε, -, q⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family a.l.hMatrixInput (a.b.hMLeB2 _ _ _ c hWitness hWitnessBound) hSecondHeightBound
    have u : coordForm (stateAt (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = coordForm (stateAt (MixedShimura2.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      MixedShimura2.periodMatrix3.homogeneous_forms_eq_of_reindex (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : Siegel2.F.OptFinite2 (B'.X (r * j)) (coordForm (stateAt 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (SpecialSet2 (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 hMulRight B'
    rw [u] at z
    obtain ⟨hModLeft, hModWitness2⟩ := h'.mod
    obtain ⟨hStepLeft, hStepRight⟩ := BoxCombinatorics.exists_importedModel_piPower hModWitness j
    obtain ⟨x1, hNumerator⟩ := projectiveNumerator g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : RankPresentation R 𝒢) => optimal_bound_of_finite (SpecialSet2 := isProductSpecial e M) fx hStepRight (((finite_optimal_of_closed fx hModWitness2 z
      ((slotDegree g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (stepFiber_closed_of_rank_presentation i))).image (down2 e M)).subset fun W w =>
        (hNumerator _ W (stepFiber_closed_of_rank_presentation i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := MixedShimura2.periodMatrix3.box (Fin 0 ⊕ (Fin j → MixedShimura2.PreservesUpper g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => optimal_count_bound_mono (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose isSpecial neighborhood k c k' using k
  obtain ⟨b, hContainsSpecialLinear, hIndexCardLeB, hBaseLeB, hConstructionSizeLeB⟩ : ∃ b, PureShimuraBounds2.ScaleAtLeast65536 b ∧ Fintype.card (MixedShimura2.PreservesUpper g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), derive_level_vanishing_bound fx _ _ _ _ 𝒯 _ b _ hModWitness (top a t l1 h) hContainsSpecialLinear hIndexCardLeB (ZilberPink3.A.CoordinateRelationDegreeBound.mono d hBaseLeB) f1
    (fun x => (ackIterate_mono (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (hLocalInput12 _ _ _ _ 𝒯 _ _ b C hModWitness (special_closure_bot a t l1 h) (auxiliary_special_closure_bot a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) hContainsSpecialLinear hIndexCardLeB c1 fun R j l => ⟨isSpecial j, neighborhood j, ⟨(k j).sub, (k j).left_independent_input_proof,
        fun Y Z p hUpLeft hUpRight T hTLower hTUpper => ((k j).up Y Z p hUpLeft hUpRight T hTLower hTUpper).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 hConstructionSizeLeB) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => optimal_count_bound_mono (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end ShimuraComponentBounds.OptimalSubvarietyBounds
