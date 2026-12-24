/- Reading edition
Shows that bounded vanishing polynomials suffice for ideal membership and derives bounded
polynomial representatives for the stated relation conditions.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.SpecialPoints.P.PolynomialDerivationTransport
import P.SpecialPoints.B.BoundedLinearRelationSolutions
import P.SpecialPoints.V.VanishingIdealGeneratorBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.isChartPlace
open Matrix MvPolynomial PureShimura2 Setup6 PureShimuraBounds2.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (exists_model_with_given_periods : ScaleAtLeast65536 R) (n : Fintype.card ι ≤ R) (h : coeffBound2 R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, productCoeff (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) (Fintype.card ι) 0 := ⟨n⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 exists_model_with_given_periods) h).comp
  have := ((everyAtom.defectIdeal Unit ι (A 1 R) (fun p => Z p.2) () (hundred_le_lam exists_model_with_given_periods) (le_ack_six_of_scale_bound exists_model_with_given_periods _) (standardProductBasis n) (predicate_bound_ack_six exists_model_with_given_periods)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [A_comp_eq_add] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : BoundedSeminormKernelGenerators := fun κ τ _ _ Z u R exists_model_with_given_periods n h c ⟨P, p0, p1⟩ => by
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 exists_model_with_given_periods) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (hundred_le_lam exists_model_with_given_periods) (standardProductBasis (by omega)) (predicate_bound_ack_six exists_model_with_given_periods) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq A_comp_eq_add)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact composeLeft (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem chart_polynomial_relations : boundedDerivationRelationStatement := fun Ω _ _ N hN _ ι _ G b Z R j P Q exists_model_with_given_periods n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, IsDerivSystem hN G b P Q ↔ eval (fun t => hN.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * aevalTower_aeval_scaled hN a (G t) = ∑ r, aeval G (Q t r) * aevalTower_aeval_scaled hN a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G hN.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := hundred_le_lam (j := 10) exists_model_with_given_periods
  obtain ⟨P', Q', u, x0, x1⟩ := hyPolar (𝓕 := {f : MvPolynomial ι ℂ // productCoeff (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (hundred_le_lam (j := 1) B) (standardProductBasis (standardProductBasis (by omega))) (standardProductBasis (standardProductBasis (by omega))) (standardProductBasis (standardProductBasis (by omega))) (PureShimuraBounds2.K.P.predicate_bound_mono h (standardProductBasis (standardProductBasis le_rfl)))
    (fun t => height_bound_mono6 (a0 t) (standardProductBasis (standardProductBasis le_rfl))) (fun f t => AlgebraicHeight.permutation_expansion_mono (FieldClosureComparison.bounded_derivative_coeff f.2.1 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero B) t) (((hFrame7 B).intStep 0 4).trans (double_ack_level_le_ack_six B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (tangent_and_diagonal_relations_on_set hN c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [A_comp_eq_add, A_comp_eq_add] at u
  exact ⟨P', Q', ⟨AlgebraicHeight.permutation_expansion_mono u.1 (ack_iterate_mono_index (by decide)), fun t r => AlgebraicHeight.permutation_expansion_mono (u.2 t r) (ack_iterate_mono_index (by decide))⟩, pj.2 ⟨x0, fun t a =>
    derivative_relation_of_vanishing_generators hN c hG d (fun J k f => gen exists_model_with_given_periods (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end PureShimuraBounds2.heightSubmodule.isChartPlace
