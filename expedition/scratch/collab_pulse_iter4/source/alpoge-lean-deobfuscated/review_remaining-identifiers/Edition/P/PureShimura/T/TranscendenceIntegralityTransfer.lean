/- Reading edition
Develops lemmas on lifted polynomial subrings, vanishing of polynomials on period-induced
sets, and integrality over coordinate fields, then assembles them to prove that chart
integrality follows from the model chart reduction bridge.
-/

import P.PureShimura.P.PolynomialSizeAndChartStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.F
open MvPolynomial W W.Closure4 A V K
open Siegel2.F (AlgNumbers)

variable {A τ : Type} {e k n : ℕ}
theorem lift_subring_of_support_subset {H G : MvPolynomial (Option τ) ℂ} (h : polynomialGrowthLiftSubring k n H) (s : G.support ⊆ H.support) (o : G.coeff (Finsupp.single none n) = 1) :
    polynomialGrowthLiftSubring k n G := by
  classical
  have z : ∀ i m, ((optionEquivLeft ℂ τ H).coeff i).coeff m = 0 → ((optionEquivLeft ℂ τ G).coeff i).coeff m = 0 := fun i m => by
    simp only [optionEquivLeft_coeff_coeff]
    exact fun q => notMem_support_iff.1 fun t => mem_support_iff.1 (s t) q
  have a : (optionEquivLeft ℂ τ G).natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => MvPolynomial.ext _ _ fun m =>
    z i m (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.deg ▸ l)]; rfl)
  have b : (optionEquivLeft ℂ τ G).coeff n = 1 := MvPolynomial.ext _ _ fun m => by
    rw [coeff_one]
    split_ifs with q
    · rw [← q, optionEquivLeft_coeff_coeff, ← o]; congr 1
    · exact z n m (by rw [← h.deg, h.mon.coeff_natDegree, coeff_one, if_neg q])
  exact ⟨h.pos, fun μ m => h.hom (mem_support_iff.1 (s (mem_support_iff.2 m))),
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero a (b ▸ one_ne_zero), Polynomial.monic_of_natDegree_le_of_coeff_eq_one n a b⟩
theorem hSegment {Y : Set A} {s : A → Fin (e + 1) → ℂ} (h : IsNondegenerate2 Y s) (F : MvPolynomial (Fin e) ℂ)
    (z : ∀ x ∈ Y, s x 0 ≠ 0 → eval (extendProfiles (s x)) F = 0) : F = 0 := by
  obtain ⟨N, R, r⟩ := clear (K := ℂ) (X (0 : Fin (e + 1))) (fun i : Fin e => X i.succ) 1 F
  simp only [aeval_X, Pi.one_apply, pow_one, aeval_eq_eval] at r
  have := ((algebraicIndependent_iff2 (Y := Y) (u := s) (isWeightedHomogeneous_X ℂ 1)).2 (by simpa only [eval_X] using h)).eq_zero_of_aeval_eq_zero (X 0 * R)
    ((DFunLike.congr_fun (aeval_unique _) _).symm.trans (cayley_eq_iff.2 (by
      rintro _ ⟨x, m, l, rfl⟩
      rw [map_mul, eval_X]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun q => ?_)
      simp only [Pi.one_apply] at q ⊢
      rw [r _ q, funext fun i => mul_div_mul_left (s x (Fin.succ i)) (s x 0) (left_ne_zero_of_mul q)]
      exact mul_eq_zero_of_right _ (z x m (right_ne_zero_of_mul q)))))
  rw [(mul_eq_zero.1 this).resolve_left (X_ne_zero 0)] at r
  exact MvPolynomial.funext fun t => by simpa using (r (Fin.cons 1 t) one_ne_zero).symm
theorem exists_poly_of_isIntegral {x : Fin e → ℂ} {a : ℂ} (h : IsIntegral (codeBit_closed x) a) :
    ∃ R : Polynomial (MvPolynomial (Fin e) AlgNumbers), R ≠ 0 ∧ R.eval₂ (eval₂Hom AlgNumbers.subtype x) a = 0 := by
  let := (eval₂Hom AlgNumbers.subtype x).toAlgebra
  have l : codeBit_closed x ≤ (IntermediateField.adjoin AlgNumbers (Set.range x)).toSubfield := sup_le (fun c m => IntermediateField.algebraMap_mem _ (⟨c, m⟩ : AlgNumbers))
    (Subfield.closure_le.2 (IntermediateField.subset_adjoin _ _))
  have := IntermediateField.isAlgebraic_adjoin_iff.1 (IsIntegral.map_of_comp_eq (T := IntermediateField.adjoin AlgNumbers (Set.range x))
    (Subfield.inclusion l) (.id ℂ) rfl h).isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  exact IsAlgebraic.of_ringHom_of_comp_eq (aeval x).rangeRestrict (RingHom.id ℂ) this (AlgHom.rangeRestrict_surjective _)
    Function.injective_id rfl
theorem coordinate_height_transfer {Y : Set A} {a : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y : A} {H : MvPolynomial (Option (Fin (e + 1))) ℂ} (m : polynomialGrowthLiftSubring k n H)
    (h : ∀ j F, IsWeightedHomogeneous (optionWeights k) F j → ((∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (s y)) F = 0) ↔ H ∣ F))
    (v : zeroLocus4 Y (fun x (o : Option _) => o.elim (a x) (s x)) y) {Q : ℕ} (l : n * (k + 1) ≤ Q) : s y 0 ≠ 0 ∧ AlgebraicIndependent AlgNumbers (extendProfiles (s y)) ∧
      (IsIntegral (codeBit_closed (extendProfiles (s y))) (a y / s y 0 ^ k) → firstRadius Q (extendProfiles (s y)) (a y / s y 0 ^ k) ∧
        Int (Set.univ : Set Unit) AlgNumbers k (fun _ => a y / s y 0 ^ k) fun _ => (Fin.cons 1 (extendProfiles (s y)) : Fin (e + 1) → ℂ)) := by
  have i : IsNondegenerate2 Y s := fun j P p z => by
    have := map_dvd (optionEquivLeft ℂ _) ((h j _ (estimates6.weightedHomogeneous_aeval (fun o => isWeightedHomogeneous_X ℂ (optionWeights k) (some o)) p)).1 fun y q => by
      rw [eval_aeval13]; simpa using z y q)
    rw [show optionEquivLeft ℂ _ (aeval (fun o => X (some o)) P) = Polynomial.C P from DFunLike.congr_fun (algHom_ext
      (f := (optionEquivLeft ℂ _).toAlgHom.comp (aeval _)) (g := Polynomial.CAlgHom) (by simp)) P] at this
    exact Polynomial.C_eq_zero.1 (by_contra fun q => m.mon.not_dvd_of_natDegree_lt q (by simpa [m.deg] using m.pos) this)
  have s0 : s y 0 ≠ 0 := fun q => X_ne_zero 0 (i 1 _ (isHomogeneous_X ℂ 0) (by simpa using v.2 (X (some 0)) (by simpa)))
  have v' := v.isBetweenAt_of_affine (X (some 0)) X (optionWeights k) (by simpa) (Y' := {x ∈ Y | s x 0 ≠ 0}) (ω' := fun x o => o.elim (a x / s x 0 ^ k) (Fin.cons 1 (extendProfiles (s x))))
    ⟨v.1, s0⟩ fun x q => ⟨q.1, by simpa using q.2, by rintro (_ | o); swap; cases o using Fin.cases; all_goals simp [extendProfiles, q.2]⟩
  have ev : ∀ {σ : Type} (x : σ → ℂ) (R : MvPolynomial σ AlgNumbers), eval x (map AlgNumbers.subtype R) = aeval x R := fun x R => eval_map _ _ _
  refine ⟨s0, algebraicIndependent_iff.2 fun R r => map_injective _ AlgNumbers.subtype_injective ((hSegment i _ fun x q q' => ?_).trans (map_zero _).symm),
    fun t => ?_⟩
  · have := v'.2 (rename (some ∘ Fin.succ) R) (by rw [aeval_rename]; exact r) x ⟨q, q'⟩
    rw [aeval_rename] at this
    exact (ev _ R).trans this
  have := v'.mem_vanishingIdeal_of_vanish (some ∘ Fin.succ) (fun F z => hSegment i F fun x q q' => z x ⟨q, q'⟩) (fun o => exists_poly_of_isIntegral (x := extendProfiles (s y)) (by
      rcases o with _ | o
      · exact t
      cases o using Fin.cases
      exacts [isIntegral_one, isIntegral_algebraMap (R := codeBit_closed _) (x := ⟨_, SetLike.le_def.1 le_sup_right (Subfield.subset_closure ⟨_, rfl⟩)⟩)])) H
    fun x q => eval_eq_zero_on_cone_closure m.hom ((h _ H m.hom).2 dvd_rfl) fun P z => z _ ⟨x, q.1, (s x 0)⁻¹, funext (by
      rintro (_ | o); swap; cases o using Fin.cases; all_goals simp [extendProfiles, q.2, div_eq_inv_mul])⟩
  rw [← rename_id_apply H] at this
  obtain ⟨R, r1, r2, hRProperty⟩ := desc' this _ (m.top.2.trans_ne one_ne_zero) Function.injective_id
  have g := lift_subring_of_support_subset m ((support_map_subset AlgNumbers.subtype R).trans r1) (by rw [coeff_map, r2, map_one])
  have c : ∀ i μ, ((optionEquivLeft ℂ _ (map AlgNumbers.subtype R)).coeff i).coeff μ ∈ AlgNumbers := fun i μ => by
    rw [optionEquivLeft_coeff_coeff, coeff_map]; exact Subtype.prop _
  have z := (opt (Fin.cons 1 (extendProfiles (s y))) (a y / s y 0 ^ k) _).trans ((ev _ R).trans hRProperty)
  refine ⟨(AlgebraicTransitivity.theta_eq_iff _ _ _).2 ⟨_, (g.mon.map (eval (Fin.cons 1 (extendProfiles (s y))))).ne_zero, Polynomial.natDegree_map_le.trans
    (g.deg.trans_le (by nlinarith)), fun i => ?_, (Polynomial.eval_map _ _).trans z⟩, _, g.mon, fun i => ⟨g.deg ▸ g.co i, c i⟩, fun _ _ => z⟩
  have := AlgebraicTransitivity.eval_mem_pow (Fin.cons 1 (extendProfiles (s y))) Q _ ((g.co i).totalDegree_le.trans (le_trans (by gcongr <;> omega) l)) (c i)
  rwa [AlgebraicTransitivity.V, Fin.range_cons, Set.insert_eq_of_mem (Set.mem_insert _ _), ← Polynomial.coeff_map] at this
theorem chart_integrality_from_bridge_holds : ChartIntegralityFromBridge := fun baseParam n => ⟨1 + n ^ 2 + n + n * n + 1, fun D r M w z Δ hn hM E A M' k a y yParam M0 d f v => by
  obtain ⟨β, hβ⟩ := (baseParam D).1
  obtain ⟨cd, c⟩ := ex baseParam hβ
  have S : depth4 M' w z (optionWeights k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ homogeneous_of_dvd_level (E.coordForm _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.squareZeroMap E S (indexWeight E M0 E.pos.2.2.2.1 S.coordForm le_rfl) (subalgebra_eq_top_of_generators2 E M0 S yParam) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine coordinate_height_transfer h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize domainComplexDimension D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩

end PureShimura2.ModelValuationsAndHeights.H.F
