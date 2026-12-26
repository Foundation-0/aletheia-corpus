/- Reading edition
Relates polynomial expression complexity to bounded algebraic relations and proves closure
properties for analytic coordinate systems under composition and implicit simple roots.
-/

import P.SpecialPoints.B.BoundedArithmeticComplexity
import P.SpecialPoints.P.PuncturedPolydiscAndPolynomialCalculus
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.I.IteratedGrowthBoundInstances

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AlgebraicCoordinateCalculus
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def parameterVariableGenerators (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem HasExpressionDepth.X (i : κ) : HasExpressionDepth (parameterVariableGenerators ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem HasExpressionDepth.indexWeight (h : HasExpressionDepth (parameterVariableGenerators ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem HasExpressionDepth.pderiv2 (h : HasExpressionDepth (parameterVariableGenerators ζ κ) n Q) (o : κ) : HasExpressionDepth (parameterVariableGenerators ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem encoding_of_combined_input {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.hundred_le_lam n).trans (Setup6.A_succ_eq ▸ ack_mono_right 6 h)
theorem le_and_two_pow_le_succ_level {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (encoding_of_combined_input h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : AdmissibleGrowthFunction ζ F)
include L
theorem hClose (R : ℕ) : R ≤ F R := (Setup6.standardProductBasis le_rfl).trans (L.inducedMap.le R)
theorem bounded_poly_of_expression (h : HasExpressionDepth (parameterVariableGenerators ζ κ) n Q) (l : n ≤ A 8 R) : isDefinable ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := le_and_two_pow_le_succ_level l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.budget.1.trans (this.1.trans (L.inducedMap.le R)), fun m => (p.budget.2 m).trans (Nat.cast_le.2 (this.2.trans (L.inducedMap.le R)))⟩, e.symm⟩
theorem expression_of_bounded_poly (B : ScaleAtLeast65536 R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : isDefinable ζ R Q) (l : r ≤ R) : HasExpressionDepth (parameterVariableGenerators ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := hClose L R
  have h1 := L.up.1.trans (L.inducedMap.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (le_and_two_pow_le_succ_level (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := Setup6.scale2 (B.trans h0) (le_add_self.trans h2) h2
  have h4 := Setup6.up (k := 1 + 1) h2
  exact ((HasExpressionDepth.of_total_degree_and_coeff_bounds p.1 p.2 (m := s + (R + 1)) (by simpa using l)).map11
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (le_and_two_pow_le_succ_level (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem generic_fiber_eval (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (eval2 Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold eval2
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem generic_fiber_derivative (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (eval2 Q p).derivative = eval2 (pderiv none Q) p := by
  unfold eval2
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem exists_nonzero_generic_fiber (h : Q ≠ 0) {x : V r} (hx : x ∈ isChartPlace ρ r) : ∃ x ∈ isChartPlace ρ r, eval2 Q x ≠ 0 := by_contra fun c => h (by
  refine eq_zero_of_eventually_eval_eq_zero (x := fun o => o.elim 0 x) ?_
  filter_upwards [(isOpen_puncturedPolydisc.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := generic_fiber_eval Q (fun i => y (some i)) (y none)
  rw [show eval2 Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def EntrywiseAnalyticAt (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem hermitianDomain2 {x : V a} (hx : x ∈ isChartPlace ρ a) : IsDomain (EntrywiseAnalyticAt (isChartPlace ρ a)) := by
  haveI : Nonempty (isChartPlace ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (EntrywiseAnalyticAt (isChartPlace ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact eq_zero_of_mul_eq_zero_on_connected isOpen_puncturedPolydisc isPreconnected_puncturedPolydisc x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : EntrywiseAnalyticAt S →+* ℂ := (Pi.evalRingHom _ x).comp (EntrywiseAnalyticAt S).val.toRingHom
def parameterFiber (γ : Fin r → EntrywiseAnalyticAt S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (EntrywiseAnalyticAt S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem parameter_fiber_C (γ : Fin r → EntrywiseAnalyticAt S) (c : ℂ) : (parameterFiber γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [parameterFiber, Polynomial.algebraMap_apply]
theorem parameter_fiber_X_none (γ : Fin r → EntrywiseAnalyticAt S) : (parameterFiber γ).toRingHom (X none) = .X := by simp [parameterFiber]
theorem parameter_fiber_X_some (γ : Fin r → EntrywiseAnalyticAt S) (i : Fin r) : (parameterFiber γ).toRingHom (X (some i)) = .C (γ i) := by simp [parameterFiber]
theorem map_ev_parameter_fiber (γ : Fin r → EntrywiseAnalyticAt S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (parameterFiber γ Q).map (ev x) = eval2 Q fun i => ev x (γ i) := by
  unfold eval2 parameterFiber
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem ev_parameter_fiber_eval (γ : Fin r → EntrywiseAnalyticAt S) (x : S) (b : EntrywiseAnalyticAt S) : ev x ((parameterFiber γ Q).eval b) = (eval2 Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← map_ev_parameter_fiber, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem bounded_relation_of_generic_fiber_root {γ : Fin r → EntrywiseAnalyticAt S} {b : EntrywiseAnalyticAt S} {U : Set (EntrywiseAnalyticAt S)} (h : HasExpressionDepth (parameterVariableGenerators ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (eval2 Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (eval2 Q fun i => ev x (γ i)) ≠ 0) : HasBoundedAlgebraicRelation2 U (8 * 2 ^ n) b := by
  have := (h.map11 (parameterFiber γ).toRingHom (W := polyGenerators U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (parameter_fiber_C γ _).symm⟩, .inl (parameter_fiber_X_none γ), .inr ⟨_, v i, (parameter_fiber_X_some γ i).symm⟩])).nat_degree_and_coeff_bounds
  exact ⟨parameterFiber γ Q, fun e => c (by rw [← map_ev_parameter_fiber, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (ev_parameter_fiber_eval γ x b).trans (z x))⟩

theorem algebraic_of_fiber_relation : scaledIntegralityTransitivity := fun s ζ F R L B a m ρ g h Q la lm hg hh algebraic_coord hCoordAux z ⟨x, hx, c⟩ => by
  classical
  haveI := hermitianDomain2 hx
  let ξ : Fin a → EntrywiseAnalyticAt (isChartPlace ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → EntrywiseAnalyticAt (isChartPlace ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, hPolyConclusion⟩ := HasBoundedAlgebraicRelation2.expTower (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := algebraic_coord i
      obtain ⟨y, hy, c⟩ := exists_nonzero_generic_fiber a2 hx
      exact bounded_relation_of_generic_fiber_root (γ := ξ) (expression_of_bounded_poly L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (generic_fiber_eval _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (bounded_relation_of_generic_fiber_root (γ := γ) (expression_of_bounded_poly L B hCoordAux lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (HasExpressionDepth.toPoint2 p1 p2).lift (U := parameterVariableGenerators ζ _) (parameterFiber ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, parameter_fiber_X_none ξ⟩, ⟨_, ⟨.inl i, rfl⟩, parameter_fiber_C ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, parameter_fiber_X_some ξ i⟩])
  have hCardLe57 : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (Setup6.standardProductBasis (by simpa using lm.trans (hClose L R)))
  have hBoundA5 := (iterate_ack_five_le_ack_six _ _).trans ((ack_mono_right 6 (le_and_two_pow_le_succ_level (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq Setup6.A_succ_eq.symm)
  refine ⟨P, bounded_poly_of_expression (R := F R) L a1 (Setup6.up (le_and_two_pow_le_succ_level hBoundA5 ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (generic_fiber_eval _ _ _).symm.trans ((ev_parameter_fiber_eval ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ hPolyConclusion).trans (map_zero _)))

theorem algebraic_of_exists_fiber_relation (L : AdmissibleGrowthFunction ζ F) (B : ScaleAtLeast65536 R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (hrLe6 : r ≤ R) (hg : AnalyticOnNhd ℂ g (isChartPlace ρ a))
    (hh : AnalyticOnNhd ℂ h (isChartPlace ρ a)) (algebraic_coord : ∀ i, IsRelated2 ζ R (isChartPlace ρ a) (g · i)) (z : (isChartPlace ρ a).Nonempty → ∃ Q, isDefinable ζ R Q ∧
      (∀ x ∈ isChartPlace ρ a, (eval2 Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ isChartPlace ρ a, eval2 Q (g x) ≠ 0) : IsRelated2 ζ (F (F R)) (isChartPlace ρ a) h := by
  rcases (isChartPlace ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, bounded_poly_of_expression L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact algebraic_of_fiber_relation s ζ F R L B a r ρ g h Q la hrLe6 hg hh algebraic_coord a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : HasExpressionDepth (parameterVariableGenerators ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, HasExpressionDepth (parameterVariableGenerators ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (eval2 P p).eval (f p) = 0) ∧ ∃ p ∈ Y, eval2 P p ≠ 0 := by
  classical
  obtain ⟨w, hWeightBound, hEvalNeZero⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.indexWeight)) fun v hGridMem => by
      choose w hWeightBound hEvalNeZero using fun i => mem_image.1 (hGridMem i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (hWeightBound i)), by rwa [funext hEvalNeZero]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, HasExpressionDepth (polyGenerators (parameterVariableGenerators ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := polyGenerators (parameterVariableGenerators ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((HasExpressionDepth.nat_cast_bound _).mono (hWeightBound (some i))).sub2 (g (some i)))))).nat_degree_and_coeff_bounds
  have ex : ∃ k, ∃ p ∈ Y, eval2 ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => hEvalNeZero (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← generic_fiber_eval, show eval2 _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have hPathZero : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← generic_fiber_eval]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt hPathZero)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from hPathZero ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← generic_fiber_eval, show eval2 _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, hPathZero, ← generic_fiber_eval] at c2
  exact c2

theorem coordinate_system_of_finite_family [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (hrLe6 : r ≤ R)
    (hAnalytic2 : ∀ i, AnalyticOnNhd ℂ (u i) (isChartPlace ρ a) ∧ IsRelated2 ζ R (isChartPlace ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, Place2 1 (isChartPlace ρ a) f (u i)) →
      ∀ j i, Place2 R (isChartPlace ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ isChartPlace ρ a, φ x k = u i x) : IsBoundedCoordinateMap ζ R ρ φ :=
  ⟨la, hrLe6, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .of_dist_le2 fun i => ⟨(hAnalytic2 _).1, fun j => pl _ _
    (fun i => .of_eq_coordinate ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (hAnalytic2 _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem to_combined_input {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : bigN R (isChartPlace ρ a) f) (h : ∀ i, Place2 1 (isChartPlace ρ a) f' (f · i))
    (k : Place2 1 (isChartPlace ρ a) f g) (j : Fin a) : Place2 (1 + R) (isChartPlace ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.shiftDerivation isOpen_puncturedPolydisc n j).comp h).mono (mul_one _).le

theorem composeLeft : HolomorphicCoordinateHeightComparison := fun s ζ F R L B a r ρ φ H => by
  have l1 := hClose L R
  have hRLeDoubleGrowth := l1.trans (hClose L _)
  have hDoubleLeFourthGrowth := (hClose L (F (F R))).trans (hClose L _)
  have hKLeFourthIterate : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((Setup6.up (le_and_two_pow_le_succ_level le_rfl h).1).trans (L.inducedMap.le _)).trans hDoubleLeFourthGrowth
  have hRLtTwoPow : R < 2 ^ A 3 (F R) := (Setup6.standardProductBasis l1).trans_lt Nat.lt_two_pow_self
  have hALtTwoPow := (A 3 (F R)).lt_two_pow_self
  have hAnalytic2 := H.hAnalytic2
  have algebraic_coord := H.algebraic_coord
  refine ⟨hAnalytic2, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' hrLe6 h Q hQCondition q => ?_⟩ <;>
    obtain ⟨la, hLevel8, m, lm, f, n, g, e⟩ := H
  · have hKAnalytic := K.hAnalytic2
    have hKAlgebraicCoord := K.algebraic_coord
    obtain ⟨la', -, m', hAnalyticOn3, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp hKAnalytic u)
    refine coordinate_system_of_finite_family (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (hKLeFourthIterate _ (by simp; omega)) (hKLeFourthIterate _ (by omega)) (hKLeFourthIterate _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, algebraic_of_exists_fiber_relation L (B.trans hRLeDoubleGrowth) (la'.trans hRLeDoubleGrowth) (la.trans hRLeDoubleGrowth) hKAnalytic (c i)
          (fun i => (hKAlgebraicCoord i).mono hRLeDoubleGrowth subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, hCardLe57, hBoundA5, _, ⟨x, hx, rfl⟩, hShiftConclusion⟩ := shift isOpen_puncturedPolydisc u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (expression_of_bounded_poly L B a1 la) a2 a3
        exact ⟨P, bounded_poly_of_expression L hCardLe57 (Setup6.up (le_and_two_pow_le_succ_level (le_and_two_pow_le_succ_level (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => hBoundA5 _ ⟨x, hx, rfl⟩, x, hx, hShiftConclusion⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (hRLeDoubleGrowth.trans hDoubleLeFourthGrowth) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((Place2.sum2 univ fun l _ => (to_combined_input n' (fun i => p (.inr i)) (.of_eq_coordinate (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (hKLeFourthIterate _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (hKAnalytic x hx).differentiableAt
        refine (fderiv_apply_coord2 (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, fderiv_apply_coord2 d2]; rfl
      · exact (to_combined_input n' (fun i => p (.inr i)) (.coordinate7 i) j).mono (hKLeFourthIterate _ (by omega))
  · obtain ⟨-, hKSecondCond, m', hAnalyticOn3, f', n', g', e'⟩ := K
    refine coordinate_system_of_finite_family (Sum.elim (fun i w => f w i) fun i w => f' w i) (hKLeFourthIterate _ (by simp; omega)) (hKLeFourthIterate _ (by omega)) (hKLeFourthIterate _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (hRLeDoubleGrowth.trans hDoubleLeFourthGrowth) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (hRLeDoubleGrowth.trans hDoubleLeFourthGrowth) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(to_combined_input n (fun i => p (.inl i)) (.coordinate7 i) j).mono (hKLeFourthIterate _ (by omega)),
        (to_combined_input n' (fun i => p (.inr i)) (.coordinate7 i) j).mono (hKLeFourthIterate _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have hAnalytic11 := analyticOnNhd_pi_iff.1 hQCondition
    have hWAnalyticAt : ∀ i, ∀ x ∈ isChartPlace ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [hAnalytic11 i x hx, analyticOnNhd_pi_iff.1 hAnalytic2 _ x hx]
    have q0 := fun i => expression_of_bounded_poly L B (q i).1 hLevel8
    have hPderivEvalNeZero : ∀ i, ∀ x ∈ isChartPlace ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [generic_fiber_derivative, generic_fiber_eval] at this
    have hInvPderivAnalytic : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (isChartPlace ρ a) := fun i x hx =>
      (analyticAt_mvPolynomial_eval2 (hWAnalyticAt i x hx) _).inv (hPderivEvalNeZero i x hx)
    have hCoordControl : ∀ i, IsRelated2 ζ (F (F R)) (isChartPlace ρ a) (h · i) := fun i => algebraic_of_exists_fiber_relation L B la hLevel8 hAnalytic2 (hAnalytic11 i) algebraic_coord fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => hasFDerivAt_mvPolynomial_eval (fun o => (hWAnalyticAt i x hx o).differentiableAt.hasFDerivAt) P
    refine coordinate_system_of_finite_family (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (hKLeFourthIterate _ (by simp; omega)) (hKLeFourthIterate _ (by omega)) (hKLeFourthIterate _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (hRLeDoubleGrowth.trans hDoubleLeFourthGrowth) subset_rfl fun _ _ => rfl⟩
      · exact ⟨hAnalytic11 i, (hCoordControl i).mono hDoubleLeFourthGrowth subset_rfl fun _ _ => rfl⟩
      · have hGenericFiberRelation : ∀ x y, (eval2 (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [generic_fiber_eval, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨hInvPderivAnalytic i, algebraic_of_exists_fiber_relation L (B.trans hRLeDoubleGrowth) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans hRLeDoubleGrowth)
          ((Setup6.up (le_and_two_pow_le_succ_level (j := 3) le_rfl (by omega)).1).trans (L.inducedMap.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => hWAnalyticAt i x hx _) (hInvPderivAnalytic i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            bounded_poly_of_expression L (((HasExpressionDepth.X none).mul (((q0 i).pderiv2 none).map11
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).sub2 .one)
            (Setup6.up (le_and_two_pow_le_succ_level (j := 3) le_rfl (by omega)).1), fun x hx => (hGenericFiberRelation x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (hPderivEvalNeZero i x hx))), x, hx, fun c => by
                have := (hGenericFiberRelation x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [hCoordControl i, (algebraic_coord _).mono hRLeDoubleGrowth subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have scale2 : ∀ i o, Place2 1 (isChartPlace ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (Place2.of_eq_coordinate (e _)).comp fun i => p (.inl i)]
      have hInlPolyAux := fun l => to_combined_input n (fun i => p (.inl i)) (.of_eq_coordinate (e l)) j
      have hPartialDerivControl : ∀ i, Place2 (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (isChartPlace ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (Place2.sum2 univ fun l _ => (Place2.mv_polynomial_eval ((totalDegree_pderiv_le4 _ (some l)).trans (q0 i).indexWeight) (scale2 i)).mul (hInlPolyAux l))).neg2.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (isOpen_puncturedPolydisc.mem_nhds hx) fun y hy => (generic_fiber_eval _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (hPderivEvalNeZero i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (to_combined_input n (fun i => p (.inl i)) (.coordinate7 i) j).mono (hKLeFourthIterate _ (by omega))
      · exact (hPartialDerivControl i).mono (hKLeFourthIterate _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).neg2.mul (Place2.sum2 univ fun o _ =>
          (Place2.mv_polynomial_eval ((totalDegree_pderiv_le4 _ o).trans ((totalDegree_pderiv_le4 _ none).trans (q0 i).indexWeight)) (scale2 i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (hKLeFourthIterate _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [hPartialDerivControl i, (hInlPolyAux _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (hPderivEvalNeZero i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end PureShimuraBounds2.HeightSizeComparisons.AlgebraicCoordinateCalculus
