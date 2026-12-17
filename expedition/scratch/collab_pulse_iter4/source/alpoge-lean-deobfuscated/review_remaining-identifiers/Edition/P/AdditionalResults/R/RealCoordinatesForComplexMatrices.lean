/- Reading edition
Encodes complex matrix tuples by real coordinates, bounds the transported bilinear
multiplication, and establishes the stated Galois annihilator height bound.
-/

import Mathlib
import P.AdditionalResults.R.RegularZeroBoundsOnFunctionGraphs
import P.AdditionalResults.A.AlgebraicExtensionOfZeroBounds

set_option autoImplicit false

namespace GrowthBounds.RegularZeroBounds

open EffectiveZilberPink.K EffectiveZilberPink.K.ChartCalculus EffectiveZilberPink.K.AdjointBasics EffectiveZilberPink.K.StripCoordinates Set Module Function
open PfaffianCounting (hasGraphSizeBound W pull Condition)

noncomputable def point2 (t : Bool) : ℂ →L[ℝ] ℝ := cond t Complex.imCLM Complex.reCLM

theorem norm_component_le (t : Bool) (z : ℂ) : ‖point2 t z‖ ≤ ‖z‖ := by
  cases t; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

variable {n : ℕ} {r : Type}

noncomputable def θ : (Fin n → Matrix r r ℂ) ≃ₗ[ℝ] (Fin n × r × r × Bool → ℝ) where
  toFun A q := point2 q.2.2.2 (A q.1 q.2.1 q.2.2.1)
  map_add' A B := funext fun q => map_add (point2 q.2.2.2) _ _
  map_smul' c A := funext fun q => map_smul (point2 q.2.2.2) c _
  invFun v i := Matrix.of fun a a' => ⟨v (i, a, a', false), v (i, a, a', true)⟩
  left_inv _ := rfl
  right_inv v := funext fun ⟨_, _, _, t⟩ => by cases t <;> rfl

variable [Fintype r]

theorem norm_theta_le_of_entry_bound {A : Fin n → Matrix r r ℂ} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ i a a', ‖A i a a'‖ ≤ t) : ‖θ A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg h0).2 fun _ => (norm_component_le _ _).trans (h _ _ _)

theorem exists_bounded_bilinear_matrix_mul {y : ℝ} (hy : 4 * Fintype.card r ≤ y) :
    ∃ m : (Fin n × r × r × Bool → ℝ) →L[ℝ] (Fin n × r × r × Bool → ℝ) →L[ℝ] Fin n × r × r × Bool → ℝ,
      (∀ A B, m (θ A) (θ B) = θ (A * B)) ∧ ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖ := by
  have s : ∀ (u : Fin n × r × r × Bool → ℝ) i a a', ‖θ.symm u i a a'‖ ≤ 2 * ‖u‖ := fun u i a a' =>
    (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (norm_le_pi_norm u _) (norm_le_pi_norm u _)).trans (two_mul _).ge)
  have b : ∀ u v : Fin n × r × r × Bool → ℝ, ‖θ (θ.symm u * θ.symm v)‖ ≤ y * ‖u‖ * ‖v‖ := fun u v =>
    le_trans (norm_theta_le_of_entry_bound (t := 4 * Fintype.card r * ‖u‖ * ‖v‖) (by positivity) fun i a a' => by
      rw [Pi.mul_apply, Matrix.mul_apply]
      refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (s u i a k) (s v i k a')).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring) (by gcongr)
  exact ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => θ (θ.symm u * θ.symm v))
    (fun _ _ _ => by rw [map_add, add_mul, map_add]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add]) fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul]) y b,
    fun _ _ => rfl, b⟩

theorem galois_annihilator_height_bound : GaloisAnnihilatorHeightBound := by
  intro I _ _ L L' c b r μ _ _ _ G G' Ω ψ hb hc h hL hr hμ scaleOfGrowth hMapAux10 hGraphDefect bG hPsiArithmetic hPsiBound hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := pow_four_le_two_pow (hb.trans h1)
  have hPowTwoS : EffectiveZilberPink.ScaleAtLeast65536 (2 ^ S) := Nat.pow_le_pow_right (n := 2) two_pos (hb.trans h1)
  have e1 : EffectiveZilberPink.slotDegree (c + 4) S = EffectiveZilberPink.slotDegree (c + 2 + 1) (2 ^ S) := (EffectiveZilberPink.tower_comp (c + 3) 1 S).symm
  generalize 2 ^ S = y at a hPowTwoS e1
  have s : S * (S * (S * 2)) + S * S + 4 * S ≤ y := by
    nlinarith [show S ^ 4 = S * (S * (S * S)) by ring, Nat.mul_le_mul_right (S * (S * S)) (hb.trans h1),
      Nat.mul_le_mul_right (S * S) (hb.trans h1), Nat.mul_le_mul_right S (hb.trans h1)]
  have hBLeY : (b : ℝ) ≤ y := Nat.cast_le.2 (by omega)
  have hLFirst := fun f hf => (hL f hf).1
  obtain ⟨m, m1, hmSpec⟩ := exists_bounded_bilinear_matrix_mul (n := n) (r := r) (y := y) (by exact_mod_cast (by omega))
  obtain ⟨F, f1, -, hFSpec⟩ := exists_graph_lift_regular_zeros hE hLFirst (fun p => scaleOfGrowth p.1 p.2) e (fun x => θ fun i => G (x ∘ fun j => e (i, j)))
    (fun i p => ⟨Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (i, p.1, p.2, false)).prod
      (.proj (i, p.1, p.2, true))), fun _ => rfl⟩) hH hP
  have cG : ∀ i a a', ContDiff ℝ 1 fun x : κ → ℝ => G (x ∘ fun j => e (i, j)) a a' := fun i a a' =>
    (scaleOfGrowth a a' 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  have cc : ContDiff ℝ 1 fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j)) :=
    contDiff_pi.2 fun q => (point2 q.2.2.2).contDiff.comp (cG _ _ _)
  have hFDeriv : ∀ x ζ : κ → ℝ, fderiv ℝ (fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j))) x ζ = θ fun i => Matrix.of
      fun a a' => fderiv ℝ (fun y => G y a a') (x ∘ fun j => e (i, j)) (ζ ∘ fun j => e (i, j)) := fun x ζ => funext fun q => by
    rw [fderiv_apply_coord (cc.differentiable one_ne_zero x), HasFDerivAt.fderiv
      (f := fun x : κ → ℝ => θ (fun i => G (x ∘ fun j => e (i, j))) q) ((point2 q.2.2.2).hasFDerivAt.comp x
        ((cG q.1 q.2.1 q.2.2.1).differentiable one_ne_zero x).hasFDerivAt)]
    exact congrArg (point2 q.2.2.2) (fderiv_precomp_coords (scaleOfGrowth _ _ 1) _ x ζ)
  have u1 : ∀ u, ∃ A, u = θ (n := n) (r := r) A := fun u => ⟨_, (θ.apply_symm_apply u).symm⟩
  refine (regular_fiber_card_bound_on_graph (y := y) (b := fun M => PfaffianCounting.slotDegree c (max M S)) (fun _ _ u => slot_degree_mono le_rfl (max_le_max_right S u))
    ((chart_closure_rules_proof.1 _ _ b _).1 y (by omega) (identity_frame_of_derivative_bound (derivative_bound_block_pullback e hL) (by omega))) (chart_zero_bound_of_tower_bound h hLFirst e h1 h3) (by omega) (by simp)
    (by omega) ?_ ?_ m (θ 1) (fun u v w => ?_) (fun u => ?_) (fun u => ?_) (norm_theta_le_of_entry_bound zero_le_one fun i a a' => ?_) hmSpec _
    (fun x => θ fun i => G' (x ∘ fun j => e (i, j)))
    (fun x ζ => θ fun i => ∑ j, ζ (e (i, j)) • Ω j (x ∘ fun j => e (i, j)))
    (fun (o : Option (Fin n × μ)) x => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) cc.contDiffOn
    (fun ζ => degree_bound_of_coord_bounds fun q => ?_) ?_ (fun x _ => ⟨?_, ?_, norm_theta_le_of_entry_bound y.cast_nonneg fun i a a' => ((bG _).2 a a').1.trans hBLeY,
      norm_theta_le_of_entry_bound y.cast_nonneg fun i a a' => ((bG _).2 a a').2.trans hBLeY, ?_, fun ζ => ?_, fun ζ => ?_⟩) F
    (poly_map_mono_degree f1 (by omega)) ⟨P, le_rfl, hFSpec⟩).trans ?_
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hr.trans h1) (Nat.mul_le_mul_right 2 (hr.trans h1)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · have := Nat.mul_le_mul h3 (hμ.trans h1)
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (u1 u) (And.intro (u1 v) (u1 w))
    rw [m1, m1, m1, m1, mul_assoc]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, mul_one]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, one_mul]
  · rw [Pi.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine .congr (fun x _ => ?_) (chart_fn_finset_sum Finset.univ fun j => chart_fn_const_mul
      ((complex_degree_block_pullback e q.1 (hMapAux10 j q.2.1 q.2.2.1) (point2 q.2.2.2)).mono (by omega)) (ζ (e (q.1, j))))
    exact ((congrArg (point2 q.2.2.2) (Matrix.sum_apply _ _ _ _)).trans (map_sum _ _ _)).trans
      (Finset.sum_congr rfl fun j _ => map_smul (point2 q.2.2.2) _ _)
  · rintro (_ | w)
    exacts [.mono y.zero_le (.const 0), (degree_bound_block_pullback e w.1 (hPsiArithmetic w.2).1).mono (by omega)]
  · exact (m1 _ _).trans (congrArg θ (funext fun i => (bG _).1))
  · exact (m1 _ _).trans (congrArg θ (funext fun i => mul_eq_one_comm.1 (bG _).1))
  · rintro (_ | w)
    exacts [abs_zero.le.trans y.cast_nonneg, ((hPsiArithmetic w.2).2 _).trans hBLeY]
  · rw [m1]
    refine (hFDeriv x ζ).trans (congrArg θ (funext fun i => Matrix.ext fun a a' => ?_))
    rw [Pi.mul_apply, Finset.mul_sum, Matrix.sum_apply]
    refine (linear_map_eq_sum_single _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_smul_comm, Matrix.smul_apply, ← hGraphDefect]
    rfl
  · obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin n × μ) =>
      |fderiv ℝ (fun x : κ → ℝ => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) x ζ|
    refine ⟨o, (hFDeriv x ζ).symm ▸ norm_theta_le_of_entry_bound (by positivity) fun i a a' => (hPsiBound _ _ a a').trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ => (congrArg abs (fderiv_precomp_coords
      ((((PfaffianCounting.A.function_span_algebra.1 I L b b).2.2.2.2.2.2.2 hL).1 _ (hPsiArithmetic l).1).1 1) _ x ζ)).ge.trans (ho (some (i, l))))
      b.cast_nonneg).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul h1 (hμ.trans h1)).trans (by omega))) (abs_nonneg _)
  have hYLarge : 65536 ≤ y := hPowTwoS
  have t1 : (y ^ 12) ^ y ≤ EffectiveZilberPink.slotDegree 2 y := EffectiveZilberPink.pow_le_tower_add_two (k := 0) (c := 1) hPowTwoS (by norm_num)
    (EffectiveZilberPink.up hPowTwoS (by norm_num) le_rfl) (pow_one _).ge
  have t2 : (y ^ 2) ^ (2 * y + 1) ≤ EffectiveZilberPink.slotDegree 2 y := EffectiveZilberPink.pow_le_tower_add_two (k := 0) (c := 2) hPowTwoS (by norm_num)
    (EffectiveZilberPink.up hPowTwoS (by norm_num) le_rfl) (show _ ≤ y ^ 2 by nlinarith)
  rw [slotDegree_eq_head_add, slotDegree_eq_head_add, e1]
  refine EffectiveZilberPink.up (c := 2) hPowTwoS (by norm_num) ((Nat.mul_le_mul (t1.trans (EffectiveZilberPink.tower_mono_height (by omega) y))
    ((EffectiveZilberPink.tower_mono_base c (max_le t2 (le_trans (by omega) (EffectiveZilberPink.exponent_le_slotDegree 2 y)))).trans_eq (EffectiveZilberPink.tower_comp c 2 y))).trans (sq _).ge)

end GrowthBounds.RegularZeroBounds
