/- Reading edition
Builds an ultrapower limit of a sequence of invertible 3×3 matrices over algebraic numbers
compatible with specialization, then uses it with height and Galois inputs to prove the
arithmetic step.
-/

import P.AdditionalResults.C.CrossRatioHeightsAndInvariantCutouts
import P.AdditionalResults.L.LimitFieldSpecializationLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms
open SupplementaryConditions.K SupplementaryConditions.T
open ArithmeticBackground (Qbar CoordDual)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem exists_GL_limit_of_sequence (g : ℕ → GL (Fin 3) Qbar) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in hyperfilterNat, germFamilyRep n (G.1 *ᵥ y) = (g n).1 *ᵥ germFamilyRep n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in hyperfilterNat, germFamilyRep n (G *ᵥ y) = (g n).1 *ᵥ germFamilyRep n y :=
    ⟨of fun i j => germRingHom4 Qbar fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => eventually_out_of_eq
      (f := ∑ j, (fun n => (g n).1 i j) * germRep (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show germRingHom4 Qbar (germRep (y j)) = y j from out_coe_eq _]; rfl) (map_sum (germRingHom4 Qbar) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => germ_eq_iff_eventually.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (germFamilyRep n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem arithmetic_step_of_inputs (den : ThetaHeights.PeriodicPointsDense) (hRemaining3 : ThetaHeights.PrimeDivisorDescent) (uniform_height_bound2 : UniformCurveHeightBound) : LimitRatiosInHeightField := fun δ S f hDelta A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := exists_GL_limit_of_sequence fun n => (S.d n).g
  have p : SlotIndex (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).one_le_degree2, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in hyperfilterNat, germFamilyRep n (f.map_mem2^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (germFamilyRep n y) := fun a y => by
    filter_upwards [hDelta.pow a, eventually_all.2 fun i => S.specialize_aeval y ((f.pow a).F i)] with n u v
    rw [← f.pow_eval_eq_iterate, ← u]
    exact funext v
  obtain ⟨G, hG, hGCompat, p1, p2⟩ : ∃ G : ProjPolynomial Q 2, CoordDual G ∧ ThetaHeights.Support2 (basisThreePointLimit (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.map_mem2 y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, hG1, G2⟩, p1, p2⟩ := exists_invariant_cutout (g := g) den hRemaining3 (boundedField_integrally_closed p) f (S.two.trans_eq hDelta.1.symm)
      (fun y a b hA2 e i j => (mem_boundedField_iff p).2 (uniformHeightOrSubspace.isBetweenAt_of_affine p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, hA2, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).one_le_degree2))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (CoordDual.of_homogeneous_ne_zero (hG1.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 hG1.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := uniform_of_mem_boundedField p (z := fun α : G.support => G.coeff α) fun α => hGCompat α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in hyperfilterNat, eval ((S.d n).g.1 *ᵥ germFamilyRep n y) (composeLeft n G) = 0 := fun y =>
    eval_eq_zero_iff_eventually2.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := eventually_forall_of_germ (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (composeLeft n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (composeLeft n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (composeLeft n G)) a.2).symm.trans a.1
  have sub := eventually_forall_of_germ (p := fun n y => eval y (S.specializePoly n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (composeLeft n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.aeval_eq_zero_iff_eventually_specialize.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in hyperfilterNat, ∃ t : CoordSpace Qbar 1, t ≠ 0 ∧ absLogHeight2 t ≤ (S.d n).τ ∧
      germRep (algebraMap S.LimitAlgebraicClosure Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.specializePoly n A)) ∧
      germRep (algebraMap S.LimitAlgebraicClosure Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.specializePoly n B)) := fun z hz => by
    filter_upwards [hz, S.specialize_aeval (fun i => (z (.inl i) : Q)) A, S.specialize_aeval (fun i => (z (.inl i) : Q)) B, S.eventually_index_shift 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show germFamilyRep n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← eval_compose] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (SupplementaryConditions.X.absHeight_of_numberField _ _).trans_le t1,
      (congrArg (germRep · n) (S.coe_eval_eq_aeval2 _ A)).trans a, (congrArg (germRep · n) (S.coe_eval_eq_aeval2 _ B)).trans b⟩
  obtain ⟨c, hc⟩ := uniform_height_bound2 δ G.totalDegree S.two
  have i := PolynomiallyBounded3.id2
  have k := PolynomiallyBounded3.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).componentInterval
  refine Subfield.mem_comap.2 ((mem_boundedField_iff S.limit_weights_ge_one).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.LimitAlgebraicClosure Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.LimitAlgebraicClosure Q (eval (z ∘ .inl) B) = scaled_C_zero_add_beta_le_C_zero_aux at e1 ⊢
  generalize algebraMap S.LimitAlgebraicClosure Q (eval (z' ∘ .inl) A) = ratioReps at e2 ⊢
  generalize algebraMap S.LimitAlgebraicClosure Q (eval (z' ∘ .inl) B) = framesOfTwoLeX at e2 ⊢
  filter_upwards [e1, e2, eventually_out_div (x1 * framesOfTwoLeX) (scaled_C_zero_add_beta_le_C_zero_aux * ratioReps), eventually_out_mul x1 framesOfTwoLeX, eventually_out_mul scaled_C_zero_add_beta_le_C_zero_aux ratioReps, inv, sub, hc',
    eventually_slice_coeff (τ := Fin 3) (K := Qbar), eventually_slice_coord hG, eventually_slice_totalDegree G, eventually_ge c, S.eventually_index_shift 0 G.totalDegree, S.eventually_specialize_mul A B]
    with n e1 e2 r1 r2 add_le_mul_add_div inv sub hc' co hFixed33 dq cn lv hA2
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, hAux⟩ := e2
  obtain ⟨hOne, hOneAux⟩ := (S.d n).one
  rw [r1, r2, add_le_mul_add_div, a1, a2, a3, hAux]
  refine (height_ratio_eval_le (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.specialize_isHomogeneous hA.1.2 n).aeval _ (S.prob n 0).hom.1)
    ((S.specialize_isHomogeneous (dg ▸ hB.1.2) n).aeval _ (S.prob n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.level2 n 0) 0 r hFixed33 dq.le inv
      (le_trans (le_of_eq_of_le (congrArg absLogHeight2 (funext fun α => co G α)) (SupplementaryConditions.X.absHeight_comp_le (fun α : (composeLeft n G).support =>
        (⟨α, mem_support_iff.2 (coeff_ne_zero_of_component (mem_support_iff.1 α.2))⟩ : G.support)) (germFamilyRep n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [hA2, map_mul, Function.iterate_zero_apply, ← eval_bind_parametrization, ← eval_bind_parametrization]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).one_le_degree2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have hNonneg2 : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have hNonneg : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem arithmetic_step_holds : RatioFieldFromInputs := fun _ => arithmetic_step_of_inputs

end SupplementaryConditions.TraceForms
