/- Reading edition
Shows the affine height of algebraic numbers satisfies the abstract height axioms, then
uses a weighted system of iterated homogeneous maps to bound heights of points meeting
vanishing or criticality conditions.
-/

import P.AdditionalResults.C.ChainDegreeAndTowerIndexLemmas
import P.AdditionalResults.A.AbstractHeightCriticalPointBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.C.PolynomialHeightBounds
open MvPolynomial hiding funext
open Module SupplementaryConditions.TraceForms
open Matrix hiding map
open ArithmeticBackground (Qbar FixedSlotDegreeForms CoordDual)
open BoundContext (algebraicTupleLogHeight)
noncomputable section

theorem affineHeight_comp_embedding {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* Qbar) (x : ι → L) : algebraicTupleLogHeight (j ∘ x) = SupplementaryConditions.logHouse x :=
  SupplementaryConditions.X.absHeight_of_numberField j x
theorem affineHeight_le_of_signed_subfamily {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → Qbar} {y : κ → Qbar}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : algebraicTupleLogHeight y ≤ algebraicTupleLogHeight x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := SupplementaryConditions.X.exists_common_numberField x y
  rw [affineHeight_comp_embedding, affineHeight_comp_embedding]
  exact SupplementaryConditions.logHouse_le_of_signed_entries fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem assemble_coeffs_eq_self {L : Type} [Field L] {m : ℕ} {P : Fin 3 → SupplementaryConditions.ProjPolynomial L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    SupplementaryConditions.T.combinedForm (fun p : SupplementaryConditions.T.LayeredIndex m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold SupplementaryConditions.T.combinedForm SupplementaryConditions.combinedGeneratorSystem
  exact exists_common_frame_coordinates (σ := Fin (1 + 1)) (b i)
theorem ht : HasHeightBound (k := Qbar) @algebraicTupleLogHeight where
  sub := affineHeight_le_of_signed_subfamily
  mul := SupplementaryConditions.X.absHeight_mul_le
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := SupplementaryConditions.X.exists_common_numberField A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      affineHeight_comp_embedding, affineHeight_comp_embedding, affineHeight_comp_embedding]
    cases isEmpty_or_nonempty κ
    · exact (SupplementaryConditions.logHouse_le_of_signed_entries fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (SupplementaryConditions.logHouse_nonneg2 _)))
    · exact SupplementaryConditions.logHouse_mulVec_le A x
  smul := fun x _ => BoundContext.affineHeight_smul3 x
  one := BoundContext.affineHeight_const 1
  mono := SupplementaryConditions.X.absHeight_monomials_le
  small := fun {ρ κ _} R J hJNonneg6 a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' Qbar R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := SupplementaryConditions.X.exists_common_numberField (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, hWSpec, hWidthBound, hDistBound⟩ := SupplementaryConditions.small (fun b c => A (b, c)) hJNonneg6 (fun b => (affineHeight_comp_embedding j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => hWSpec (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (affineHeight_comp_embedding j w).trans_le hDistBound⟩
    have : R l ∈ Submodule.span Qbar (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (hWidthBound b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := assemble_coeffs_eq_self b
    refine (SupplementaryConditions.T.height_root_le_of_composition a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (affineHeight_le_of_signed_subfamily fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem ne_zero_of_only_trivial_common_zero {P : ι → AlgebraicForms N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem boundedCoannihilator {P : ι → AlgebraicForms N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : IsPrimitiveTuple e P := fun G h c => by
  obtain ⟨r, q, hRBound, hScalars⟩ := ArithmeticBackground.exists_homogeneous_power_identity P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← hScalars, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (ne_zero_of_only_trivial_common_zero n)
  obtain ⟨t, u⟩ := (SupplementaryConditions.HomogeneousSelfMap.scale2 Qbar N (r + e)).exists_eq_C_mul_of_proportional (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (hRBound i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem coeffHeight_and_critical_bound {P : ι → AlgebraicForms 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (ProjCoords 1)} (hGeneral : SupplementaryConditions.GeneralPosition2 (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, algebraicTupleLogHeight x + algebraicTupleLogHeight (fun i => eval x (P i)) ≤ S) :
    hWitness @algebraicTupleLogHeight P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, JacobianDegenerateAt2 P t → algebraicTupleLogHeight t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.polynomial_height_bound g (ne_zero_of_only_trivial_common_zero n) (boundedCoannihilator g n) (fun G u => SupplementaryConditions.generalPosition_iff.1 hGeneral G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (BoundContext.normalized_log_height_nonneg3 _)) (le_mul_of_one_le_left (BoundContext.normalized_log_height_nonneg3 _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := mul_add_sq_le_pow (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.height_le_of_jacobian_degenerate m0 g (boundedCoannihilator g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem critical_of_comp_exists_step (φ : ℕ → ProjectiveSelfMap 1) (k : ℕ) {t} (u : JacobianDegenerateAt2 (comp φ k).F t) : ∃ i < k, JacobianDegenerateAt2 (φ i).F ((comp φ i).map_mem2 t) := by
  induction k with
  | zero => exact (not_critical_coordinates u).elim
  | succ k ih => exact (JacobianDegenerateAt2.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure AffineWeightedSystem (f : ProjectiveSelfMap 2) (J : ℕ) extends PullbackChain f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (ProjCoords 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, SupplementaryConditions.GeneralPosition2 (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, algebraicTupleLogHeight t ≤ τ ∧ algebraicTupleLogHeight (point2 (ι j) t) ≤ U
  commutant_bound_of_pow_sub : ∀ j < 3 * J, ∀ t ∈ X j, algebraicTupleLogHeight ((φ j).map_mem2 t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * algebraicTupleLogHeight z ≤ algebraicTupleLogHeight ((φ j).map_mem2 z) + C₀ * (τ + 1)
namespace AffineWeightedSystem
variable {f : ProjectiveSelfMap 2} {J j k : ℕ} (c : AffineWeightedSystem f J) {t : ProjCoords 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : ProjectiveSelfMap 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem D_one_le_D : 1 ≤ c.D := (c.pr 0).scaled_adjoint_product_nonneg.trans_le (c.le 0 (Nat.zero_le _))
theorem hWLe3 : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem one_le_tau_add : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem tau_add_le_pow_mul : c.τ + c.U ≤ f.d ^ J * c.W := add_le_mul_add_div (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem eq_of_comp_equiv_symm_eq (a : j + k ≤ 3 * J) {B n u : ℕ} (b : algebraicTupleLogHeight ((c.Φ j k).map_mem2 t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : algebraicTupleLogHeight t ≤ n * c.θ u := by
  have hOne9 := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * algebraicTupleLogHeight t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * algebraicTupleLogHeight ((c.Φ j k).map_mem2 t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).map_mem2 t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).map_mem2 t = (c.φ (j + k)).map_mem2 ((c.Φ j k).map_mem2 t) from ArithmeticBackground.HomogeneousSelfMap.comp_eval2 _ _ _]
      exact scaled_height_step (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (le_of_scaled_height_ineq (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).scaled_adjoint_product_nonneg) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (BoundContext.normalized_log_height_nonneg3 _) (BoundContext.normalized_log_height_nonneg3 _) (Nat.cast_nonneg _) b hOne9 c.hWLe3).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast PolynomialHeightBounds.mul_add_le_pow_succ c.D_one_le_D n1 e) (zero_le_one.trans (hOne9.trans c.hWLe3))
theorem chart_coeff_and_critical_bound (a : j ≤ 3 * J) : hWitness @algebraicTupleLogHeight (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, JacobianDegenerateAt2 (c.ι j) t → algebraicTupleLogHeight t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  coeffHeight_and_critical_bound (Fintype.card_fin 3).le (c.pr j).scaled_adjoint_product_nonneg (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.one_le_tau_add
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : AlgebraicForms 2} (v : V.IsHomogeneous e) : ∃ x : Qbar, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (composeLeft f _ c.toPullbackChain j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (ArithmeticBackground.aeval_smul_of_is_homogeneous v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem hPrimeCase (a : j ≤ 2 * J) {V : AlgebraicForms 2} (v : V.IsHomogeneous e) (hELeK : e ≤ k) {H n u : ℕ} (h : homogeneousComponent_bind V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (point2 (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : algebraicTupleLogHeight t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.eq_of_comp_equiv_symm_eq b ((ht.root v (c.pr _).hom.1 (mt (bind_eq_zero_iff_dvd (c.pr _) v).1 q) _ (((c.Φ j J).aeval_pull t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((eval_pointToModel_eq_bind _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.tau_add_le_pow_mul (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (degreeBound17 c.D_one_le_D (c.le _ b) hELeK)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.one_le_tau_add))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 hELeK) (c.chart_coeff_and_critical_bound b).1 (BoundContext.normalized_log_height_nonneg3 _) (Nat.cast_nonneg _)))
theorem affineHeight_le_of_pullback_vanishing (a : j ≤ 2 * J) {V : AlgebraicForms 2} (v : IsBoundedDualForm k V) {u : ℕ} (h : homogeneousComponent_bind V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (point2 (c.ι j) t) ((f.pow J).pull V) = 0) : algebraicTupleLogHeight t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.hPrimeCase a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (degreeBound4 c.D_one_le_D (Nat.pow_pos f.d_pos))
theorem affineHeight_le_of_slot_vanishing {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (point2 (c.ι j) t) (c.q i) = 0) : algebraicTupleLogHeight t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.D_one_le_D
  have s := c.one_le_tau_add
  obtain ⟨G, hGNe, hGDegree, G2, hGRelation⟩ := ht.exists_homogeneous_interpolant_small_height (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => point2 (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [BoundContext.affineHeight_const, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (BoundContext.normalized_log_height_nonneg3 _) (Nat.cast_nonneg _)) (fun x => by simp [eval_pointToModel_eq_bind, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := SupplementaryConditions.generalPosition_iff.1 (c.gen _ l) _ _ ((hGDegree ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [eval_pointToModel_eq_bind] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (hGDegree ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), bind_eq_zero_iff_dvd (c.pr i) ((f.pow J).pull_is_homogeneous (hGDegree ()))] at w
  have r := mul_add_sq_le_pow (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.hPrimeCase b (hGDegree ()) d (H := 72 * c.D ^ 6) ((ht.height_le_coeffHeight_of_coeffs (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at hGRelation r ⊢; linarith)) (fun v => by
      have := (c.val_sum_le_log_card (S := {i + J, j + J}) (fun y => hGNe (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (bind_eq_zero_iff_dvd p (hGDegree ())).1 g⟩, by omega, v⟩)).trans (hGDegree ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).scaled_adjoint_product_nonneg
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (sampleDegrees (u := u) d1 (Nat.pow_pos f.d_pos))
theorem hEstimate13 (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : JacobianDegenerateAt (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : algebraicTupleLogHeight t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.D_one_le_D
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have hOne9 := c.one.1
  obtain ⟨x, -, w⟩ := (composeLeft f _ c.toPullbackChain j J l).2
  have y := (JacobianDegenerateAt2.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.pow_add2 k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, hILt, y⟩ := critical_of_comp_exists_step _ _ y
    have s : j + i < 3 * J := by omega
    refine c.eq_of_comp_equiv_symm_eq s.le (((coeffHeight_and_critical_bound (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).hSolutions ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.commutant_bound_of_pow_sub _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.hWLe3.trans (le_mul_of_one_le_left
      (zero_le_one.trans (hOne9.trans c.hWLe3)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.eq_of_comp_equiv_symm_eq l (((c.chart_coeff_and_critical_bound l).2 _ y).trans (mul_le_mul_of_nonneg_left c.tau_add_le_pow_mul (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end AffineWeightedSystem

end
end SupplementaryConsequences.C.PolynomialHeightBounds
