/- Reading edition
Finds a bounded-height algebraic generator turning homogeneous complex equations into
integral ones, rewrites integral vanishing loci homogeneously and presents closed sets by
integral polynomials with one auxiliary parameter.
-/

import P.SpecialSubvarieties.C.ComplexityTransfersAndAckermannIterates
import P.SpecialPoints.D.DefinabilityOverCountableFields
import P.SpecialPoints.H.HomogeneousProductEquationBound
import P.SpecialPoints.A.AckermannIterateAndEquivalence
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ShimuraComponentBounds.EntrywiseAnalyticAt
open MvPolynomial PureShimuraBounds2 PureShimuraBounds2.K PureShimuraBounds2.U.isDefinedAtLevel Set
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual Le)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
open ZilberPink3 (RankPresentation StepFiber RelationInput CoordinateRelationDegreeBound)
open PureShimura2.HasLocalProductExpansion (eval_smul_of_isHomogeneous11)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem orthogonal_of_tensor2 {a x : κ → ℂ} {b y : κ' → ℂ} (h : NonzeroScalarProportional (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : NonzeroScalarProportional a x ∧ NonzeroScalarProportional b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, hNeZero⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) hNeZero, funext fun i =>
    (eq_div_of_mul_eq hNeZero (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      HasPermutationExpansion F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] PureShimuraBounds2.A
theorem exists_integral_descent_generator (algebraic_height_properties : algebraicHeightProperties) (kerFixedField : boundedPrimitiveElementStatement) (b : ScaleAtLeast65536 R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, RelationInput (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, productCoeff R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, RankPresentation (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, hOneLeZ2, dvd_of_hat_eq_zero, hThreeTermRatio, hRatioAux, hZAux⟩ := kerFixedField R {z | flagWeightsSatisfy R z} b fun _ h => h
  have hLeAck := AlgebraicHeight.le_ack_iterate2 1 R
  have hBoundA1 : ScaleAtLeast65536 (A 1 R) := b.trans hLeAck
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, hMemSpec⟩ w => ?_⟩
  · rw [← hThreeTermRatio] at hZAux
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional dvd_of_hat_eq_zero.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, hZAux.1.trans l1, fun _ => rfl, ?_⟩
    have h := PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.height_bound3 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨dvd_of_hat_eq_zero, fun s => (algebraic_height_properties _ _ ((algebraic_height_properties _ _ hOneLeZ2).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [MixedShimura2.Special2.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  choose q cartanForm_map_one complement_mul_add theta_structure_properties using fun m => hRatioAux _ (hMemSpec m)
  choose n k1_2 k2 using fun m i => HeightInputs3.embed2 algebraic_height_properties (complement_mul_add m i)
  obtain ⟨F, hAtZero3, f1, f2⟩ := lift ζ (g2.trans hLeAck) w n d.factorial k1_2 fun m => by
    rw [← theta_structure_properties, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (cartanForm_map_one m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [k2, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.pairSub le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (HeightInputs3.le_ack_iterate2 hBoundA1 (Le.mul (Le.of_le2 (AlgebraicHeight.support_card_and_exponent_bounds (c.trans hLeAck) (g2.trans hLeAck))
      (Le.pow (Le.add D Le.discriminant_estimates_le_bound) (Le.add D Le.discriminant_estimates_le_bound))) (Le.mul (Le.add D Le.discriminant_estimates_le_bound) (Le.mul (Le.factorial3 D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (HeightInputs3.le_ack_iterate2 hBoundA1 (Le.add D D))) (by positivity) (by positivity)), k, hAtZero3⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem exists_cut_out (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : RankPresentation r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, productCoeff R P ∧ ∃ k, P.IsHomogeneous k) ∧ StepFiber X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨AlgebraicHeight.boundedPoly_rename (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact AlgebraicHeight.of_int_cast_abs_le (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (adjugateTracePairing : complexEquivalenceExtension) (b : ScaleAtLeast65536 R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include adjugateTracePairing b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : coeffBound2 R fun x => ∃ p ∈ X, NonzeroScalarProportional (θ' p) x) : coeffBound2 (A 9 R) (scaledThetaPairs X θ θ) := by
  have := equivalenceExtension.hcLe3 adjugateTracePairing b
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨c⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, NonzeroScalarProportional (θ' p) x) = S at g
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) g).comp
  have k : coeffBound2 ((hcLe3 b).affineLineGrading 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := predicate_bound_at_level (hcLe3 b) 9
  subst hS
  unfold A
  refine (congrArg (coeffBound2 _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (defectIdeal : LatticeIndexBound) (g : coeffBound2 R (scaledThetaPairs X θ θ'))
include defectIdeal g
theorem bound_of_cutOut_cover (v : IsCutOutByHomogeneousEquations X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, NonzeroScalarProportional (θ' p) (θ' q)) {w ω : ℕ} (d : CoordinateRelationDegreeBound θ' w ω W) :
    CoordinateRelationDegreeBound θ' w (A 27 (A 9 R)) W := fun a => by
  have hLeAck2 := AlgebraicHeight.le_ack_iterate2 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.eq_zero_of_zsmul_eq_zero b (k := 1)).trans (hLeAck2.trans (AlgebraicHeight.le_ack_iterate2 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : coeffBound2 (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, scaledThetaPairs X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := equivalenceExtension.hcLe3 adjugateTracePairing b
    have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨c⟩
    have : levelPowerOperator (hcLe3 b) (Fintype.card κ') 0 := ⟨c'⟩
    have : levelPowerOperator (hcLe3 b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) g).comp
    unfold A
    exact predicate_bound_at_level (hcLe3 b) 9
  have g' : coeffBound2 (A 9 R) (scaledThetaPairs X θ fun p => θ' p ∘ a) := by
    refine (congrArg (coeffBound2 _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, hAtZero3, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.preimage_basic_open_iff_ev_ne_zero hAtZero3
  have := mt (fun h => eval_eq_zero_of_homogeneous_vanishing (x := x) (b.trans hLeAck2) (c.trans hLeAck2) (z.trans hLeAck2) defectIdeal adjugateTracePairing g' (v.imp fun _ u => ⟨fun P m => coordDual_mono2 (u.1 P m) hLeAck2, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, hPNeZero⟩ := this
  refine ⟨P, fun e => hPNeZero (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, eval_smul_of_isHomogeneous11 o, p2 p m', mul_zero]
theorem integral_presentation_of_closed (algebraic_height_properties : algebraicHeightProperties) (kerFixedField : boundedPrimitiveElementStatement) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, productCoeff R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : Siegel2.F.Closed2 X' (coordForm Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, NonzeroScalarProportional (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      RankPresentation (A 20 R) 𝒢 ∧ RelationInput a (A 19 R) (A 19 R) ∧ V' = StepFiber X' Θ 𝒢 a := by
  have d : coeffBound2 R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (AlgebraicHeight.boundedPoly_rename (Prod.mk_left_injective ()) (t P m).1) (AlgebraicHeight.boundedPoly_C (AlgebraicHeight.bounded_zero3 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : coeffBound2 (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, scaledThetaPairs X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := equivalenceExtension.hcLe3 adjugateTracePairing b
    have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨c⟩
    have : levelPowerOperator (hcLe3 b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) g).comp
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) d).comp
    unfold A
    exact predicate_bound_at_level (hcLe3 b) 9
  have id := ((defectIdeal Unit _ _ _ () (b.trans (AlgebraicHeight.le_ack_iterate2 9 R)) (Nat.zero_le _) (c'.trans (AlgebraicHeight.le_ack_iterate2 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [AlgebraicHeight.A_comp_eq_add] at id
  obtain ⟨ζ, hOneLeZ2, dvd_of_hat_eq_zero⟩ := exists_integral_descent_generator algebraic_height_properties kerFixedField (b.trans (AlgebraicHeight.le_ack_iterate2 (9 + 9) R)) (c'.trans (AlgebraicHeight.le_ack_iterate2 _ R))
  simp only [AlgebraicHeight.A_comp_eq_add] at hOneLeZ2 dvd_of_hat_eq_zero
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | RankPresentation (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, hOneLeZ2, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, hHomog⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := dvd_of_hat_eq_zero _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [hHomog μ, AlgebraicHeight.bounded_zero3 (AlgebraicHeight.one_le_of_bounded (hHomog μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (homogeneous_component_eval_eq_zero (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', hWSpec, hWBound⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((eval_smul_of_isHomogeneous11 q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (eval_smul_of_isHomogeneous11 p _ _).trans (mul_eq_zero_of_right _ (hWBound ▸ (e.le hWSpec).2 _ n))
end ShimuraComponentBounds.EntrywiseAnalyticAt
