/- Reading edition
Shows p-adic torus elements are diagonal with prime power norms, and approximates
unipotent and diagonal scalings by rational isogenies of p-power degree lying in the level
three subgroup.
-/

import P.PureShimura.I.IsogenyRelationsAndLevelSubgroups

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Datum2 K Polynomial IsLocalRing
open L (harm)
open Lie (isAutomorphismMatrix)
open Transfer4 (queryKey WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open E (toPadicSquareMatrix)

theorem exists_padic_embedding {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem padicNorm_int_eq_one_of_lt {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem algebraic_mem_valuationRing_of_large_prime {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, hDelta, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have hAeval := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at hAeval f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have hIntegralMem : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := hIntegralMem θ i
  obtain ⟨w, hw⟩ := hIntegralMem _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.hMemIff14 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← valuation_lt_one_iff7]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have hAevalZero : aeval θ f = 0 := Subtype.ext ((ev f).trans hAeval)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (padicNorm_int_eq_one_of_lt hDelta (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero fact_prime).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := residue_frobenius_pow e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, hAevalZero, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans hAevalZero)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [hOneLeZ2, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (dvd_of_hat_eq_zero.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.hMemIff14 _).2 (by rw [← x, n, norm_div, padicNorm_int_eq_one_of_lt d0 (by omega), div_one]; exact z.2)⟩

variable {H : WeightedLieData n l}
theorem torus_element_diagonal_padic {t : SquareMatrix n ℚ_[p]} (h : t ∈ FiniteGrowthAlgebra.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : Vec2 n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 fact_prime.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem exists_cartan_with_weights (σ : FiniteGrowthAlgebra.Std H) (ν : Fin l → ℤ) : ∃ h : Vec2 n ℂ, FiniteGrowthAlgebra.IsZeroWeightSupported H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : FiniteGrowthAlgebra.TaggedIndex H ℂ := σ.hRelation3 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.tripleUltrafilter (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.ad_smul, FiniteGrowthAlgebra.coeff_operator_eigen_eq, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.inducedMap i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.apply_eq_zero_of_ad_mem (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem diagonal_of_fixes_cartan (σ : FiniteGrowthAlgebra.Std H) {g : SquareMatrix n ℂ} (a : harm H.L g) (f : ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := exists_cartan_with_weights σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem homogeneous_conj_transfer {R : Type} [CommRing R] {L L' : LieLattice2 n} {P Q g : SquareMatrix n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : harm L' g) : harm L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : Datum2}
variable (D p) in
def pPowerSubmonoid : Submonoid (SquareMatrix D.n ℚ) where
  carrier := {β | (∃ j, IsBoundedIsogeny D D (p ^ j) β) ∧ auxWidth p β ∈ levelCongruenceSet D p 3}
  one_mem' := ⟨⟨0, absoluteHeight_self⟩, by rw [adelic_map_one]; exact one_mem_levelSet⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact isogeny_trans a a'⟩, by rw [adelic_map_mul]; exact levelSet_mul_mem b b'⟩
theorem unipotent_le_closure_isogenies (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (hModelBound7 : E.SourceSlot D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((pPowerSubmonoid p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', hTwoPowAckFour, hTwoPowAckFive⟩, hAckFourSix⟩, a7⟩ := approximate_nilpotent_ad_exp D p 3 Z hModelBound7 three_pos (finiteness_branch_of_auxiliary_results h3) z ε ε0
  have k := absoluteHeight_iff.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, hom_inv a1 a3, ⟨A, hTwoPowAckFour⟩, A', hTwoPowAckFive⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, padic_mem_levelSet_of_pPower k hAckFourSix⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem isogeny_coprime_degree_of_integral {d : ℕ} {α : SquareMatrix D.n ℚ} (h : IsBoundedIsogeny D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ IsBoundedIsogeny D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 h
  obtain ⟨d, A, d0, d1, e⟩ := exists_int_matrix_of_local_bound (p := 0) {⟨⟨p, fact_prime⟩, fact_prime.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (fact_prime.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (harm.killingMatrix2 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.killing_det_ne_zero D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : SquareMatrix D.n ℤ), queryKey (s • A) = (s : ℚ) • queryKey A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), absoluteHeight_iff.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show queryKey A.adjugate = (queryKey A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem exists_isogeny_approx_integral (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (hModelBound7 : E.SourceSlot D) (h3 : 3 < p) {v : SquareMatrix D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : SquareMatrix D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ pPowerSubmonoid p D, ∀ i j, ‖(A * toPadicSquareMatrix γ * B : SquareMatrix D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : SquareMatrix D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, scaled_C_zero_add_beta_le_C_zero_aux, rfl⟩ := _root_.mem_closure_iff.1 (unipotent_le_closure_isogenies approximate_nilpotent_ad_exp hModelBound7 h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, scaled_C_zero_add_beta_le_C_zero_aux, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem curve_valuation_ratio_cases {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem diagonal_mem_matrix_ring {V : ValuationSubring ℂ} {d : Vec2 n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem ratMatrix_fixes_span {𝔱 : RationalSubspace n} {β : SquareMatrix n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : Vec2 n ℂ} (m : x ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 n ℝ)))) :
    ratMatrixToComplex β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : realMatrix β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.realSpan_le_iff (W := LinearMap.eqLocus (realMatrix β).mulVecLin .id)).2
    (fun a m => (L.realMatrix_mulVec_cast β a).trans (congrArg countable_algebraicClosure_rat (h a m))) m)
  have e : ratMatrixToComplex β = (realMatrix β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show ratMatrixToComplex β *ᵥ permutationTags y = permutationTags y
  rw [e, ← L.complexify_mulVec2, this]
theorem exists_isogeny_diagonal_scaling {C : D.ThetaFamilyData} (e : Environment D C p) {H : WeightedLieData D.n l} (σ : FiniteGrowthAlgebra.Std H) {P Q : SquareMatrix D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (hSpanMem14 : ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H x → P *ᵥ x ∈ Submodule.span ℂ (permutationTags '' (project2 e.𝔱 : Set (Vec2 D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ pPowerSubmonoid p D, ∃ w, ratMatrixToComplex β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := exists_cartan_with_weights σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have hMulVecInj := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : SquareMatrix D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, hBetaEq9⟩, hBetaSpec12, hBetaSpec, hBetaBound⟩ := e.exists_iterated_contraction.upperRay _ (hSpanMem14 _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (hMulVecInj c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : ratMatrixToComplex β * P = P * diagonal (Q * ratMatrixToComplex β * P).diag := by
    rw [diagonal_of_fixes_cartan σ (homogeneous_conj_transfer (g := ratMatrixToComplex β) i₀ e₀ (isHom_intMatrixToReal (Rat.castHom ℂ) hBetaEq9.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ratMatrix_fixes_span hBetaSpec12 (hSpanMem14 x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, hBetaEq9⟩, padic_mem_levelSet_of_pPower hBetaEq9 hBetaSpec⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, hBetaBound _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (hMulVecInj (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem torus_scaling_assembly (rel : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) (exists_decomp4 : FiniteGrowthAlgebra.IwasawaDecomposition) (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : TorsionCongruenceHypothesis := fun D C g s => by
  have hModelBound7 := (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1
  obtain ⟨σ, u₀, al, e₀, hSpanMem14⟩ := g.model_bound_of_growth_and_coordinates
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, exists_decomp4⟩ := exists_decomp4 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, hQEntriesAlgebraic⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : SquareMatrix D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => algebraic_mem_valuationRing_of_large_prime (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => algebraic_mem_valuationRing_of_large_prime (hQEntriesAlgebraic x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := exists_padic_embedding e.toLoc
  have hSigmaFixesQ : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toDominatesLogIterates.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P hMulBound6 BinaryPolynomial2 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q hPowLe14 IsGoodPrime using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ hSigmaFixesQ i j)
  obtain ⟨P, hMulBound6⟩ : ∃ P, ι.mapMatrix P = e.toDominatesLogIterates.P₀ := ⟨P, Matrix.ext hMulBound6⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext hPowLe14⟩
  rw [← hMulBound6] at e₀ hSpanMem14 i₀ BinaryPolynomial2
  have hMapMatrixInjective : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := hMapMatrixInjective (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toDominatesLogIterates.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => hMapMatrixInjective (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), ad_map_ringHom, ad_map_ringHom, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have hMapPhi : ∀ β, ι.mapMatrix (φ β) = ratMatrixToComplex β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → FiniteGrowthAlgebra.withinBounds c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.hMemIff14 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (fact_prime.coprime_iff_not_dvd.2 (mt fact_prime.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have hTopCondition : ∀ c, c < p → FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (hTopCondition c₁ (by omega))
  obtain ⟨-, hTopRelation, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, hKMem, hDeltaRelation⟩ := ((aut _ (hTopCondition c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (admissible_mul_inv h)).map φ)).mul (.of_mul_eq_one _ i₁), homogeneous_conj_transfer i₁ e₁ (isHom_intMatrixToReal _ h.2.1.1)⟩).exists
  obtain ⟨k', hKPrimeMem, hKPrimeRelation⟩ := (r2 k (r1 ▸ hKMem)).2.2
  obtain ⟨u, u1, t, t1, k₀, hBaseKMem, rfl⟩ := (exists_decomp4 ⊤ _ _ (ok c₃ (by omega)) k' hKPrimeMem).2
  obtain ⟨k₁, hNewKMem, hNewKRelation⟩ := (hTopRelation k₀ hBaseKMem).2.2
  obtain ⟨b, hBMem, hBSpec⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← hBSpec, mul_smul, hDeltaRelation, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← hNewKRelation, ← mul_assoc (u * t),
      ← mul_assoc k, hKPrimeRelation, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem hBMem (intCast_mem _ _)) (hTopRelation k₁ hNewKMem).2.1
  obtain ⟨v, v1, v2⟩ := intertwine_unipotent_of_section i₁ e₁ (unipotentRadical_le_expGroup σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := torus_element_diagonal_padic t1
  obtain ⟨β, hBetaEq9, w, dg, hBetaSpec12⟩ := exists_isogeny_diagonal_scaling e σ i₀ e₀ hSpanMem14 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fact_prime.ne_zero
  have hMappedTauNonzero : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 fact_prime.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonal_mem_matrix_ring fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toDominatesLogIterates.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (hBetaSpec12 i) ((e.hMemIff14 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have hMapPMem : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomial2
  have hMapQMem : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := IsGoodPrime
  have m₃ := mul_mem (mul_mem (mul_mem hMapPMem m₁) m₂) hMapQMem
  rw [map_mul, map_mul, map_mul, map_mul, curve_valuation_ratio_cases (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [hMapPhi, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (hMappedTauNonzero i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, scaled_C_zero_add_beta_le_C_zero_aux, x1⟩ := exists_isogeny_approx_integral approximate_nilpotent_ad_exp hModelBound7 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.hMemIff14 _).1 (m₃ i j))
  obtain ⟨⟨j, hJSpec⟩, y2⟩ := mul_mem scaled_C_zero_add_beta_le_C_zero_aux hBetaEq9
  obtain ⟨d', hOneLeZ2, dvd_of_hat_eq_zero⟩ := isogeny_coprime_degree_of_integral (p := p) (isogeny_trans h hJSpec) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, hOneLeZ2, dvd_of_hat_eq_zero, admissible_inv hJSpec, eqv_of_congr three_pos (by rw [← padic_inv_eq_of_admissible hJSpec, adelic_map_one]; exact (levelSet_inv_mem h3 y2).2.1),
    by rw [mul_assoc, admissible_mul_inv hJSpec, mul_one]⟩

end PureShimura2.LatticeModel.B
