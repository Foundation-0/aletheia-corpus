/- Reading edition
Defines determinants of isotropic integral lattices against the imaginary part of a Siegel
point, proving positivity, symplectic invariance and uniform lower bounds on Siegel sets.
-/

import P.PureShimura.H.HolomorphicPeriodDeterminants
import P.PureShimura.U.UnipotentFlowFactorAnalysis
import P.PureShimura.G.GramDeterminantAdmissibility
import P.Siegel.T.ThetaLevelGroupStructure
import P.Siegel.S.SiegelTranslationsAndCompactReduction

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Complex
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR IsInfinitesimallySymplectic complex_structure_properties gram_bounds extendModuli thetaConstantAtLevel IsReduced3)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
variable {g M : ℕ} {τ : CoordinateFamily g} {S : Matrix (SymplecticIndex g) (Fin g) ℝ} {β : ℝ}

def IsIntegralLagrangian (S : Matrix (SymplecticIndex g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (SymplecticIndex g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def periodDeterminant (τ : CoordinateFamily g) (S : Matrix (SymplecticIndex g) (Fin g) ℝ) : ℝ := (Sᵀ * extendModuli τ * S).det
def complexPeriodDet (τ : CoordinateFamily g) (S : Matrix (SymplecticIndex g) (Fin g) ℝ) : ℂ := (periodGraphQuotient τ * S.map ofReal).det
def nu2 (M : ℕ) (τ : CoordinateFamily g) : ℝ := (‖thetaConstantAtLevel M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem eq_re_add_im (τ : CoordinateFamily g) : τ = local_rules (τ.map re) + I • local_rules (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem det_eq_norm_sq (h : τ ∈ siegelProof g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : periodDeterminant τ S * (τ.map im).det = ‖complexPeriodDet τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have hMulInv := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have hReSymm : (τ.map re)ᵀ = τ.map re := h.1.map _
  have hImSymm : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := eq_re_add_im τ
  rw [periodDeterminant, complexPeriodDet, extendModuli, hcLe2, ← fromRows_toRows S, periodGraphQuotient, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = local_rules (A - X * B) - I • local_rules (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (local_rules a - I • local_rules b)ᴴ = local_rules aᵀ + I • local_rules bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [Siegel2.GaloisActionOnDomainPoints.realToComplex_apply]
  have hProdExpand : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (local_rules a + I • local_rules b) * local_rules Z * (local_rules d - I • local_rules e) =
      local_rules (a * Z * d + b * Z * e) + I • local_rules (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have hDetEq := congrArg det (hProdExpand (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (local_rules a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, hReSymm, hImSymm,
    mul_assoc Bᵀ Y, hMulInv, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at hDetEq
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast hDetEq]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem lattice_det_pos (h : τ ∈ siegelProof g) (l : IsIntegralLagrangian S) : 0 < periodDeterminant τ S :=
  (((complex_structure_properties g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ siegelProof g) (l : IsIntegralLagrangian S) (exists_injective_family_of_distinct_fibers : 0 < β) (b : ∀ i j, |(hcLe2 τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (SymplecticIndex g) ^ 2 + 1) * β) ^ g * periodDeterminant τ S := by
  obtain ⟨a1, -, a2, -⟩ := (complex_structure_properties g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (SymplecticIndex g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : extendModuli τ * (hcLe2 τ * J (Fin g) ℝ) = -1 := by rw [extendModuli, neg_mul, mul_assoc, ← mul_assoc (hcLe2 τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize hcLe2 τ * J (Fin g) ℝ = N at b e
  have hOrderAux : (t • extendModuli τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have hCoordLe : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have k1_2 : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (SymplecticIndex g) • Fintype.card (SymplecticIndex g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [hCoordLe i, hCoordLe j, sq_nonneg (v i + v j)], by
        nlinarith [hCoordLe i, hCoordLe j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) exists_injective_family_of_distinct_fibers.le
    have k2 := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have hDotEq : (N *ᵥ v) ⬝ᵥ extendModuli τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (extendModuli τ)ᵀ = extendModuli τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have hBetaDotNonneg : 0 ≤ β * v ⬝ᵥ v := mul_nonneg exists_injective_family_of_distinct_fibers.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, hDotEq, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at k1_2 k2 ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (det_le_det_add _ _ p (hOrderAux.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem uniform_lower_bound_on_siegel_set {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : CoordinateFamily g) S, IsReduced3 c τ → IsIntegralLagrangian S → ε ≤ periodDeterminant τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (SymplecticIndex g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have hOrderAux : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → CoordinateFamily g := fun ζ => local_rules (τ.map re) + I • local_rules Y + ζ • local_rules (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, Siegel2.GaloisActionOnDomainPoints.realToComplex_apply, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ siegelProof g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map hOrderAux.1 _).smul _), s1 ζ ▸ p.add_posSemidef (hOrderAux.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.exists_poly_det_quadratic (periodGraphQuotient (σ 0) * S.map ofReal) (fromCols 0 (-local_rules (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = complexPeriodDet (σ ζ) S := fun ζ => by
    have : periodGraphQuotient (σ ζ) = periodGraphQuotient (σ 0) + ζ • fromCols 0 (-local_rules (τ.map im - Y)) := by
      ext i (j | j) <;> simp [periodGraphQuotient, σ, -map_sub, add_comm]
    rw [hq, complexPeriodDet, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := EntrywiseAnalyticAt.Y.mono q fun ζ z o => (mul_pos (lattice_det_pos (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [det_eq_norm_sq (s2 ζ z) l.1, ← hq, o]; simp)
  have hSZero := s1 0
  rw [zero_im, zero_smul, add_zero] at hSZero
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (eq_re_add_im τ).symm] at k
  rw [det_eq_norm_sq r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← det_eq_norm_sq (s2 0 le_rfl) l.1, hSZero, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [hcLe2, hSZero, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, Siegel2.GaloisActionOnDomainPoints.realToComplex_apply]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem siegel_mem_action (γ : Siegel2.SubFamily g) (h : τ ∈ siegelProof g) : Siegel2.act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨l1, hL1Mem, -, hL1Spec⟩ := gram_bounds g
  exact l1 _ τ ▸ ((hL1Spec _ (hL1Mem γ).1).2 τ h).1
theorem symplectic_cast (γ : Siegel2.SubFamily g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem inverse_of_form_preserving (γ : Siegel2.SubFamily g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem IsIntegralLagrangian.act2 (l : IsIntegralLagrangian S) (γ : Siegel2.SubFamily g) : IsIntegralLagrangian (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← symplectic_cast γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← inverse_of_form_preserving (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem lattice_det_action_invariant (γ : Siegel2.SubFamily g) (h : τ ∈ siegelProof g) : periodDeterminant (Siegel2.act2 γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = periodDeterminant τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * hcLe2 τ = hcLe2 (Siegel2.act2 γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (Siegel2.GaloisActionOnDomainPoints.integral_action_preserves_siegel gram_bounds γ h).2
  rw [periodDeterminant, periodDeterminant, extendModuli, extendModuli]
  nth_rw 2 [← symplectic_cast γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : Siegel2.GradingRep g M 𝒯)
include L
theorem invariant_under_symplectic (γ : Siegel2.SubFamily g) (h : τ ∈ siegelProof g) : nu2 M (Siegel2.act2 γ.1 τ) = nu2 M τ := by
  have d := (((gram_bounds g).2.1 γ).2 τ h).1
  have v := R.det_imaginary_transform (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := Siegel2.act2 γ.1 τ) (W := Siegel2.den γ.1 τ) (by
    rw [show local_rules (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, periodGraphInclusion, periodGraphInclusion, fromRows_mul, Siegel2.act2,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, Siegel2.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (symplectic_cast γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (siegel_mem_action γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [nu2, nu2, (Siegel2.theta_level_group_properties g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem exists_lower_upper_bounds : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ siegelProof g, (∀ S, IsIntegralLagrangian S → ε ≤ nu2 M τ * periodDeterminant τ S) ∧
    ∀ β > 0, (∀ i j, |(hcLe2 τ * J (Fin g) ℝ) i j| ≤ β) → nu2 M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, hLSpec, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := uniform_lower_bound_on_siegel_set (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (SymplecticIndex g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := hLSpec τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((Siegel2.siegel_translation_and_compactness g).2.1 _ _ _ c0 l r)
  rw [← invariant_under_symplectic L γ m, nu2]
  refine ⟨fun S s => ?_, fun β exists_injective_family_of_distinct_fibers k => ?_⟩
  · rw [← lattice_det_action_invariant γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.act2 γ)) e0.le (by positivity)
  have s : IsIntegralLagrangian (fromRows 1 0 : Matrix (SymplecticIndex g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have k1_2 := low m (s.act2 γ⁻¹) exists_injective_family_of_distinct_fibers k
  have k2 := det_eq_norm_sq r.1 s.1
  rw [← lattice_det_action_invariant γ m, inverse_of_form_preserving] at k1_2
  rw [show complexPeriodDet _ _ = 1 by simp [complexPeriodDet, periodGraphQuotient, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at k2
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le k1_2).trans_eq (by rw [mul_assoc, k2, mul_one])) r.1.2.det_pos.le (by positivity)

end PureShimura2.SubdataAndModularForms.U
