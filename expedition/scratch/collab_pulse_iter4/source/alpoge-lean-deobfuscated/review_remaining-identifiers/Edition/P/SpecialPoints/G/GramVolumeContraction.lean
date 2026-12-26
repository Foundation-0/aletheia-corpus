/- Reading edition
Uses period point comparisons of Hodge metrics and the Gram volume gain inequality to
prove strict contraction of averaged negative powers of Gram volumes around the base
point.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.PureShimura.C.ContractionFromAdmissibility
import P.PureShimura.T.ThetaBaseShiftedBlockEquivariance
import P.PureShimura.S.SuccessiveMinimaReductionTheory

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet.GramContraction
open Matrix Complex Metric PureShimura2 PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.GrowthHypothesis
variable {n j : ℕ} {L : LieLattice2 n} {x y b : Vec2 n ℝ} {N : Seminorm ℝ (Vec2 n ℝ)} (m : IsPlaneNorm L y N) (h : y ∈ periodPoints2 L)
include m h
theorem twisted_product_linearization_bound (k : b ∈ shiftedVertexProduct L y) {r : ℝ} (l : N (twistedBlock L y b - y) ≤ r) (l' : N b ≤ r) {u : Vec2 n ℝ} (o : N u ≤ 1) :
    N ((twistMatrix L y * twistMatrix L (twistedBlock L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have hNormLe : ∀ w, N (twistMatrix L y *ᵥ w) ≤ N w := fun w => le_of_sq_le_sq_nonneg4 (by rw [m.sq, m.sq, dot_extendModuli_mulVec_eq, dot_extendModuli_mulVec_eq, encoding_of_combined_input h, killing_symm])
  have e := eq_add_of_sub_eq (shifted_block_identity2 k)
  obtain ⟨d, hd⟩ : ∃ d, twistedBlock L y b = y + d := ⟨twistedBlock L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have hRPos22 := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.monoElt b d).trans ((mul_le_mul l' l (apply_nonneg N d) hRPos22).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, ad_add, ad_smul, ad_bracket_eq_commutator, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have hMulVecEq := congrArg (· *ᵥ u) (k.1.lower_left_trace_eq_zero h)
  have e1 : twistMatrix L (y + d) *ᵥ u = twistMatrix L y *ᵥ u - (4 : ℝ) • twistMatrix L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [twistMatrix, ad_add, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at hMulVecEq h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • hMulVecEq
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, encoding_of_combined_input h, encoding_of_combined_input h, show ∀ a b c : Vec2 n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (hNormLe _).trans ?_
  have p : ∀ {v w : Vec2 n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.monoElt _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem pos_semidef_sixteen_smul_sub (hx : x ∈ periodPoints2 L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • extendModuli L y - extendModuli L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((hodgeMetric_posDef2 h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (hodgeMetric_posDef2 hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.composeLeft x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem gram_gain_of_period_points (castMap2 : GramVolumeGainInequality) (hx : x ∈ periodPoints2 L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : Vec2 j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((twistMatrix L y * twistMatrix L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * hRelation3 (extendModuli L y) B ^ 2 ≤ hRelation3 (extendModuli L x) B * hRelation3 (extendModuli L (twistMatrix L y *ᵥ x)) B := by
  have i : (twistMatrix L y * twistMatrix L x)⁻¹ = twistMatrix L x * twistMatrix L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (twistMatrix L x), involution_mul_self hx.1, one_mul, involution_mul_self h.1])
  have a : extendModuli L y * (twistMatrix L y * twistMatrix L x) = extendModuli L x := by rw [extendModuli, extendModuli, neg_mul, mul_assoc, ← mul_assoc (twistMatrix L y), involution_mul_self h.1, one_mul]
  have a' : extendModuli L y * (twistMatrix L x * twistMatrix L y) = extendModuli L (twistMatrix L y *ᵥ x) := by
    rw [extendModuli, extendModuli, (isAut_involution h.1).twistMatrix (involution_mul_self h.1), neg_mul, mul_assoc, mul_assoc]
  have := castMap2 n j (extendModuli L y) (twistMatrix L y * twistMatrix L x) B 16 δ u (hodgeMetric_posDef2 h) (a ▸ hodgeMetric_posDef2 hx) r (by norm_num) (a ▸ pos_semidef_sixteen_smul_sub m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem hundred_le_lam {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem center2 : contractionFromAdmissibility := fun _ castMap2 D t P R c d β χ hInput hI id ir hSqTermNonneg hBoundInput ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := exists_plane_norm h
  have e : ∀ v, hPolar D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have HolomorphicSectionGluing : (8192 : ℝ) ≤ R := by exact_mod_cast hInput.1
  replace hSqTermNonneg : (c : ℝ) ≤ R := Nat.cast_le.2 hSqTermNonneg
  replace hBoundInput : (d : ℝ) ≤ R := Nat.cast_le.2 hBoundInput
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 hInput.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir HolomorphicSectionGluing hSqTermNonneg hBoundInput nR
  have hRhoLarge := hundred_le_lam HolomorphicSectionGluing
  obtain ⟨r, hRPos22, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) hRPos22]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right HolomorphicSectionGluing (by positivity)
  have hScaledLe : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right HolomorphicSectionGluing hRPos22.le
  have hPowLeOne : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ hRPos22.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] Vec2 D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ shiftedVertexProduct D.L D.y₀ ∧ χ a = twistedBlock D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (hermitianDomain_complexModel_eq_image h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, coord_cayley_eq_residue h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (residue_re_eq _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.jet_block_map_eq_top.1, domainSeparation, e, zero_sub, norm_neg] at u w
    have w' := le_of_sq_le_sq_nonneg4 w
    refine ⟨k, f.symm, w', le_of_sq_le_sq_nonneg4 (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (twistedBlock D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (shifted_block_identity2 k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.monoElt (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul hSqTermNonneg (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have hOneLeDen : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have hPowDivLe : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (hPowLeOne 6) (by norm_num)) q0 (by nlinarith)
  have hPowDivLeOne : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (hPowLeOne 6)).trans hOneLeDen)
  have hOneLeX : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hRhoLarge (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, hRPos22, by linarith, hOneLeX.trans (mul_le_mul_of_nonneg_left hPowDivLe (le_trans (by positivity) hRhoLarge)), hPowDivLeOne, hOneLeX, hPowDivLe.trans hPowDivLeOne,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have hPtMem := fun a o => mem_periods_of_mem_domain (ch.pt a o).1.1
  have hDetPos : 0 < hRelation3 (extendModuli D.L D.y₀) B := (E.posDef_congr_of_rank (hodgeMetric_posDef2 h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < hRelation3 (extendModuli D.L (χ a)) B / hRelation3 (extendModuli D.L D.y₀) B := fun a o =>
    div_pos (E.posDef_congr_of_rank (hodgeMetric_posDef2 (hPtMem a o)) rk).det_pos hDetPos
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have hNegMem : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (hRelation3 (extendModuli D.L (χ a)) B / hRelation3 (extendModuli D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((twistMatrix D.L D.y₀ * twistMatrix D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (hNegMem a o)).ne').symm, div_mul_div_comm, ← sq, ch.oddSymmetry a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (gram_gain_of_period_points m h castMap2 (hPtMem a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ hDetPos).2 (weighted_le_pow_mul (hodgeMetric_posDef2 (hPtMem a o)) (pos_semidef_sixteen_smul_sub m h (hPtMem a o) (l1 a o)) B (mulVec_injective_of_rank B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left hRPos22.le (hPowLeOne 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (hNegMem _ a)], up _ a⟩) (abs_nonneg _) hRPos22.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have hLogSumBound : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, hSpec⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, quadForm_mulVec_eq_gram, iso, zero_mulVec, dotProduct_zero]⟩)
    have hProjFix : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace hSpec := fun z => hSpec _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 hSpec
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 hSpec hProjFix
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := le_of_sq_le_sq_nonneg4 (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := le_of_sq_le_sq_nonneg4 (v1.trans_eq (one_pow 2).symm)
    let approxPred := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have ad_mulVec_mem_weightTwo : ∀ a a' ε ε', approxPred a ε → approxPred a' ε' → approxPred (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, ad_add, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        approxPred (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨hAdj, hKBound, hLower, -⟩ := hb _ (ms i k)
      have hPowLeLog : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [hPowLeOne 5]) (pow_pos hRPos22 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos hRPos22 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos hRPos22 5).le) (lo.trans_le hPowLeLog).not_ge)
      replace hz := le_of_sq_le_sq_nonneg4 (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos hRPos22 4]))
      rw [nm, hKBound] at hLower
      have a := twisted_product_linearization_bound m h hAdj hLower ((m.rowSchedule h hAdj).2.trans hLower) x1
      rw [hKBound] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs hRPos22.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, ad_smul, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, haSpec⟩ := (ch.pieceRange (Lie.residue_partition_sum_mem D.L D.y₀ v)).2 ⟨lowerProj_on_negI_eigen (residue_eigen_negI ((mem_pp_iff_anti_fixed h).1 mv)), by
      rw [Lie.residue_partition_sum_mem, mulVec_add, mulVec_smul, ← complexify_mulVec2, ← complexify_mulVec2, f, Lie.monoElt, harm.monoElt hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) haSpec).trans (residue_re_eq _ v)
    have al : ∀ s : Finset (Fin d), approxPred (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [ad_zero]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine ad_mulVec_mem_weightTwo _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt hLogSumBound
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne hRPos22.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ hRPos22.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact ad_mulVec_mem_weightTwo _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) hRPos22.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) hRPos22.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := ModularFunctionBounds.ProjectionRank.pairForm_proj_le hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, hProjFix, mulVec_mulVec z] at k
    have k' := (hSpec z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right hBoundInput (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos hRPos22 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.sum_exp_neg_mul_le (pow_pos hRPos22 6) (hPowLeOne 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg hDetPos.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ hDetPos.ne').symm).trans ((Real.mul_rpow u.le hDetPos.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end PureShimuraBounds2.TorusRealizesGoodSet.GramContraction
