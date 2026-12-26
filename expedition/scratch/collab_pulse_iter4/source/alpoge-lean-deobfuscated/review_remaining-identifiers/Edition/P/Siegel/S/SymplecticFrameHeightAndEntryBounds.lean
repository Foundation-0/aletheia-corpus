/- Reading edition
Bounds the entries of the complex structure matrix and the degree and size of supporting
fields for symplectic integer frames, using trace conditions and explicit tower growth
functions.
-/

import P.Siegel.P.PositiveMarginCommutingPoints
import P.SpecialSubvarieties.P.PolynomialCutoutSetsAndAnalyticPropagation
import P.Siegel.E.ExplicitTowerBoundDerivations

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_transported_frame_same_trace (h3 : hCoordBounds) (hComp10 : GaloisInverseAndCommutantTransport) (hK6 : ThetaMatrixArithmetic.baseKernel) {σ} {τ₁ τ₁' : CoordinateFamily g} {v} (m₁ : GaloisCompatibleData σ τ₁ τ₁' v) {t : MatrixFamily g ℤ}
    (p : RationalSlTwoFrame ⊤ t τ₁) (hs : IsInfinitesimallySymplectic t) : ∃ t', IsInfinitesimallySymplectic t' ∧ RationalSlTwoFrame ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, hVSpec⟩ := (hComp10 g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, hTSpec⟩ := contract2 hComp10 m₁ (p.2 _ p.1 rfl)
  have hInvMul7 : ∀ N, 0 < N → reduce2 N (v' N) * reduce2 N (v N) = 1 := fun N hN => by
    rw [← map_mul, matrix_congr_iff_exists_smul.1 (hVSpec N hN), map_one]
  have hMulInv14 := fun N hN => mul_eq_one_comm.1 (hInvMul7 N hN)
  have hCongr := fun N hN => matrix_congr_iff_exists_smul.1 (hTSpec N hN)
  simp only [map_mul] at hCongr
  have hConjRel : IsModularlyIntertwined v' (intStep ⊤) (intStep ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, matrix_congr_iff_exists_smul.2 (by
    simp only [map_mul, mul_assoc, hMulInv14 N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (eq_zero_of_posDef_adjoint_trace (hVSpec _ (Nat.succ_pos _))
      (hTSpec _ (Nat.succ_pos _)) (matrix_congr_iff_exists_smul.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : MatrixFamily g ℤ, reduce2 n.succ Aᵀ = (reduce2 n.succ A)ᵀ := fun _ => rfl
    have hCongrN := congrArg (reduce2 n.succ) hs
    have hSum8 := hMulInv14 _ n.succ_pos
    have hStep53 := hCongr _ n.succ_pos
    have hTransposeSum := congrArg transpose hSum8
    have hTransposeAux := congrArg transpose hStep53
    rw [← sub_zero (_ + _)]
    refine matrix_congr_iff_exists_smul.2 ?_ i j
    simp only [matrix_congr_iff_exists_smul, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk hCongrN hTransposeSum hTransposeAux ⊢
    generalize reduce2 _ (v _) = a, reduce2 _ (v' _) = a', reduce2 _ t = s, reduce2 _ t' = s', reduce2 _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← hTransposeAux, ← mul_assoc, mul_assoc _ s', ← hStep53, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, hCongrN, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← hSum8]
    nth_rw 1 [hSum8, ← hTransposeSum]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := exists_int_multiple A
    refine ((rationalCentralizer τ₁').smul_mem_iff hc).1 (e1 ▸ (hK6 (SymplecticIndex g)).2 (rationalCentralizer τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := controlled_approx_of_same_point h3 hK6 ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := hConjRel _ hp A' trivial
    obtain ⟨A₀, n1, neg_one_zpow_mul_self3, hNormLe28⟩ := H N B hB (by
      have hCongrE := congrArg (reduce2 (e * N)) (intToRat_injective (A := A' * t') (B := t' * A') (by
        rw [rat_matrix_mul, rat_matrix_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have hOneLeITwo := hInvMul7 _ hp
      have hSum8 := hMulInv14 _ hp
      have hStep53 := hCongr _ hp
      simp only [matrix_congr_iff_exists_smul, map_mul] at e2 hCongrE ⊢
      generalize reduce2 (e * N) (v _) = a, reduce2 (e * N) (v' _) = a', reduce2 (e * N) t = s, reduce2 (e * N) t' = s',
        reduce2 (e * N) B = b, reduce2 (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, hOneLeITwo, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← hStep53, ← mul_assoc, hOneLeITwo, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * hSum8 * b' - b' * hSum8 * s' - hCongrE) * a)
    obtain ⟨ψ, hPsiFirst, hPsiSecond⟩ := contract2 hComp10 m₁ (p.2 _ n1 (by rw [← rat_matrix_mul, neg_one_zpow_mul_self3, rat_matrix_mul]))
    refine ⟨ψ, hPsiFirst, matrix_congr_iff_exists_smul.2 ?_⟩
    have f1 := congr_of_congr_mul_level e2
    have f2 := congr_of_congr_mul_level (hPsiSecond _ hp)
    have hInvAux := congr_of_congr_mul_level (hVSpec _ hp)
    simp only [matrix_congr_iff_exists_smul, map_mul, map_one] at f1 f2 hInvAux hNormLe28
    rw [← one_mul (reduce2 N A'), ← mul_eq_one_comm.1 hInvAux, mul_assoc, f1, hNormLe28, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 hInvAux, mul_one]
  · rw [map_mul, map_mul, ← mul_one (reduce2 _ t'), ← hMulInv14 _ (Nat.succ_pos _), ← mul_assoc (reduce2 _ t'),
      ← hCongr _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, hInvMul7 _ (Nat.succ_pos _), one_mul]

theorem inf_symplectic_cast_real_iff {t : MatrixFamily g ℤ} : IsInfinitesimallySymplectic (intMatrixToReal2 t) ↔ IsInfinitesimallySymplectic t := by
  rw [IsInfinitesimallySymplectic, IsInfinitesimallySymplectic, ← toR_J, ← intToRat_J, toR_intCast2, show (intMatrixToReal2 t)ᵀ = intMatrixToReal2 tᵀ from rfl, ← intMatrixToReal_mul3, ← intMatrixToReal_mul3, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [intMatrixToReal2, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem trace_sq_cast_real (A : MatrixFamily g ℤ) : (intMatrixToReal2 A * intMatrixToReal2 A).trace = (A * A).trace := by
  rw [← intMatrixToReal_mul3, ← toR_intCast2, trace_to_real2, intToRat_trace, Rat.cast_intCast]

def lieSpanSingleton (t : MatrixFamily g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem small_span_of_entry_bound {t : MatrixFamily g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : ThetaMatrixArithmetic.Small2 (intStep (lieSpanSingleton (intToRat t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem abs_entry_le_of_trace_eq_zero (h1 : coefficientNorm2) {W : MatrixFamily g ℝ} {τ : CoordinateFamily g} (s : IsInfinitesimallySymplectic W) (f : CommutesWithRealPart W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : SymplecticIndex g}
    (k1_2 : ((D • single j i 1 - W) * hcLe2 τ).trace = 0) (hLower8 : ∀ a c, |W a c| ≤ b) :
    |hcLe2 τ i j| ≤ Fintype.card (SymplecticIndex g) + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (b * b)) := by
  have hTraceEq := abs_trace_mul_le2 h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at k1_2
  rw [← k1_2, abs_mul, abs_of_pos (one_pos.trans_le hD)] at hTraceEq
  have hTraceBound : |(W * W).trace| ≤ Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      ZilberPink3.ProjectiveVarieties2.abs_mul_entry_le_card_mul hLower8 hLower8 a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (hcLe2 τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (hcLe2 τ i j)]

theorem log_power_le_tower_bound {R d N : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (h : d ≤ GrowthBounds.E 9 R) (h' : (N : ℝ) ≤ GrowthBounds.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ GrowthBounds.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (GrowthBounds.real_le_E_succ_of_abs_le (k := 16) hR (by have := GrowthBounds.le_E 16 R; have := GrowthBounds.up (k := 16) h; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem exists_reduced_conjugate_bounded {M R : ℕ} (G : GrowthBounds.Good g M R) : ∀ t : MatrixFamily g ℤ, ∀ τ ∈ siegelProof g, IsInfinitesimallySymplectic t → RationalSlTwoFrame ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : SubFamily g) (t' : MatrixFamily g ℤ),
      IsReduced3 (1 / N.reduce2 g) (act2 γ.1 τ) ∧ IsInfinitesimallySymplectic t' ∧ RationalSlTwoFrame ⊤ t' (act2 γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ GrowthBounds.E 8 R := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, hRedBound2, c0, hcR, B, red, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  obtain ⟨c', hKappaLe16, c1, hNewConstBound⟩ := explicit_reduced_metric_bounds g c c0 R hR hκ hcR
  obtain ⟨C, hBoundLe7, hCSpec⟩ := integer_entry_bound_of_trace (κ := SymplecticIndex g) c1 (hR.E 2) (GrowthBounds.up (GrowthBounds.hMeetEstimate hR hκ)) hKappaLe16
  rw [GrowthBounds.E_comp] at hBoundLe7
  rw [← hRedBound2]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := frame_conj_action_transport f.hL2 (γ := γ) (liePrime := ⊤) (fun _ => Iff.rfl) h p
    have s' : IsInfinitesimallySymplectic (intMatrixToReal2 (γ.1 * t * γ⁻¹.1)) := by rw [intMatrixToReal_mul3, intMatrixToReal_mul3]; exact isInfinitesimallySymplectic_conj γ (inf_symplectic_cast_real_iff.2 hs)
    refine ⟨γ, _, r, inf_symplectic_cast_real_iff.1 s', p', fun i j => (hCSpec _ _ _ (-1) (R + 1) (hNewConstBound _ r).1 (by positivity) ?_ ?_ i j).trans
      (GrowthBounds.mul_le_E_succ (k := 7) hR (GrowthBounds.real_le_E_of_le_E hBoundLe7) (by positivity) (by have := GrowthBounds.le_E 7 R; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))⟩
    · have := p'.2 _ trivial rfl
      rw [toR_intCast2] at this
      rw [IsInfinitesimallySymplectic] at s'
      rw [extendModuli, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * hcLe2 (act2 γ.1 τ) - J (Fin g) ℝ * this
    · rw [trace_sq_cast_real, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, inv_mul2, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, inv_mul2, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem exists_field_degree_bound2 {M R : ℕ} (G : GrowthBounds.Good g M R) {t : MatrixFamily g ℤ} {τ : CoordinateFamily g} (h : τ ∈ siegelProof g)
    (hs : IsInfinitesimallySymplectic t) (p : RationalSlTwoFrame ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, Support2 M k τ ∧ Module.finrank ℚ k ≤ GrowthBounds.E 9 R := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  have hM := G.grading_rep.1
  have d1 := preliminary_hypotheses.hTwoPowLe6 f.hOneLeL4 f.hSetup (preliminary_hypotheses.hD1 f.hOneLeL4)
  have hGLe4 := lie_size_exponent_bound f.polyBounds (explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds)
  have mv := exists_reduced_conjugate_bounded f G
  obtain ⟨S, S1, hSSpec⟩ := count2 (GrowthBounds.E 8 R) (fun (d : SymplecticIndex g × SymplecticIndex g → ℤ) (q : CoordinateFamily g) =>
    q ∈ siegelProof g ∧ RationalSlTwoFrame ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (f.existsSubspace g).2.2.2.1 {intToRat (of fun i j => d (i, j))}
      exact eq_of_real_parts_commute f.hOneLeL4 b.1 a.1 (commute_of_mem_realSpan (fun A hA => b.2.2 A trivial ((hOneLeZ2 A).1 hA _ rfl))
        ((dvd_of_hat_eq_zero _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, hCardBound19, hCFourSpec⟩ := field_degree_orbit_bound_proof f.hL2 d1 (preliminary_hypotheses.hInput28 preliminary_hypotheses.hOneLe2) g M c _ B hM R hR G.le.1 G.le.2
  have z := isPrimitiveRoot_level hM
  have hIntegral : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, hInvMul7, hMulInv14⟩ := hCFourSpec τ _ S (IntermediateField.adjoin.finiteDimensional hIntegral)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.is_galois_of_algebraic_alg_closed σ τ h
      obtain ⟨t', a1, a2, a3⟩ := exists_transported_frame_same_trace f.estimates4 f.orbit_spec (preliminary_hypotheses.hK0 preliminary_hypotheses.hR1) m p hs
      obtain ⟨γ, t'', r, -, b1, b2⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, hSSpec (fun q => t'' q.1 q.2) _ (fun q => b2 _ _) ⟨r.1, b1⟩⟩
  rw [IntermediateField.adjoin.finrank hIntegral, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at hMulInv14
  replace hMulInv14 := (hMulInv14.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (GrowthBounds.le_E_succ_of_Le (k := 8) hR (by
    have := le_refl (GrowthBounds.E 8 R); have := GrowthBounds.le_E_of_le 8 G.le.1; have := GrowthBounds.up (k := 8) hCardBound19; have := GrowthBounds.up (k := 8) (GrowthBounds.hEvalBound3 hR hκ); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  exact ⟨k, hInvMul7, hMulInv14⟩

theorem exists_field_degree_and_size_bound {M R : ℕ} (G : GrowthBounds.Good g M R) (H : GrowthBounds.heightOrSubspaceAlt g M R) {t : MatrixFamily g ℤ} {τ : CoordinateFamily g} (h : τ ∈ siegelProof g)
    (hs : IsInfinitesimallySymplectic t) (p : RationalSlTwoFrame ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, Support2 M k τ ∧ Module.finrank ℚ k ≤ GrowthBounds.E 9 R ∧ HasIntegralHeightBound M k τ (GrowthBounds.E 17 R) := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, hRedBound2, c0, hcR, B, red, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  have hM := G.grading_rep.1
  have d1 := preliminary_hypotheses.hTwoPowLe6 f.hOneLeL4 f.hSetup (preliminary_hypotheses.hD1 f.hOneLeL4)
  have hGLe4 := lie_size_exponent_bound f.polyBounds (explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds)
  have mv := exists_reduced_conjugate_bounded f G
  rw [← hRedBound2] at mv
  obtain ⟨k, hInvMul7, hMulInv14⟩ := exists_field_degree_bound2 f G h hs p hY
  refine ⟨k, hInvMul7, hMulInv14, ?_⟩
  obtain ⟨γ, t', r, hRSpec, b1, b2⟩ := mv t τ h hs p hY
  obtain ⟨κ, hKappaSpec, hKappaBound8⟩ := hGLe4 g c c0 R hR hκ hcR
  obtain ⟨a, hASpec, cn⟩ := exists_commutant_centralizer_bound f.hOneLeL4 f.estimates4 f.existsSubspace d1 small_lattice_bound_holds hGLe4 c0 hR hκ hcR
  have m0 : intToRat t' ∈ lieSpanSingleton (intToRat t') := Submodule.mem_span_singleton_self _
  have sq : IsInfinitesimallySymplectic (intToRat t') := by
    have := congrArg intToRat hRSpec
    rwa [intToRat_add, rat_matrix_mul, rat_matrix_mul, intToRat_J, show intToRat 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : TorsionMatrixCompatibility (lieSpanSingleton (intToRat t')) (act2 γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [b1.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, hXSpec⟩ := (hKappaBound8 _ _ n0).2 _ (Nat.cast_nonneg _) (small_span_of_entry_bound b2)
  obtain ⟨𝔶, D, hOneLeY, y2, hCubeAux, hTripleLeQuad, hAuxiliary⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, hOneLeZ2, dvd_of_hat_eq_zero, hRatioBound, hTermSpec, hZSpec⟩ := cn _ _ D _ le_rfl r hOneLeY hTripleLeQuad
  have q := ((f.estimates4 g).2.2 𝔶).2.1
  have hCommute : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => dvd_of_hat_eq_zero A ((q A).1 (hCubeAux _ (symplectic_of_mem_realSpan hOneLeZ2.2.1 (mem_real_span_iff_rho_add_central hA)) fun B hB => by
    rw [← toR_mul7, ← toR_mul7, dvd_of_hat_eq_zero B ((q B).1 (hCubeAux _ (symplectic_of_mem_realSpan n0.2.1 (mem_real_span_iff_rho_add_central hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← toR_mul7, ← toR_mul7, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := hRatioBound _ ((f.hOneLeL4 g).1 _ r.1).2.1 fun A hA => b1.2 A trivial (y2 _ m0 A hA).symm
  have hFamilySpec := preliminary_hypotheses.shiftBound2 f.hL2 f.lieTransport g
  have hMBound := ((hFamilySpec γ τ).2 M c _ k B hM hInvMul7).1
  replace hXSpec := hXSpec.trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 13) hR (by have := GrowthBounds.up (k := 13) (le_refl (GrowthBounds.E 8 R)); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  replace hAuxiliary := hAuxiliary.trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 14) hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  replace hZSpec := hZSpec.trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 15) hR (by have := GrowthBounds.up (k := 15) hASpec; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  obtain ⟨hFirstCase, s, s0, hs⟩ | ⟨𝔫, -, n1, neg_one_zpow_mul_self3, hNormLe28, -⟩ := H _ k N hMBound ⟨𝔷, ⟨⟨r.1, hOneLeZ2.2.1, ad⟩, fun A hA B hB => by
    rw [hCommute A hA B hB, sub_self]; exact zero_mem _⟩, hTermSpec⟩
  · refine arithmetic_action_inv_apply2 f.hL2 γ h ▸ ((hFamilySpec γ⁻¹ _).2 M c _ k B hM hMBound).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (log_power_le_tower_bound hR hMulInv14 hZSpec))⟩⟩
  · have := hNormLe28.trans (((f.existsSubspace g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (neg_one_zpow_mul_self3 hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (hCommute x (this hx) y (this hy))

theorem entry_bound {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : CoordinateFamily g}
    (a3 : IsAdmissibleExtension 𝔩 τ) (r' : IsReduced3 c τ) {D : ℕ} (e : PrimePowerOrbitLocalSpec (intStep 𝔩) D) (e' : (D : ℝ) ≤ GrowthBounds.E 17 R)
    (p' : ∀ A ∈ 𝔩, hcLe2 τ * toR A = toR A * hcLe2 τ) (i j) : |hcLe2 τ i j| ≤ GrowthBounds.E 21 R := by
  obtain ⟨u, u1, hUSpec⟩ := explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds g c R hR hκ c0 hcR 𝔩 _ D r' ((f.hFrameSpec2 g _).2.1 _ a3).1 e
  obtain ⟨hUSpecThird, u4⟩ := hUSpec (single j i 1)
  have k1_2 := trace_mul_zero_of_mem_realSpan (Z := toR _) (fun A hA => by rw [← toR_mul7, trace_to_real2, u4 A hA, Rat.cast_zero]) a3.2.2
  have hLower8 : ∀ a b, |toR (intToRat (map_mem2 u (single j i 1))) a b| ≤ GrowthBounds.E 12 R * D ^ 2 := fun a b => by
    rw [toR_intCast2, intMatrixToReal2, Matrix.map_apply]; rw [show map_mem2 u (single j i 1) a b = _ from tensor_action_single_apply u (a, b) (j, i)]; exact u1 _ _
  rw [toR_sub3, toR_smul, Rat.cast_natCast, show toR (intToRat (single j i 1)) = single j i 1 by
    ext; simp only [toR, intToRat, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at k1_2
  refine (abs_entry_le_of_trace_eq_zero f.hOneLeL4 (symplectic_of_mem_realSpan a3.2.1 (mem_real_span_iff_rho_add_central hUSpecThird)) ⟨r'.1, p' _ hUSpecThird⟩
    (Nat.one_le_cast.2 e.1) k1_2 hLower8).trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 20) hR ?_)
  replace e' := GrowthBounds.real_le_E_of_le_E (k := 20) e'
  have hCardBound19 := GrowthBounds.up (k := 20) (le_refl (GrowthBounds.E 12 R))
  have io := GrowthBounds.up (k := 20) (GrowthBounds.hMeetEstimate hR hκ)
  clear * - e' hCardBound19 io
  generalize GrowthBounds.E 12 R = x, GrowthBounds.E 20 R = y, Fintype.card (SymplecticIndex g) = z at *
  repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound

theorem exists_reduced_point_bounded_entries {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : CoordinateFamily g}
    (h : IsAdmissibleExtension 𝔥 τ) (r : IsReduced3 c τ) (hTheta24 : ThetaMatrixArithmetic.Small2 (intStep 𝔥) R) : ∃ τ₁, IsAdmissibleExtension 𝔥 τ₁ ∧ ∀ γ : SubFamily g,
      IsReduced3 c (act2 γ.1 τ₁) → ∀ i j, |hcLe2 (act2 γ.1 τ₁) i j| ≤ GrowthBounds.E 21 R := by
  have hTraceAux := explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds g c R hR hκ c0 hcR
  obtain ⟨κ, hKappaLe16, hGLe4⟩ := lie_size_exponent_bound f.polyBounds (explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds) g c c0 R hR hκ hcR
  obtain ⟨b, hBoundLe7, Z⟩ := small_lattice_bound_holds (SymplecticIndex g) _ (hR.E 1) (GrowthBounds.hMeetEstimate hR hκ)
  rw [GrowthBounds.E_comp] at hBoundLe7
  have hCardBound19 := le_refl (GrowthBounds.E 12 R)
  have n := ((f.hFrameSpec2 g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (hGLe4 𝔥 τ n).2 _ (Nat.cast_nonneg _) hTheta24
  replace d' := d'.trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 13) hR (by have := GrowthBounds.le_E 13 R; clear * - this hKappaLe16; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  obtain ⟨v, v1, v2⟩ := hTraceAux 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := zilber_pink_main f.hOneLeL4 f.estimates4 f.polyBounds f.hRangeBound9 f.hSizeBound43 f.hLarge5 f.hEnergy4 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((map_mem2 v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ GrowthBounds.E 15 R := fun i j => by
    rw [map_mem2, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (GrowthBounds.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact GrowthBounds.real_le_E_succ_of_abs_le (k := 14) hR (by clear * - d' hCardBound19 hR hκ; have := GrowthBounds.up (k := 14) hCardBound19; have := GrowthBounds.up (k := 14) (GrowthBounds.hEvalBound3 hR hκ); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  generalize map_mem2 v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (f.existsSubspace g).2.2.2.1 (intStep (lieSpanSingleton (intToRat t)))
  have m0 : intToRat t ∈ lieSpanSingleton (intToRat t) := Submodule.mem_span_singleton_self _
  have a1 : hcLe2 τ₁ ∈ project2 𝔥 := sub_add_cancel (hcLe2 τ₁) (hcLe2 τ) ▸ add_mem w.2 h.2.2
  have a2 : IsAdmissibleExtension (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (realSpan_inf f.existsSubspace _ _).ge ⟨a1, (dvd_of_hat_eq_zero _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : ThetaMatrixArithmetic.Small2 (intStep 𝔷) ((GrowthBounds.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (GrowthBounds.E 15 R))).2.2 (lieSpanSingleton (intToRat t)).toSubmodule ⊥ (small_span_of_entry_bound ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (hOneLeZ2 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (GrowthBounds.E 15 R + 2 : ℝ) ^ b ≤ GrowthBounds.E 16 R :=
    GrowthBounds.real_le_E_succ_of_abs_le (k := 15) hR (by clear * - hBoundLe7; have := le_refl (GrowthBounds.E 15 R); have := GrowthBounds.up (k := 15) hBoundLe7; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  have hSubmodule := ((Z _ (Nat.cast_nonneg (GrowthBounds.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (GrowthBounds.le_E 16 R)) hTheta24)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (hGLe4 _ τ₁ ((f.hFrameSpec2 g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) hSubmodule
  replace e' := e'.trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 16) hR (by clear * - hKappaLe16 hBoundLe7; have := le_refl (GrowthBounds.E 16 R); have := GrowthBounds.up (k := 16) hKappaLe16; have := GrowthBounds.up (k := 16) hBoundLe7; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨b1, -, b2⟩ := f.lieTransport g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, hLSpec⟩ := b1 (𝔥 ⊓ 𝔷)
  have a3 := ((b2 _ _ hLSpec).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : intToRat (0 : MatrixFamily g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (frame_conj_action_transport f.hL2 hLSpec (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((hOneLeZ2 A).1 hA.2 _ m0)⟩).2
  exact entry_bound f c0 hR hκ hcR a3 r' ((b2 _ _ hLSpec).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end Siegel2.ThetaAndLieBounds.T
