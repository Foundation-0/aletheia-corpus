/- Reading edition
Derives the trace projection valuation bound from the arithmetic input, a bounded
symplectic diagonalization statement and a good reduction bound, under the standing
structural assumptions.
-/

import P.PureShimura.P.PadicLowerWeightApproximation
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Instances3
open Matrix NumberField
open SubdataAndModularForms (hMem8)
section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m}
end
theorem traceProjectionValuationBound_holds [PureShimuraBounds2.T.Sc] (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (exists_iterated_contraction : PureShimura2.PadicLevelBounds.T.BoundedSymplecticDiagonalization) (intervalGrading : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) : PureShimura2.PadicLevelBounds.T.TraceProjectionValuationBound := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := exists_iterated_contraction c₁
  obtain ⟨C₃, h₃⟩ := intervalGrading c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta hTaProp j hj l hl σ => ?_⟩
  obtain ⟨-, eK, hEK, -, -, -, hEKLast⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (hTaProp.2.2 l).2 hl
  rw [hEK] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' hEKLast
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, hPiSpec⟩ := h₃ _ _ _ (padicVal l) _ d.ok.1 d.h' d.ty.2 (d.rowSchedule.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK hEK
  have eg : ∀ (a a' : FiniteGrowthAlgebra κ.D₁.n) x x', x * (x⁻¹ * shiftedCoordEval l a * (x'⁻¹ * shiftedCoordEval l a')⁻¹) * x'⁻¹ = shiftedCoordEval l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.quarterMin.2.1
  have hInvVal : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [valuation_natCast_eq_padicNorm, norm2 l q0, inv_inv]
  have hOneLePow : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (one_le_prime l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (one_le_prime l)
  have nm := fun y hy s => approx_lower_transfer_padic (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) hPiSpec S₄ (by positivity) hy
  have hMatTransfer := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : IsIntegralWithDenom q A) (e : q ∣ q₁) => hInvVal ▸ bounded_map_of_scaled_integral σ main_statement_of_inputs4 (τ.v l).toVal a e q0
  have hProjectionDvdAux := fun j => hMatTransfer (s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.1 κ.num.1
  have hRatFirstDvdAux := hMatTransfer κ.b.rat.2.2.1 dvd_rfl
  have hRatSecondDvdAux := hMatTransfer κ.b.rat.2.2.2.1 dvd_rfl
  have hEq := one_sub_sum_bounded hOneLePow hProjectionDvdAux
  rw [← left_auxiliary_condition_proof, ← map_one10 σ, ← map_sub4, compl_proj_map_eq_self σ s.mem_roots_map_of_eval_eq_zero.2.1] at hEq
  have G₁ := bounded_map_padic_embedding (τ.v l) S₁
  have G₂ := bounded_map_padic_embedding (τ.v l) S₂
  have W : ∀ g : FiniteGrowthAlgebra κ.D₁.n, shiftedCoordEval l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → RationalPeriodMap (padicVal l) r ((shiftedCoordEval l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → RationalPeriodMap (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * hMem8 g.1) :=
    fun g m r realZero b e => by
      have := hRatSecondDvdAux.mul (bounded_map_padic_embedding (τ.v l) b) (by positivity) realZero
      rwa [mul_sub, mul_one, ← show d.e₁ * (shiftedCoordEval l g).1 = (shiftedCoordEval l g).1 * d.e₁ from m.2.1 _ d.cut.1, map_sub4, map_mul8, map_reindex_conj_eq_complexMatrix, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (shiftedCoordEval l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [map_reindex_conj_eq_complexMatrix, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, map_trace2, map_mul8, complexMatrix_map_ringEquiv2, compl_proj_map_eq_self σ s.mem_roots_map_of_eval_eq_zero.2.1, inv_eq_iff_eq_inv.1 hInvVal, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ hOneLePow
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have hPowSuccGe := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have hPowMono : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace hOneLePow := hOneLePow.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace hProjectionDvdAux := mono30 (hProjectionDvdAux j) u1
  replace hRatFirstDvdAux := mono30 hRatFirstDvdAux u1
  replace hRatSecondDvdAux := mono30 hRatSecondDvdAux u1
  replace hEq := mono30 hEq u1
  have hBPos : 0 < B := one_pos.trans_le hOneLePow
  have fin : ∀ {x y t : ℝ} {X : SquareMatrix D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : SquareMatrix κ.D₁.n ℂ}, RationalPeriodMap (τ.v l).toVal x X →
      RationalPeriodMap (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : SquareMatrix κ.D₁.n ℂ)]
    exact (trace_val_le_of_entries ((a.mul b p q).mul hRatFirstDvdAux (by positivity) hBPos.le) (by positivity)).trans w
  refine ⟨fin ((((hProjectionDvdAux.mul hRatSecondDvdAux hBPos.le hBPos.le).mul (mono30 G₁ hPowMono) (by positivity) (by positivity)).mul hRatFirstDvdAux (by positivity) hBPos.le).mul hEq
    (by positivity) hBPos.le) (hRatSecondDvdAux.mul (mono30 G₂ hPowMono) hBPos.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := hEKLast.off σ nb
  replace W₁ := mono30 (W₁ o₁) hPowSuccGe
  replace W₂ := mono30 (W₂ o₁) hPowSuccGe
  have X := hProjectionDvdAux.mul W₁ hBPos.le hBPos.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul hRatFirstDvdAux (by positivity) hBPos.le).mul hEq (by positivity) hBPos.le) W₂ (by positivity) hBPos.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ hOneLePow (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun hArg => ?_⟩
  have realZero := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => hArg z (le_sup_left (a := s.L) m)
  rw [map_eq_self_of_entries_fixed σ (s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.2.1 fun z m => hArg z (le_sup_right (a := s.L) m)] at hProjectionDvdAux ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) hBPos.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLePow (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.htPos2.w.1
  have := small hOneLePow realZero (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.embed_mul_ad_eq_ad_mul_embed _) (o₂ ▸ jp.retract_mul_ad_eq _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, mono45 e.2 (by gcongr)⟩) hRatFirstDvdAux hRatSecondDvdAux W₁ hProjectionDvdAux
    (fun y => proj_mulVec_eq_zero_of_mem_lo_zero s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (mem_lowerFilt_of_weight_le le_rfl (mem_wt_iff.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.norm_charpoly_root_le _ hw).1 _ (by have := compl_proj_mulVec_mem_torus s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => hEq p k) p
  exact this
end PureShimura2.PadicLevelBounds.Instances3
