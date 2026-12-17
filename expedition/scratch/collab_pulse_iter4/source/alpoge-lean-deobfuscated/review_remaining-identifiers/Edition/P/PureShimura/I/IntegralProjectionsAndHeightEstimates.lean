/- Reading edition
Collects polynomial evaluation bounds, p-adic norm estimates for projections, and integral
scaled idempotent constructions, then combines them with automorphism and independence
inputs to establish a uniform height statement.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.E.EigenvalueBoundsAndPointStabilizers
import P.Siegel.C.ComplexAutomorphismToolkit
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix

section
open Polynomial

theorem monic_eq_X_pow_mul_nonzero_const (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem norm_eval_le_of_coeff_bound4 {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem eval_specialized_sub_const (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (GeometricPointStabilizers.SpecialPointTorsion.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem map_specialize_sub_const {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem norm_mulVec_le_of_entries_le_one {n l : ℕ} [Fact l.Prime] {R : SquareMatrix n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : Vec2 n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_sub_proj_le_norm_sub {n l : ℕ} [Fact l.Prime] (S pairConsistencyIndicator : SquareMatrix n ℚ_[l]) (K V diffPoly M : SquareMatrix n ℤ) (denom8 ρ : ℤ) (hq : denom8 ≠ 0) (hρ : ρ ≠ 0)
    (hS : (denom8 : ℚ_[l]) • (S - 1) = diffPoly.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - pairConsistencyIndicator) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * diffPoly * M = K * M) (hNotDvd18 : ¬ (l : ℤ) ∣ K.det) (hSP : S * pairConsistencyIndicator = pairConsistencyIndicator) (x : Vec2 n ℚ_[l]) :
    ‖x - pairConsistencyIndicator *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let kLift := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit kLift.det := by
    have e : kLift.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hNotDvd18 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have hMapComp : ∀ Z : SquareMatrix n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : SquareMatrix n ℚ_[l] := (denom8 : ℚ_[l]) • ((kLift⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one denom8) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - pairConsistencyIndicator) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have hRhoNe : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - pairConsistencyIndicator = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ hRhoNe, one_smul]
  have hInvMul : (kLift⁻¹).map ι * kLift.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (denom8 : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (denom8 : ℚ_[l])⁻¹ • diffPoly.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - pairConsistencyIndicator := by
    calc R * (S - 1) = R * (S - 1) * (1 - pairConsistencyIndicator) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((kLift⁻¹).map ι * (V * diffPoly * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, hMapComp, mul_assoc]
          congr 1
          field_simp
      _ = 1 - pairConsistencyIndicator := by rw [hK, Matrix.map_mul, ← hMapComp K, ← mul_assoc, hInvMul, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - pairConsistencyIndicator *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := norm_mulVec_le_of_entries_le_one hR _

section
open Polynomial

theorem norm_prod_neg_le_pow {s : Multiset ℂ} {Control : ℝ} (h1 : 0 ≤ Control) (h : ∀ a ∈ s, ‖a‖ ≤ Control) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ Control ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ Control * Control ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem exists_integral_projection_scaled {n : ℕ} (A : SquareMatrix n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ hSqLeCube M2 : SquareMatrix n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → hSqLeCube *ᵥ v = M2 *ᵥ v) → hSqLeCube = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : SquareMatrix n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ Control : ℝ, 1 ≤ Control → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ Control) →
        |(ρ : ℝ)| ≤ Control ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := GeometricPointStabilizers.SpecialPointTorsion.map_aeval_eq_aeval_map5 ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := monic_eq_X_pow_mul_nonzero_const Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : SquareMatrix n ℤ := -aeval Z h.divX
  set evalY : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = evalY μ • v := fun μ v e => by
    rw [hZc]; exact GeometricPointStabilizers.SpecialPointTorsion.aeval_mulVec_eigen e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have hRoot : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (evalY μ) = 0 := fun μ m v z e n => by
    have t := GeometricPointStabilizers.SpecialPointTorsion.aeval_mulVec_eigen (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (evalY μ)) • v := fun μ v e => by
    have hVEq : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), GeometricPointStabilizers.SpecialPointTorsion.map_aeval_eq_aeval_map5]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, hVEq, neg_mulVec, GeometricPointStabilizers.SpecialPointTorsion.aeval_mulVec_eigen (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (evalY μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (evalY μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show evalY μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [hRoot μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : SquareMatrix n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : SquareMatrix n ℤ).map ι) fun μ m v e => ?_), fun Control hBound hb => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_mul, ← mulVec_mulVec, hM μ v e, mulVec_smul, hM μ v e, smul_smul,
      show (ρ • (V * Z)).map ι = (ρ : ℂ) • (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, eq_intCast], smul_mulVec, hM μ v e, smul_smul]
    rcases mv μ m v z e with ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> ring_nf
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_zero _ (map_zero ι), zero_mulVec, Matrix.map_mul, ← mulVec_mulVec,
      show (ρ • 1 - V * Z).map ι = (ρ : ℂ) • 1 - (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, eq_intCast, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp, sub_mulVec, smul_mulVec, one_mulVec, hM μ v e, ← sub_smul,
      mulVec_smul, e, smul_smul]
    rcases mv μ m v z e with ⟨t, t'⟩ | ⟨t, t'⟩
    · rw [t', mul_zero, zero_smul]
    · rw [t, sub_self, zero_mul, zero_smul]
  have hSplits := IsAlgClosed.splits (h.map ι)
  have hRootsLe : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ Control := fun ν hν => by
    have hEvalNu : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, hEvalNu, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at hMulVecZero
      rw [← hMulVecZero]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (evalY rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [GeometricPointStabilizers.SpecialPointTorsion.aeval_mulVec_eigen (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := GeometricPointStabilizers.SpecialPointTorsion.aeval_mulVec_eigen e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← hSplits.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 hSplits, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ Control ^ Multiset.card (h.map ι).roots := e0 ▸ norm_prod_neg_le_pow (by linarith) hRootsLe
    _ ≤ Control ^ n := pow_le_pow_right₀ hBound c1
end

section
open Polynomial GeometricPointStabilizers.SpecialPointTorsion PureShimura2.L
open Transfer4 (queryKey Lower2)

theorem le_add_two_pow_self2 (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem abs_eval_nat_le_of_coeff_bound {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := norm_eval_le_of_coeff_bound4 hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem aeval_int_cast_eq (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem exists_integral_correction_matrix {n : ℕ} (G : SquareMatrix n ℤ[X]) (const6 : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then const6 else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (const6 * N * w) = const6 * u') (hu : u' ≠ 0) (hQ : const6 ≠ 0) :
    ∃ H : SquareMatrix n ℤ, (((q.eval (const6 * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((const6 * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (const6 * N * w) = (if i = j then const6 else 0) + const6 * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (const6 * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (const6 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, queryKey, Matrix.of_apply,
    aeval_int_cast_eq, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem padic_cast_scaled_diff {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : SquareMatrix n ℚ} {Y : SquareMatrix n ℤ} (h : (c : ℚ) • (X - W) = queryKey Y) :
    (c : ℚ_[l]) • (E.toPadicSquareMatrix X - E.toPadicSquareMatrix W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.toPadicSquareMatrix, queryKey] using this

theorem padic_cast_one {n l : ℕ} [Fact l.Prime] : (E.toPadicSquareMatrix (1 : SquareMatrix n ℚ) : SquareMatrix n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem heights_statement_holds2 : heightsStatementFromUniform := by
  intro D
  have a2 : Siegel2.F.GaloisTransitivity := Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence
  obtain ⟨c, hExists8⟩ := finite_doubleCosets_of_bound a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, hExpDef⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d hDeg hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set intAd := ad D.L ℤ a
  set complexAd := intAd.map ι
  have hRatAdEqCast : ad D.L ℚ (matrixCentralizer a) = queryKey intAd := (scaleFactor5.SpecialPointStructure.ad_map_ringHom (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (matrixCentralizer a)).map (Rat.cast : ℚ → ℂ) = complexAd := hRatAdEqCast ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := hDeg.1
  have H : LinearGroup.IsKilledByAd D x (matrixCentralizer a) := by
    show ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) ?_ ?_ ?_ ?_ hDeg.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_mul_vec_antisymm, ad_rat_cast_real, realMatrix_mulVec_cast, show ad D.L ℚ (matrixCentralizer a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [countable_algebraicClosure_rat]
    · rw [ad_zero, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_add, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul, smul_mulVec, hy, smul_zero]
  have hAdExistence := @ex D x hx (matrixCentralizer a) H complexAd hA
  have ex' : ∀ hSqLeCube M2 : SquareMatrix D.n ℂ, (∀ μ ∈ SubFamily complexAd, ∀ v, complexAd *ᵥ v = μ • v → hSqLeCube *ᵥ v = M2 *ᵥ v) → hSqLeCube = M2 :=
    fun hSqLeCube M2 hh => hAdExistence fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, hSpec⟩ := toFamily2 intAd
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → complexAd *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := aeval_mulVec_eigen e (f.map ι)
    rw [← map_aeval_eq_aeval_map5, hT.right_base_of_compatible_forms.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.right_base_of_compatible_forms.2.2.2.2 μ (mem_rootSet.2 ⟨hT.right_base_of_compatible_forms.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have hEigenBound : ∀ μ ∈ SubFamily complexAd, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := hExists8 (SubFamily complexAd) B s1 s2 fun μ hμ => ⟨(hSpec μ hμ).1, hEigenBound μ hμ, (hSpec μ hμ).2⟩
  obtain ⟨sizeWitness, hPc, hqs, hm0, hz₀, hSizeAux, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ SubFamily complexAd, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [eval_specialized_sub_const, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, hRhoPos, hMSq, hMAux, hPowerEstimate⟩ := exists_integral_projection_scaled intAd (SubFamily complexAd) s1 ex' _ hy0
  obtain ⟨C1, hCoeffBoundDef⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := hCoeffBoundDef ▸ abs_eval_nat_le_of_coeff_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => hCoeffBoundDef ▸ abs_eval_nat_le_of_coeff_bound (hPc k).1 (hPc k).2 hz₀
  have hSpecializedDegreeLe : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans sizeWitness) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨Control, hEvalBoundDef⟩ : ∃ Control : ℕ, Control = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have hCoeffBoundPos : 0 < C1 := by rw [hCoeffBoundDef]; positivity
  have hEvalBoundPos : 0 < Control := by rw [hEvalBoundDef]; positivity
  have hRhoLe : ρ.natAbs ≤ Control ^ D.n := by
    have t := hPowerEstimate Control (by exact_mod_cast hEvalBoundPos) fun μ hμ => (norm_eval_le_of_coeff_bound4 hSpecializedDegreeLe hyc (hEigenBound μ hμ)).trans_eq (by rw [hEvalBoundDef]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (Control : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero hSizeAux hqz) hRhoPos), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have hTwoLeBAddTwo : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have hCoeffBoundLePow : C1 ≤ (B + 2) ^ e1 := by
      rw [hCoeffBoundDef, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self2 _ _) le_rfl) (Nat.pow_le_pow_left (le_add_two_pow_self2 _ _) _)
    have hEvalBoundLePow : Control ≤ (B + 2) ^ e2 := by
      calc Control = (c + 1) * (2 * C1) * (B + 1) ^ c := hEvalBoundDef
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_add_two_pow_self2 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact hTwoLeBAddTwo) hCoeffBoundLePow)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [hExpDef, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hCoeffBoundLePow)) (hRhoLe.trans (Nat.pow_le_pow_left hEvalBoundLePow _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN hCoprime
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have hQZeroModNeZero : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have hQAtZModNeZero : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have hRhoModNeZero : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have hPrimeNotDvdN : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 hCoprime)
    have fN : (N : ZMod l) ≠ 0 := fun h => hPrimeNotDvdN ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have hMapQEvalNeZero : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ hQAtZModNeZero
    have hQEvalNeZero : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => hMapQEvalNeZero (by rw [h, map_zero])
    obtain ⟨evalQuotient, hEvalSubEqMul⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have hQEvalFactor : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * evalQuotient) := by linear_combination hEvalSubEqMul
    have hu0 : (1 + N * w * evalQuotient : ℤ) ≠ 0 := fun h => hQEvalNeZero (by rw [hQEvalFactor, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_int_cast_eq]; exact Int.cast_ne_zero.2 hQEvalNeZero
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have hAevalZeroEqOne : aeval (0 : ℂ) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(hLePowOne P q _ 0).1, u.zero (.inl rfl), ← (hLePowOne P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := first_joint_of_inputs hx H hA hAevalZeroEqOne fun μ m ν m' hNe => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' hNe)
      rw [eval_mul, eval_mul, ← (hLePowOne P q _ 0).2] at this
      rw [(hLePowOne P q _ _).1, (hLePowOne P q _ _).1, (hLePowOne P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have hEigenActionAux : ∀ (A' : SquareMatrix D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, complexAd *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ SubFamily complexAd, -μ ∈ SubFamily complexAd → sg μ ∈ SubFamily complexAd) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg hMapped5 hEigenImageMem i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (hAdExistence (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : SquareMatrix D.n ℤ)).map ι) fun μ m m' v k => (mulVec_coeff_eigen P 0 (hMapped5 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.jets _ (hEigenImageMem μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have hAdIdentityCase := hEigenActionAux intAd id (fun μ v k => k) fun μ m _ => m
    have G2 := hEigenActionAux (-intAd) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, hFirstMatrixSpec⟩ := exists_integral_correction_matrix _ _ hAdIdentityCase N w q _ hQEvalFactor hu0 hSizeAux
    obtain ⟨H2, hSecondMatrixSpec⟩ := exists_integral_correction_matrix _ _ G2 N w q _ hQEvalFactor hu0 hSizeAux
    have hs : s = ((1 + N * w * evalQuotient : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H1) := by
      rw [← hFirstMatrixSpec, ← aeval_int_cast_eq, ← evalTwo, ← hRatAdEqCast]
    have hs' : aeval (-ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * evalQuotient : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • queryKey H2) := by
      rw [← hSecondMatrixSpec, ← aeval_int_cast_eq, ← evalTwo, hRatAdEqCast, queryKey, queryKey, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (intAd.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (matrixCentralizer a)) _ = _
      rw [hRatAdEqCast]; exact evalTwo P q _ intAd
    generalize hu : (1 + N * w * evalQuotient : ℤ) = u at hs hs' hQEvalFactor hu0
    obtain ⟨ε, hNatAbsEqSignMul, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have hRatNatAbsEqSignMul : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, hNatAbsEqSignMul, Int.cast_mul]
    have hRatUNeZero : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (matrixCentralizer a)) (specializeDivide P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - evalQuotient • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hMapQEvalNeZero ?_)
        rw [hQEvalFactor, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) evalQuotient)
          rwa [show u - ↑N * w * evalQuotient = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hRatNatAbsEqSignMul]
      have hu' : (u : ℚ) = 1 + N * w * evalQuotient := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro point _
      set evalMat := aeval intAd (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set diffPoly := aeval intAd (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set correctionMatrix : SquareMatrix D.n ℚ := 1 - (ρ : ℚ)⁻¹ • queryKey (V * evalMat)
      have hRatRhoNeZero : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 hRhoPos
      have hCastMul : ∀ A X : SquareMatrix D.n ℤ, queryKey A * queryKey X = queryKey (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have hMulZero : queryKey intAd * correctionMatrix = 0 := by
        have e : correctionMatrix = (ρ : ℚ)⁻¹ • queryKey (ρ • 1 - V * evalMat) := Matrix.ext fun i j => by
          simp only [correctionMatrix, queryKey, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, hCastMul, hMAux]
        ext i j; simp [queryKey]
      have hcol : ∀ j, ad D.L ℚ (matrixCentralizer a) *ᵥ (fun k => correctionMatrix k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun hMulZero i) j
        rw [hRatAdEqCast]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * correctionMatrix = correctionMatrix := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.toPadicSquareMatrix correctionMatrix : SquareMatrix D.n ℚ_[l]) *ᵥ point ∈ hsCompat l 𝔱 := by
        have e : (E.toPadicSquareMatrix correctionMatrix : SquareMatrix D.n ℚ_[l]) *ᵥ point = ∑ j, point j • GeometricPointStabilizers.indexMap2 (fun k => correctionMatrix k j) := funext fun i => by
          simp [mulVec, dotProduct, E.toPadicSquareMatrix, GeometricPointStabilizers.indexMap2, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have hMapEq : queryKey diffPoly = (aeval (intAd.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have hMapped5 := map_aeval_eq_aeval_map5 (evalRingHom (q.eval 0 * N * w)) (intAd.map C) P
        rw [show (intAd.map C).map (evalRingHom (q.eval 0 * N * w)) = intAd from Matrix.ext fun i j => by simp] at hMapped5
        ext i j
        simp only [diffPoly, map_sub, aeval_C, ← hMapped5, Algebra.algebraMap_eq_smul_one, queryKey, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_int_cast_eq, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have hSmulEq : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = queryKey diffPoly := by
        rw [hMapEq, hs0, aeval_int_cast_eq, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hQEvalNeZero), one_smul]
      have hS := padic_cast_scaled_diff (l := l) hSmulEq
      rw [padic_cast_one] at hS
      have hRhoSmulOneSubCorrection : ((ρ : ℤ) : ℚ) • (1 - correctionMatrix) = queryKey (V * evalMat) := by
        simp only [correctionMatrix, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hRatRhoNeZero, one_smul]
      have hP := padic_cast_scaled_diff (l := l) hRhoSmulOneSubCorrection
      rw [padic_cast_one] at hP
      have hK : V * diffPoly * (V * evalMat) = (ρ • 1 + V * (diffPoly - evalMat)) * (V * evalMat) := by
        calc V * diffPoly * (V * evalMat) = V * evalMat * (V * evalMat) + V * (diffPoly - evalMat) * (V * evalMat) := by noncomm_ring
          _ = _ := by rw [hMSq, add_mul, smul_mul, one_mul]
      have hEvalDiffMapEq : diffPoly.map φ = evalMat.map φ := by
        simp only [diffPoly, evalMat]
        rw [map_aeval_eq_aeval_map5, map_aeval_eq_aeval_map5, map_specialize_sub_const, map_specialize_sub_const, hφt]
      have hMapCorrectionEqScalar : φ.mapMatrix (ρ • 1 + V * (diffPoly - evalMat)) = φ ρ • (1 : SquareMatrix D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ diffPoly, RingHom.mapMatrix_apply φ evalMat, hEvalDiffMapEq, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hNotDvd18 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (diffPoly - evalMat)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, hMapCorrectionEqScalar, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ hRhoModNeZero e
      have hSP : (E.toPadicSquareMatrix s : SquareMatrix D.n ℚ_[l]) * E.toPadicSquareMatrix correctionMatrix = E.toPadicSquareMatrix correctionMatrix :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.toPadicSquareMatrix correctionMatrix *ᵥ point, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_sub_proj_le_norm_sub _ _ _ V diffPoly (V * evalMat) _ ρ hQEvalNeZero hRhoPos hS hP hK hNotDvd18 hSP point
end

end PureShimura2.EffectiveLieBound
