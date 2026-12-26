/- Reading edition
Refines bounded algebraic numbers to lie in a fixed field containing suitable roots of
unity, transferring closure properties and theta transformation bounds to this
field-restricted setting.
-/

import P.PureShimura.T.ThetaNonvanishingAndRationalCasts
import P.Siegel.N.NormalizedConjugateThetaExistence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T.K
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints hiding hMem8 realSquareMatrix matrixCentralizer
class RootOfUnityField where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : RootOfUnityField] {g : ℕ} {τ : CoordinateFamily g} {s x y : ℂ} {B B' : ℝ}
def IsBoundedAlgebraic (B : ℝ) (x : ℂ) : Prop := W.IsBoundedAlgebraic B x ∧ x ∈ κ.K
theorem mono (h : IsBoundedAlgebraic B x) (l : B ≤ B') : IsBoundedAlgebraic B' x := ⟨W.CramerKernelSpan.mono h.1 l, h.2⟩
theorem topPath : IsBoundedAlgebraic B 0 := ⟨W.CramerKernelSpan.topPath, zero_mem _⟩
theorem mul (h : IsBoundedAlgebraic B x) (h' : IsBoundedAlgebraic B' y) : IsBoundedAlgebraic (B + B') (x * y) := ⟨W.CramerKernelSpan.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : IsBoundedAlgebraic B x) (n : ℕ) : IsBoundedAlgebraic (n * B) (x ^ n) := ⟨W.CramerKernelSpan.pow h.1 n, pow_mem h.2 n⟩
theorem isBoundedAlgebraic_sum2 {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, IsBoundedAlgebraic B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    IsBoundedAlgebraic (B' + B) (∑ i, f i) := ⟨T.isBoundedAlgebraic_sum2 f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem int_isBoundedAlgebraic (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : IsBoundedAlgebraic B n := ⟨T.int_isBoundedAlgebraic n h, intCast_mem _ n⟩
theorem natPow_isBoundedAlgebraic (R k : ℕ) : IsBoundedAlgebraic (k * R) ((R : ℂ) ^ k) := ⟨T.natPow_isBoundedAlgebraic R k, pow_mem (natCast_mem _ R) k⟩
theorem isBoundedAlgebraic_of_root_of_unity2 {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : IsBoundedAlgebraic 0 z :=
  ⟨T.isBoundedAlgebraic_of_root_of_unity2 hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem exp_pow_eq_one_of_int {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← ex_int_mul2, Int.cast_natCast, h, ex_intCast]
theorem isBoundedAlgebraic_exp_rat (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : IsBoundedAlgebraic 0 (ex q) := ⟨T.isBoundedAlgebraic_exp_rat q, κ.un _ (exp_pow_eq_one_of_int n (by exact_mod_cast h))⟩
def everyAtom (s : ℂ) (B : ℝ) (τ : CoordinateFamily g) : Prop := ∀ (y : SymplecticIndex g → ℚ) (n : SymplecticIndex g → ℤ), (∀ i, κ.Q * y i = n i) → IsBoundedAlgebraic B (s * Siegel2.exceptionRateNNReal τ y)
theorem remaining_condition (hτ : τ ∈ siegelProof g) (h : everyAtom s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, IsBoundedAlgebraic 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
    IsBoundedAlgebraic (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (GaloisActionOnDomainPoints.matrixCentralizer w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → SymplecticIndex g → ℚ := fun k => Sum.elim (fun j => (finite_coord_valuations_below_one k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - finite_coord_valuations_below_one p.2 j) * finite_coord_valuations_below_one p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (GaloisActionOnDomainPoints.matrixCentralizer w - fun i => (a i : ℂ))) =
      ∑ p, F (finite_coord_valuations_below_one p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, discrete_fourier_inversion hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← ex_add, ← ex_add]
    congr 2
    change _ = _ + ((GaloisActionOnDomainPoints.matrixCentralizer w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (GaloisActionOnDomainPoints.matrixCentralizer w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (GaloisActionOnDomainPoints.matrixCentralizer w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (GaloisActionOnDomainPoints.matrixCentralizer w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [intVecToComplex_apply]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((summable_norm_term2 hτ _).of_norm.mul_left _).mul_left _]
  refine isBoundedAlgebraic_sum2 _ (fun p => ?_) (by convert pow_le_exp_mul2 R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [epsilon_eq_first_offset_mul_ratio, complexEquality] using mul (mul (hF (finite_coord_valuations_below_one p.2)) (isBoundedAlgebraic_exp_rat (q p) (∑ j, (n j - 2 * R * finite_coord_valuations_below_one p.2 j) * finite_coord_valuations_below_one p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (finite_coord_valuations_below_one p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem degree_blockSum_ge (hτ : τ ∈ siegelProof g) (h : everyAtom s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : CoordinateFamily g} (h' : τ' ∈ siegelProof g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((GaloisActionOnDomainPoints.hMem8 X)ᵀ * τ * GaloisActionOnDomainPoints.hMem8 X + GaloisActionOnDomainPoints.hMem8 S)) (c : LayeredIndex g M) :
    IsBoundedAlgebraic (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * thetaConstantAtLevel M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [thetaConstantAtLevel, epsilon_eq_first_offset_mul_ratio, complexEquality, split hN (summable_norm_term2 h' _).of_norm, Finset.mul_sum]
  refine isBoundedAlgebraic_sum2 _ (fun r => ?_) (by simpa using pow_le_exp_mul2 N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (finite_coord_valuations_below_one r + (N : ℤ) • m) - finite_coord_valuations_below_one (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ finite_coord_valuations_below_one (c ∘ .inl)) +
    N ^ 2 * (finite_coord_valuations_below_one (c ∘ .inr) ⬝ᵥ finite_coord_valuations_below_one (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have hPhiPeriodic : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine ex_add_int2 (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ finite_coord_valuations_below_one (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert remaining_condition hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : GaloisActionOnDomainPoints.matrixCentralizer (finite_coord_valuations_below_one r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • GaloisActionOnDomainPoints.matrixCentralizer (u m) := by
      ext j; simp [u, intVecToComplex_apply, finite_coord_valuations_below_one]; field_simp
    have e2 : ∀ f : Fin g → SymplecticIndex g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • GaloisActionOnDomainPoints.matrixCentralizer (finite_coord_valuations_below_one (c ∘ f)) := fun f => by
      ext j; simp [intVecToComplex_apply, finite_coord_valuations_below_one]; field_simp
    have hMulVecDiffEq : (GaloisActionOnDomainPoints.matrixCentralizer (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • GaloisActionOnDomainPoints.hMem8 X *ᵥ GaloisActionOnDomainPoints.matrixCentralizer (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [intToComplex_mulVec_cast, this, mulVec_add, mulVec_smul]
      ext j; simp [intVecToComplex_apply]; field_simp; ring
    rw [inj.extend_apply, E, hMulVecDiffEq, term, e1, e2, e2, ← ex_add, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (GaloisActionOnDomainPoints.hMem8 X)ᵀ, vecMul_transpose, intToComplex_mulVec_cast S, intCast_dotProduct]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact isBoundedAlgebraic_exp_rat _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact topPath
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, hPhiPeriodic]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem embed2 {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ siegelProof g) (s0 : s ≠ 0) (h : everyAtom s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : MatrixFamily g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      IsBoundedAlgebraic (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => thetaConstantAtLevel M (rationalSymplecticAction α τ) i ^ 2)
        (fun i => ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂).det * thetaConstantAtLevel M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : intToRat A = _⟩ := clear hd
  have sp : ∀ (α : MatrixFamily g ℚ) (A : MatrixFamily g ℤ), α ∈ symplecticGroup (Fin g) ℚ → intToRat A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => intToRat_injective (by
    rw [rat_matrix_mul, rat_matrix_mul, ratCast_transpose, intToRat_smul, intToRat_J, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := exists_lagrangian_reduction A (by positivity) (sp α A hα hA)
  obtain ⟨l1, hRoutingLower, -, hRoutingCount⟩ := gram_bounds g
  have hp := mul_mem (hRoutingLower γ).1 hα
  have hP : intToRat (γ.1 * A) = (N : ℚ) • (intToRat γ.1 * α) := by rw [rat_matrix_mul, hA, mul_smul_comm]
  have ha : α = intToRat γ⁻¹.1 * (intToRat γ.1 * α) := by
    rw [← mul_assoc, ← rat_matrix_mul, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [intToRat]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, intToRat γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have hScaledOrth : ((N : ℂ)⁻¹ • (GaloisActionOnDomainPoints.hMem8 a)ᵀ) * ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 d) = 1 := by
    rw [smul_mul_smul_comm, ← intToComplex_transpose, ← map_mul, ad, GaloisActionOnDomainPoints.complexMatrix_smul, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : hMem8 p = fromBlocks ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 a) ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 b') 0 ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 d) := by
    have := congrArg hMem8 hP
    rw [complexMatrix_smul, complexMatrix_intCast, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [GaloisActionOnDomainPoints.intToComplex_apply]
  have ap : rationalSymplecticAction p τ = ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 a * τ + (N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 b') * ((N : ℂ)⁻¹ • (GaloisActionOnDomainPoints.hMem8 a)ᵀ) := by
    change ((hMem8 p).toBlocks₁₁ * τ + (hMem8 p).toBlocks₁₂) * ((hMem8 p).toBlocks₂₁ * τ + (hMem8 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv hScaledOrth]
    simp
  obtain ⟨p1, -, p2⟩ := (hRoutingCount p hp).2 τ hτ
  have hBlockEq : (hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂ = den δ.1 (rationalSymplecticAction p τ) * ((N : ℂ)⁻¹ • GaloisActionOnDomainPoints.hMem8 d) := by
    rw [ha, complexMatrix_mul, complexMatrix_intCast, ← fromBlocks_toBlocks (GaloisActionOnDomainPoints.hMem8 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hScaledOrth, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := degree_blockSum_ge hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, intToComplex_transpose, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, hZetaSpec, -, topGram⟩ := b.mono δ
  obtain ⟨t, t2, hTSpec⟩ := topGram _ p1
  have d0 := ((hRoutingLower δ).2 _ p1).1
  have cartanForm_map_one : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : LayeredIndex g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have hDenPos : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [hBlockEq, ha, p2 _ (hRoutingLower δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (rationalSymplecticAction p τ)).det = Δ at *
  have hRNeZero : (R : ℂ) ≠ 0 := by exact_mod_cast hDenPos.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [hRNeZero, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (natPow_isBoundedAlgebraic N g) (isBoundedAlgebraic_of_root_of_unity2 (z := t ^ 2 / Δ * ζ i ^ 2) cartanForm_map_one (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, hTSpec]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), hZetaSpec, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have hDetLe : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (pow_le_exp_mul2 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (natPow_isBoundedAlgebraic R (2 * g)) (int_isBoundedAlgebraic _ hDetLe)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (GaloisActionOnDomainPoints.hMem8 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, thetaConstantAtLevel, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (hQPos18 : 0 < κ.Q) (h : T.everyAtom s B τ) (m : ∀ i, s * thetaConstantAtLevel κ.Q τ i ∈ κ.K) : everyAtom s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hQPos18.ne'
  have cartanForm_map_one : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQPos18.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt hQPos18.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), thetaValue_add_int, mul_left_comm]
  refine mul_mem (κ.un _ (exp_pow_eq_one_of_int (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end PureShimura2.SubdataAndModularForms.T.K
