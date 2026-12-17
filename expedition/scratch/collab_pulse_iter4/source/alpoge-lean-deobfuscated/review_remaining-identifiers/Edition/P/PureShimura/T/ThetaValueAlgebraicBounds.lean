/- Reading edition
Shows that roots of unity, integers and natural powers are bounded algebraic numbers, that
bounds descend from powers, and propagates such bounds to theta values under isogeny
transformations.
-/

import P.PureShimura.C.CramerKernelSpanAndIntegralBounds
import P.Siegel.T.ThetaCoordinateIdentities
import P.AdditionalResults.T.ThetaTorsionValueReduction
import P.AdditionalResults.T.TraceDualityAndCongruenceLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints hiding hMem8 realSquareMatrix matrixCentralizer
open W (IsBoundedAlgebraic)
open W.CramerKernelSpan
variable {g : ℕ} {τ : CoordinateFamily g} {s : ℂ} {B : ℝ}

theorem isBoundedAlgebraic_of_root_of_unity2 {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : IsBoundedAlgebraic 0 z :=
  ⟨IsIntegral.of_pow hn (h ▸ isIntegral_one), fun σ => by
    rw [norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn.ne', Real.exp_zero]⟩
theorem isBoundedAlgebraic_exp_rat (q : ℚ) : IsBoundedAlgebraic 0 (ex q) := isBoundedAlgebraic_of_root_of_unity2 q.den_pos (by
  rw [← zpow_natCast, ← ex_int_mul2, ← ex_intCast q.num]
  congr 1
  exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (Rat.den_mul_eq_num q))
theorem isBoundedAlgebraic_sum2 {ι : Type} [Fintype ι] {B' : ℝ} (f : ι → ℂ) (h : ∀ i, IsBoundedAlgebraic B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    IsBoundedAlgebraic (B' + B) (∑ i, f i) := by
  simpa using ratio_scalar_descends (B' := B') Finset.univ (fun _ => 1) f (fun i _ => h i) (by simpa using hc)
theorem int_isBoundedAlgebraic (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : IsBoundedAlgebraic B n :=
  ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩
theorem pow_le_exp_mul2 (R k : ℕ) : (R : ℝ) ^ k ≤ Real.exp (k * R) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg R) (by linarith [Real.add_one_le_exp (R : ℝ)]) k
theorem natPow_isBoundedAlgebraic (R k : ℕ) : IsBoundedAlgebraic (k * R) ((R : ℂ) ^ k) := by
  simpa using int_isBoundedAlgebraic (B := k * R) (R ^ k) (by simpa using pow_le_exp_mul2 R k)
theorem bounded_of_pow_bounded {x : ℂ} {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B) (h : IsBoundedAlgebraic B (x ^ n)) : IsBoundedAlgebraic B x :=
  ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))⟩
theorem doubleCoverPoly (C k : ℕ) {x : ℝ} (h : 2 ≤ x) : C * x ^ k ≤ x ^ (C + k) := by
  rw [pow_add]
  have : (C : ℝ) ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_right (this.trans (pow_le_pow_left₀ zero_le_two h C)) (by positivity)

def everyAtom (s : ℂ) (B : ℝ) (τ : CoordinateFamily g) : Prop := ∀ y : SymplecticIndex g → ℚ, IsBoundedAlgebraic B (s * exceptionRateNNReal τ y)

theorem all (d : ThetaAndLieBounds.ThetaStandardAndRational) (hτ : τ ∈ siegelProof g) {M : ℕ} (hM : 0 < M) (s0 : s ≠ 0) (h : ∀ i, IsBoundedAlgebraic B (s * thetaConstantAtLevel (2 * M) τ i)) :
    everyAtom (2 ^ g * s) (6 * g + B) τ := fun y => by
  obtain ⟨t1, t2⟩ := (d g).2 τ hτ
  obtain ⟨d1, d2, -⟩ := ThetaMatrixArithmetic.cast_finrank_pos _ (-J (Fin g) ℤ) (-hcLe2 τ) (ThetaAndLieBounds.realOrder τ) s s0
  have hh : ∀ c, IsBoundedAlgebraic B ((s • ThetaAndLieBounds.realOrder τ) (ThetaMatrixArithmetic.cellsFromWires c)) := fun c => by
    have := h fun i => ⟨c i * M, by have := (c i).2; nlinarith⟩
    rw [thetaConstantAtLevel, ← t2] at this
    change IsBoundedAlgebraic B (s * ThetaAndLieBounds.realOrder τ (ThetaMatrixArithmetic.cellsFromWires c))
    convert this using 3
    ext i
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [ThetaMatrixArithmetic.cellsFromWires]
    push_cast
    field_simp
  choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => (y i).den) (Finset.mem_univ i)
  have p : 0 < ∏ i, (y i).den := Finset.prod_pos fun i _ => (y i).den_pos
  have e : (s • ThetaAndLieBounds.realOrder τ) (ThetaMatrixArithmetic.survives (∏ i, (y i).den) fun i => (y i).num * m i) = s * exceptionRateNNReal τ y := by
    rw [← t2, Pi.smul_apply, smul_eq_mul]
    congr 2
    ext i
    have m0 : (m i : ℝ) ≠ 0 := by
      have := hm i ▸ p
      exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
    rw [ThetaMatrixArithmetic.survives, hm i, Rat.cast_def]
    push_cast
    rw [mul_div_mul_right _ _ m0]
  rw [mul_assoc, ← e]
  refine ⟨ThetaMatrixArithmetic.D.int (d1 t1) (d2 g (ThetaAndLieBounds.two_pow_d_le_D g τ hτ)) (fun c => (hh c).1) p _, fun σ => ?_⟩
  have := ThetaMatrixArithmetic.D.norm_galois_torsion_le (d1 t1) (d2 g (ThetaAndLieBounds.two_pow_d_le_D g τ hτ)) σ (fun c => (hh c).2 σ) p fun i => (y i).num * m i
  rw [map_mul, norm_mul, map_pow, map_ofNat, norm_pow, Complex.norm_ofNat, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  convert pow_le_exp_mul2 2 (g + Fintype.card (SymplecticIndex g)) using 2
  simp
  ring

def finite_coord_valuations_below_one {R : ℕ} (k : Fin g → Fin R) : Fin g → ℤ := fun j => (k j : ℕ)
theorem sum_roots_of_unity2 {R : ℕ} (hR : 0 < R) (n : ℤ) : ∑ k : Fin R, ex (n * (k : ℕ) / R) = if (R : ℤ) ∣ n then (R : ℂ) else 0 := by
  have hRComplexNeZero : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e : ∀ k : ℕ, ex (n * k / R) = ex (n / R) ^ k := fun k => by
    rw [← zpow_natCast, ← ex_int_mul2]; congr 1; push_cast; ring
  simp only [e]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have : ex (n / R) = 1 := by rw [← ex_intCast m, hm]; congr 1; push_cast; field_simp
    simp [this]
  · rw [Fin.sum_univ_eq_sum_range (fun k => ex (n / R) ^ k), geom_sum_eq, ← e, mul_div_cancel_right₀ _ hRComplexNeZero, ex_intCast, sub_self,
      zero_div]
    intro h1
    obtain ⟨m, hm⟩ := exists_int_of_ex_eq_one h1
    rw [div_eq_iff hRComplexNeZero] at hm
    exact h ⟨m, by rw [mul_comm]; exact_mod_cast hm⟩
theorem trace_zero_on_real_span {R : ℕ} (hR : 0 < R) (n : Fin g → ℤ) :
    ∑ k : Fin g → Fin R, ex (GaloisActionOnDomainPoints.matrixCentralizer n ⬝ᵥ GaloisActionOnDomainPoints.matrixCentralizer (finite_coord_valuations_below_one k) / R) = if ∀ j, (R : ℤ) ∣ n j then (R : ℂ) ^ g else 0 := by
  have := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin R))) fun j k => ex (n j * (k : ℕ) / R)
  simp only [sum_roots_of_unity2 hR, Fintype.piFinset_univ, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  convert this.symm using 2
  simp only [ex, dotProduct, Finset.sum_div, Finset.mul_sum, exp_sum, intVecToComplex_apply, finite_coord_valuations_below_one, Int.cast_natCast]
theorem discrete_fourier_inversion {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (w : Fin g → ℤ) :
    (R : ℂ) ^ g * F w = ∑ k : Fin g → Fin R, ∑ r : Fin g → Fin R, F (finite_coord_valuations_below_one r) * ex (GaloisActionOnDomainPoints.matrixCentralizer (w - finite_coord_valuations_below_one r) ⬝ᵥ GaloisActionOnDomainPoints.matrixCentralizer (finite_coord_valuations_below_one k) / R) := by
  have hRIntPos : (0 : ℤ) < R := Int.natCast_pos.2 hR
  obtain ⟨c, m, hc⟩ : ∃ (c : Fin g → Fin R) (m : Fin g → ℤ), w = finite_coord_valuations_below_one c + (R : ℤ) • m :=
    ⟨fun i => ⟨(w i % R).toNat, (Int.toNat_lt (Int.emod_nonneg _ hRIntPos.ne')).2 (Int.emod_lt_of_pos _ hRIntPos)⟩, fun i => w i / R,
      funext fun i => by simp [finite_coord_valuations_below_one, Int.toNat_of_nonneg (Int.emod_nonneg _ hRIntPos.ne'), Int.emod_add_mul_ediv]⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, trace_zero_on_real_span hR]
  rw [Finset.sum_eq_single c, if_pos fun j => ⟨m j, by simp [hc]⟩, hc, hp, mul_comm]
  · refine fun r _ hr => (congrArg _ (if_neg fun H => hr (funext fun j => Fin.ext ?_))).trans (mul_zero _)
    have := (H j).sub (dvd_mul_right (R : ℤ) (m j))
    have := Int.eq_zero_of_abs_lt_dvd this (by
      have := (r j).2; have := (c j).2
      simp only [hc, finite_coord_valuations_below_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_lt]; omega)
    simp only [hc, finite_coord_valuations_below_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    omega
  · simp

def E (τ : CoordinateFamily g) (v : Fin g → ℂ) : ℂ := ex (v ⬝ᵥ τ *ᵥ v / 2)
theorem remaining_condition (hτ : τ ∈ siegelProof g) (h : everyAtom s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, IsBoundedAlgebraic 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) :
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
  simpa [epsilon_eq_first_offset_mul_ratio, complexEquality] using mul (mul (hF (finite_coord_valuations_below_one p.2)) (isBoundedAlgebraic_exp_rat (q p))) (h (y p.1))

theorem split {N : ℕ} (hN : 0 < N) {G : (Fin g → ℤ) → ℂ} (hG : Summable G) :
    ∑' n, G n = ∑ r : Fin g → Fin N, ∑' m, G (finite_coord_valuations_below_one r + (N : ℤ) • m) := by
  have : NeZero N := ⟨hN.ne'⟩
  let e : (Fin g → Fin N) × (Fin g → ℤ) ≃ (Fin g → ℤ) := (Equiv.prodComm _ _).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => (Int.divModEquiv N).symm))
  rw [← e.tsum_eq, Summable.tsum_prod (f := fun c => G (e c)) (e.summable_iff.2 hG), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => tsum_congr fun m => congrArg G (funext fun j => ?_)
  simp [e, finite_coord_valuations_below_one, Int.divModEquiv, mul_comm, add_comm]

theorem degree_blockSum_ge (hτ : τ ∈ siegelProof g) (h : everyAtom s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (X D S : Matrix (Fin g) (Fin g) ℤ)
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
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) using 2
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
      exact isBoundedAlgebraic_exp_rat _
    · rw [Function.extend_apply' _ _ _ H]
      exact topPath
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, hPhiPeriodic]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩

end PureShimura2.SubdataAndModularForms.T
