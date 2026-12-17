/- Reading edition
Combines base existence and Galois conjugation of normalized theta values to prove the
Galois property at a given level, and combines several analytic inputs to derive
uniformization from a grading.
-/

import P.Siegel.N.NormalizedConjugateThetaExistence
import P.Siegel.F.FrameChartAndUniformizationAssembly
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex

theorem normalizedThetaGalois_of_conjugation (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegelProof g, ∃ τ' ∈ siegelProof g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : SymplecticIndex g → ℤ, σ (exceptionRateNNReal τ fun i => (y i : ℚ) / L) = κ * exceptionRateNNReal τ' fun i => (((degree4 g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : NormalizedThetaGaloisAtLevel g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have hLevelDvd2 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have hTwiceLevelSqDvd : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hLevelDvd2 h) 2)
  have hTwiceLevelDvdSq : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => exists_galois_root_power σ (hL2 n)
  have : ∀ n, ∃ t ∈ siegelProof g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ integerLattice4 (SymplecticIndex g) →
      σ (complexEquality τ y) = s * complexEquality t (hMem8 (degree4 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [theta_rational_eq2, theta_rational_eq2, ← intToComplex_mulVec_cast, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs hWitness using this
  have : ∀ n, ∃ δ : MatrixFamily g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ sameValueAt (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, complexEquality (t (n + 1)) y = κ * complexEquality (t n) (hMem8 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := exists_galois_root_power σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ integerLattice4 (SymplecticIndex g) → σ (complexEquality τ (hMem8 (degree4 g k') *ᵥ z)) = s m * complexEquality (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (degree_mul_inverse_congruent_one (hL2 n) (galois_root_of_dvd (hL2 m) (hTwiceLevelSqDvd hm) (hk m)) hk').mulVec_shift_two_mul_level dvd_rfl hz
        rw [hWitness m _ (smul_mulVec_mem_lattice _ (smul_mem_lattice_of_dvd2 (hLevelDvd2 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (theta_datum l1 (ht m)).remaining_condition hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, theta_eq_phase_mul_constant, theta_eq_phase_mul_constant, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (natCast_smul_inv_mem (hL n) _), a (n + 1) n.le_succ _ (natCast_smul_inv_mem (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := theta_transform_exists_scalar l1 routing_lower_bound γ (ht (n + 1)) (ratIndicator_invariant_of_level_two l1 (B.hLiftCongr γ hγ))
    rw [← e] at h
    have hSymplectic5 := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.hLiftCongr γ hγ with c | c
    · exact ⟨γ.1, hSymplectic5, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using hSymplectic5, congr_iff_limMatrix_eq.2 (by rw [map_neg, congr_iff_limMatrix_eq.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, theta_neg, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → MatrixFamily g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have hSymplecticTransform : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, complexEquality (t n) y = c * complexEquality (t 0) (hMem8 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → MatrixFamily g ℤ := fun n => P n * degree4 g (k n)
  have v1 : ∀ a b, a ≤ b → sameValueAt (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : rho2 (2 * Lv a) (P a) = rho2 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, congr_iff_limMatrix_eq.1 ((d2 b).of_dvd3 (Nat.mul_dvd_mul_left 2 (hLevelDvd2 h))), map_one, mul_one]
    have h2 := (congruent_degree_of_zmod_eq (g := g) (intCast_eq_of_exp_div_eq (hL2 a) ((hk a).symm.trans (galois_root_of_dvd (hL2 b) (hTwiceLevelSqDvd h) (hk b))))).of_dvd3 (hTwiceLevelDvdSq a)
    rw [congr_iff_limMatrix_eq, map_mul, map_mul, h1, congr_iff_limMatrix_eq.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ integerLattice4 (SymplecticIndex g) → σ (complexEquality τ y) = s 0 * complexEquality (t 0) (hMem8 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := hSymplecticTransform n
    have a : ∀ y, (Lv n : ℂ) • y ∈ integerLattice4 (SymplecticIndex g) → σ (complexEquality τ y) = s n * c * complexEquality (t 0) (hMem8 (v n) *ᵥ y) := fun y hy => by
      rw [hWitness n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.ratIndicator τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [theta_eq_phase_mul_constant, ← map_ne_zero σ] at h0
    have hy := natCast_smul_inv_mem hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).mulVec_shift_two_mul_level (N := M) (by simp [Lv]) hy
    have a1 := hWitness 0 _ (smul_mem_lattice_of_dvd2 (hML 0) hy)
    have a2 := a _ (smul_mem_lattice_of_dvd2 (hML n) hy)
    rw [← one_mul (degree4 g (k 0)), ← P0, e, (theta_datum l1 (ht 0)).remaining_condition (smul_mulVec_mem_lattice _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let levelIndex : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have hDvdTwiceLevel : ∀ N, 0 < N → N ∣ 2 * Lv (levelIndex N) := fun N hN => by
    simp only [levelIndex]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (levelIndex N), compatibleLift_iff_transport.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (levelIndex N),
    galois_root_of_dvd (hL2 _) ((hDvdTwiceLevel N hN).trans (hTwiceLevelDvdSq _)) (hk _), congr_iff_limMatrix_eq.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (smul_mem_lattice_of_dvd2 ?_ hy)⟩, k 0, by simp [levelIndex, v, P0, degree4], ?_⟩
  · rcases le_total (levelIndex N) (levelIndex N') with h | h
    · exact (v1 _ _ h).of_dvd3 (hDvdTwiceLevel N (Nat.pos_of_dvd_of_pos b a))
    · exact congr_iff_limMatrix_eq.2 (congr_iff_limMatrix_eq.1 ((v1 _ _ h).of_dvd3 (b.trans (hDvdTwiceLevel N' a)))).symm
  · calc _ = (degree4 g (k (levelIndex N)))ᵀ * ((P (levelIndex N))ᵀ * J (Fin g) ℤ * P (levelIndex N)) * degree4 g (k (levelIndex N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(hSymplecticTransform _).1, degree_symplectic_similitude]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (hDvdTwiceLevel N' a)))
  · have := galois_root_of_dvd (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (hTwiceLevelDvdSq 0)) (hk 0)
    exact_mod_cast this


end Siegel2.GaloisActionOnDomainPoints

namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analyticUniformization_of_grading (hSum8 : hLambdaBounds) (routingDepth : RealSpanLieClosure) (hEstimate13 : hBetaLe5) (conn : FrameChartExistence) (analytic_arc_lie_bound : analyticArcLieAlgebraBound) {g M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hL : GradingRep g M 𝒯) : AnalyticUniformizationAtLevel g M := by
  classical
  rintro τ c₀ ⟨hTauCond, hs, t1, hTauSpec, hPowNeZero⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangularCoords (τ t)) = τ t := fun t ht => (hSum8 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, upperTriangularCoords (τ t) ∈ heightSubmodule g := fun t ht => by
    show sym _ ∈ siegelProof g
    rw [hsym t ht]
    exact hs t ht
  have hChartEq : ∀ t ∈ ball (0 : ℂ) 1, imagPartMatrix (upperTriangularCoords (τ t)) = hcLe2 (τ t) := fun t ht => by
    unfold imagPartMatrix
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => upperTriangularCoords (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (hTauCond p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (upperTriangularCoords (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, hSymplectic5, hLieCond, hLieSpec, s, hind, hdim⟩ := analytic_arc_lie_bound g _ U (fun t => upperTriangularCoords (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h hTauSpec
    exact hPowNeZero (by rw [← hsym _ hTauSpec, ← hsym _ hz]; exact congrArg sym this))
  have h3 := hEstimate13 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz hLieCond (routingDepth g 𝔫).1 hLieSpec
  refine ⟨𝔫, ⟨hs 0 hz, hSymplectic5, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← hChartEq 0 hz]
    exact hLieCond _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← hChartEq 0 hz, ← hChartEq t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_transcendence_bound s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_transcendence_bound s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (imagPartMatrix (upperTriangularCoords (τ 0))) = anticommutingSubmodule (τ 0) := by rw [lower_left_trace_eq_pp, imagPartMatrix, hsym 0 hz]
    unfold hFinMod project2
    rw [← h5]
    beta_reduce at hdim
    omega


end Siegel2.AnalyticUniformization
