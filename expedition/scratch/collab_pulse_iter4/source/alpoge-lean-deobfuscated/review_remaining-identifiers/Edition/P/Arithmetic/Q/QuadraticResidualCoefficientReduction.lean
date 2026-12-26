/- Reading edition
Constructs coefficients reducing s² + T + π²s modulo Q, T² and constants, with a common
bound on the squared residual and two coefficient expressions.
-/

import P.Arithmetic.N.NormalFormSquareDecomposition

noncomputable section
namespace ArithmeticCore.GaussNorm.SecondOrderData
open ArithmeticCore.ValuationComplexes

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => tInUnitBall K t
variable {C : CurveData K t} {μ π a δ s w b c r n Q : nuUnitBall K t} (N : SecondOrderData C μ π a δ s w b c r n Q)
include N

theorem exists_quadratic_approx_with_error_bounds {j₀ : nuUnitBall K t} (c₀ : IsConstant j₀) (h₀ : unitBallNu (C.p - j₀ * C.x * C.z) ≤ unitBallNu (μ ^ 2)) : ∃ e k l g L : nuUnitBall K t,
    IsConstant e ∧ IsConstant k ∧ IsConstant l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ unitBallNu L ≤ max (unitBallNu (μ ^ 2)) (unitBallNu ((π ^ 2) ^ 2 * μ)) ∧
    unitBallNu (g ^ 2) ≤ unitBallNu L ∧ unitBallNu (e ^ 2 + μ) ≤ unitBallNu L ∧ unitBallNu (μ * π ^ 2 + e ^ 3) ≤ unitBallNu L := by
  have := N.hSRenaming; have := N.hRRenaming; have := N.hPiCancels; have := N.hWCancels; have := N.cc; have := N.hBCancels; have := N.hNormSpec4; have degree_bound_two_Q := N.degree_bound_two_Q
  have := N.ga; have := N.hMem40; have := C.xRenaming; have := C.zRenaming; have := C.gp
  have hμ := N.hμ
  have hE : unitBallNu (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg unitBallNu (by ring)).trans_lt (size_add_lt (size_add_lt N.hs
    ((size_mul_le_left 2 T).trans_lt (by rw [C.nu_two2]; norm_num))) ((size_mul_le_left π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, hKSpec, cl, ne, hSizeLt, hGrading, ho⟩ := C.exists_triple_reduction_coeffs (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) degree_bound_two_Q
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := CharTwoValuedField.coeffs_zero_of_cubic_quartic_relation (R.rootAvoids v) (N.residue3 R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.reduction_Q_sq_eq R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace hSizeLt := hSizeLt.trans_lt hE
  replace hGrading := hGrading.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have hTwoProp : HasLevel 2 g := by rw [← hg]; gg
  have hSizeLtOne : unitBallNu g < 1 := hg ▸ size_sub_lt hE (size_add_lt (size_add_lt ((size_mul_le_left _ _).trans_lt ne) ((size_mul_le_left _ _).trans_lt hSizeLt))
    ((size_mul_le_left _ _).trans_lt hGrading))
  have sp : ∀ {x : nuUnitBall K t} (m : ℕ), unitBallNu x < 1 → unitBallNu (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg unitBallNu (pow_succ _ m)).trans_lt ((size_mul_le_right _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := exists_constant_max_size (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := exists_constant_max_size (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, hLSpec, eL⟩ := exists_constant_max_size L1 L2
  rw [e1, e2] at eL
  have hBoundLL := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have hBoundRL := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have hBoundLR := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have hBoundRR := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, hKSpec, cl, hg, le_of_not_gt fun hL => ?_, hBoundLL, hBoundRL, hBoundRR⟩
  have hLSizeLt : unitBallNu L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 hSizeLtOne) (size_add_lt (sp 1 ne) hμ)) (max_lt
    (size_add_lt (size_add_lt (size_add_lt (sp 1 hSizeLt) (sp 1 hGrading)) (sp 3 N.small)) ((size_mul_le_left _ _).trans_lt hμ))
    (size_add_lt ((size_mul_le_left _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, hYSpec, rfl⟩ := hLSpec.root4 two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, hFirstLt⟩ := max_lt_iff.1 hL
  have p0 := (val_nonneg2 _).trans_lt m1
  have hPZeroAux := ne_zero_of_size_pos p0
  have ny : unitBallNu y < 1 := (lt_of_sq_lt (g := 1) (by rwa [one_pow, size_one4])).trans_eq size_one4
  obtain ⟨G, rfl, -, hGSpec⟩ := hYSpec.exists_factor_of_le (size_le_of_pow_le two_ne_zero hBoundLL)
  replace hTwoProp := hGSpec 2 hTwoProp
  obtain ⟨i, h4, ci, -⟩ := hLSpec.exists_factor_of_le hBoundRL
  obtain ⟨j, h5, hJSpec, -⟩ := hLSpec.exists_factor_of_le hBoundLR
  obtain ⟨x, hx, hXSpec, -⟩ := hLSpec.exists_factor_of_le hBoundRR
  replace ci := ci (by cn)
  replace hJSpec := hJSpec (by cn)
  replace hXSpec := hXSpec (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, HasLevel 3 y₀ ∧ HasLevel 3 y₁ ∧
      unitBallNu (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < unitBallNu (y ^ 2) ∧ unitBallNu (e ^ 4) < unitBallNu (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) p0
    have f := fun {z : nuUnitBall K t} (h : unitBallNu z < 1) => (hψ _).2 (hLSpec.val_mul_lt_of_lt_one hPZeroAux h)
    have g1 := f N.hπ
    have g2 := f ne
    have hImgAnalytic := f hSizeLt
    have hImgGrading := f hGrading
    have hImgSmall := f N.small
    have hImgNy := f ny
    have hPsiProd := (hψ _).2 (size_mul_lt_sq_of_lt_of_le (lt_of_sq_lt m1) le_rfl)
    have hPsiM := (hψ _).2 m1
    have hPsiProdHn := (hψ _).2 (size_mul_lt_sq_of_lt_of_le (lt_of_sq_lt m1) (lt_of_sq_lt hn).le)
    have hPsiHn := (hψ _).2 hn
    have hPsiRho := (hψ _).2 hFirstLt
    have hPsiHZero := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have hMulLeftLe := congrArg ψ h4
    have hPsiHFive := congrArg ψ h5
    have hPsiHx := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have hPsiHd := congrArg ψ N.hd
    have hPsiXZ := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 hImgAnalytic hImgGrading hImgSmall hImgNy hPsiProd hPsiM hPsiProdHn hPsiHn hPsiRho hPsiHZero a0 a1 a2 a3 hMulLeftLe hPsiHFive hPsiHx a7 hPsiHd hPsiXZ ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * hPsiM
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * hMulLeftLe + ψ e * ψ i * g2 - ψ y * ψ i * hPsiProd + hPsiM⟩
    linear_combination ψ j₀ * char_two_perturbed_product_expansion two a1 a2 a3 hMulLeftLe hPsiHFive hPsiHx a7 hPsiHd rfl hPsiXZ g1 hImgAnalytic hImgGrading hImgSmall hImgNy hPsiProd hPsiM hPsiProdHn hPsiHn hPsiRho + ψ Q ^ 4 * hPsiHZero
  obtain ⟨u, u', hUSpec, hUPrimeSpec, e2⟩ := N.exists_cubic_split_of_small_remainder (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) hLSpec m1 hFirstLt (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) (size_pos_of_ne_zero (pow_ne_zero 2 hPZeroAux))
      have g1 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le he (val_add_le2 hW.le (size_mul_le_left (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (size_mul_lt_sq_of_lt_of_le m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, hOSpec, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.hWeightAux4 [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.hSRenaming, hTwoProp, hUSpec, hUPrimeSpec⟩ hLSpec m1 g₀ g₁ hW
  choose d hd hValFactor hDirBound3 hChoiceSpec6 using fun v => CharTwoValuedField.square_form_of_coupled_relations (R.rootAvoids v) (N.residue3 R v) (ReductionSystem.constant_mem ci v) (ReductionSystem.constant_mem hJSpec v) (ReductionSystem.constant_mem hXSpec v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.rho_p_eq_t, N.residue_x_eq_T, N.residue_z_eq_one] at a1
      rwa [mul_right_cancel₀ (CharTwoValuedField.t_ne_zero (R.rootAvoids v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.rho_p_eq_t] at this)
  have hG' : R.Good 2 fun v => R.ρ v G := hG
  have hu1 : R.Good 3 fun v => R.ρ v u := hu
  have hTGrowthOne : R.Good 1 fun v => R.T v := hOSpec
  have o' : R.Good 0 fun _ => 1 := (ReductionSystem.Good.of_constant IsConstant.one2).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o hOSpec hd 1 0 (by prove_complexity_bound o)
    (fun v d b => CharTwoValuedField.valuation_t_sq_eq_one d b)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, hChoiceSpec6 v)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by prove_complexity_bound o)
      fun v => by c2 (R.G v).two, hDirBound3 v)
  obtain ⟨d1, c1, f1⟩ := ci.root4 two_pos
  obtain ⟨d2, hDTwoSpec, f2⟩ := cd.root4 two_pos
  obtain ⟨d3, hDThreeSpec, hDThreeEq⟩ := (cd.add hJSpec).root4 two_pos
  have hOResult := ho y G d1 d2 d3 hYSpec (left_ne_zero_of_mul (pow_two y ▸ hPZeroAux)) hg c1 hDTwoSpec hDThreeSpec ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) hDThreeEq
    have hMulLeftLe := hDirBound3 v
    rw [hd' v] at hMulLeftLe
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 hMulLeftLe ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq (by
      c2 (R.G v).two, hMulLeftLe + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.reduction_Q_sq_eq R v)))
  have hMulLeftLe : R.ρ R.root G ^ 2 = _ := hDirBound3 R.root
  rw [R.z hOResult, zero_pow two_ne_zero] at hMulLeftLe
  obtain ⟨hGroundFirst, hGroundSecond, hGroundThird⟩ := CharTwoValuedField.coeffs_zero_of_cubic_quartic_relation (R.rootAvoids _) (N.residue3 R _) (ReductionSystem.constant_mem ci _) (hd _) (add_mem (hd _) (ReductionSystem.constant_mem hJSpec _)) hMulLeftLe.symm
  rw [hGroundSecond, zero_add] at hGroundThird
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact hLSpec.val_mul_lt_of_lt_one hPZeroAux (sp 1 hOResult)
  · rw [h4]; exact hLSpec.val_mul_lt_of_lt_one hPZeroAux (R.size_lt_one _ ci _ hGroundFirst)
  · rw [h5]; exact hLSpec.val_mul_lt_of_lt_one hPZeroAux (R.size_lt_one _ hJSpec _ hGroundThird)
  · rw [hx]; exact hLSpec.val_mul_lt_of_lt_one hPZeroAux (R.size_lt_one _ hXSpec _ (hValFactor R.root))

end ArithmeticCore.GaussNorm.SecondOrderData
