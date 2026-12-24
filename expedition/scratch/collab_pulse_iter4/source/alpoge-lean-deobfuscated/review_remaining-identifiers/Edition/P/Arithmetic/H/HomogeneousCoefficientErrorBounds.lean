/- Reading edition
Uses reduction identities and divisibility of coefficient differences to bound both error
terms by the size of the fifth power of a fourth root of two.
-/

import P.Arithmetic.F.FourthPowerDefectEstimates
import P.Arithmetic.M.MixedPowerSplitsAndCoefficientRigidity
import P.Arithmetic.C.CharacteristicTwoCoefficientExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => tInUnitBall K t

structure CoefficientReductionData (C : CurveData K t) (al p q k l r s j : nuUnitBall K t) : Prop where
  hASmul : IsConstant al
  cp : IsConstant p
  hCancelQ : IsConstant q
  hKCancels : IsConstant k
  cl : IsConstant l
  jSmul : IsConstant j
  h2 : al ^ 4 = 2
  one : ∀ (R : ReductionSystem K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  rRenaming : HasLevel 2 r
  sRenaming : HasLevel 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ unitBallNu (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ unitBallNu (al ^ 13)
  nu_two2 : ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ unitBallNu (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ unitBallNu (al ^ 13)
  hw : ∀ (L : List (ℕ × nuUnitBall K t)) (π S y₀ y₁ : nuUnitBall K t), (L.Forall fun q => HasLevel q.1 q.2) → IsConstant π → unitBallNu (2 : nuUnitBall K t) ≤ unitBallNu π →
    HasLevel 3 y₀ → HasLevel 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : ReductionSystem K t, R.SupportsList L ∧
      ∃ y y', R.Good 3 y ∧ R.Good 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  sqApprox : ∃ S, unitBallNu (S ^ 2 - T) < 1
  reduceR : ∀ π g d d', IsConstant π → π ≠ 0 → r = π * g → IsConstant d → IsConstant d' → unitBallNu (g - (d * T ^ 2 + d' * C.z)) < 1 → unitBallNu g < 1
  reduceS : ∀ π g d d', IsConstant π → π ≠ 0 → s = π * g → IsConstant d → IsConstant d' → unitBallNu (g - (d * 1 + d' * (C.x * T))) < 1 → unitBallNu g < 1

namespace CoefficientReductionData
variable {C : CurveData K t} {al p q k l r s j : nuUnitBall K t} (N : CoefficientReductionData C al p q k l r s j)
include N
theorem alpha_ne_zero : al ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using N.h2.symm)
theorem nu_alpha_lt_one : unitBallNu al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem paired_cubic_reduction_identities {y m f g : nuUnitBall K t} (hyCancel : IsConstant y) (hy : unitBallNu (al ^ 7) < unitBallNu y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.hASmul; have := N.cp; have := N.hCancelQ; have := N.hKCancels; have := N.cl; have := N.jSmul; have := C.xRenaming; have := C.zRenaming
  have lt : unitBallNu (al ^ 13) < unitBallNu (al ^ 6 * y) :=
    (congrArg unitBallNu (by ring)).trans_lt ((N.hASmul.pow 6).up (pow_ne_zero 6 N.alpha_ne_zero) hy)
  have key : ∀ {X S V y₀ y₁ : nuUnitBall K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → HasLevel 3 y₀ → HasLevel 3 y₁ →
      (∃ z z', HasLevel 3 z ∧ HasLevel 3 z' ∧ unitBallNu (j * X - (T ^ 7 * z + z')) ≤ unitBallNu (al ^ 13)) →
      ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl hY g1 ⟨z, z', zRenaming, hzPrime4, h⟩
    exact C.exists_cubic_residue_decomposition (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg unitBallNu (by ring)).trans_le (size_sub_le2 h (size_mul_le_left _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := expand_a_mul_c_pow_nine N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := expand_a_pow_nine_mul_c N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', hu7, huPrime3, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', exists_cubic_residue_decomposition, hProdEq59, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.nu_two2)
  refine ⟨⟨u, u', hu7, huPrime3, fun R v => ?_⟩, w, w', exists_cubic_residue_decomposition, hProdEq59, fun R v => ?_⟩
  · obtain ⟨hLeOne18, hOneLeNorm4, -, hTagBound, hBoundE5, hBoundF3, hBoundG4, hBoundH⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [hLeOne18, hOneLeNorm4, hTagBound, hBoundE5, hBoundF3, hBoundG4, hBoundH] at this
    c2 (R.G v).two, this
  · obtain ⟨hLeOne18, hOneLeNorm4, hScaledBound, -, hBoundE5, hBoundF3, hBoundG4, hBoundH⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [hLeOne18, hOneLeNorm4, hScaledBound, hBoundE5, hBoundF3, hBoundG4, hBoundH] at this
    c2 (R.G v).two, this
theorem exists_reduction_with_cubic_decomposition (L : List (ℕ × nuUnitBall K t)) {y m f : nuUnitBall K t} (hL : L.Forall fun q => HasLevel q.1 q.2) (hyCancel : IsConstant y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : ReductionSystem K t, R.SupportsList L ∧
      ∃ z z', R.Good 3 z ∧ R.Good 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.hASmul; have := N.cp; have := N.hCancelQ; have := N.hKCancels; have := N.cl; have := C.xRenaming; have := C.zRenaming
  obtain ⟨W, e⟩ := expand_mixed_fifth_power_difference N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', zRenaming, hzPrime4, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg unitBallNu (by linear_combination al ^ 2 * hr - N.h2)).trans_le (size_mul_le_left (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', zRenaming, hzPrime4, fun v => ?_⟩
  obtain ⟨hLeOne18, hOneLeNorm4, -, -, hBoundE5, hBoundF3, hBoundG4, hBoundH⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [hLeOne18, hOneLeNorm4, hBoundE5, hBoundF3, hBoundG4, hBoundH] at this
  c2 (R.G v).two, this
theorem nu_f_and_g_lt_one_of_residue_forms {R : ReductionSystem K t} (o : R.Good 1 fun _ => 1) (hGrowthT3 : R.Good 1 R.T) {π f g a b d : nuUnitBall K t} {i : ∀ v, R.κ v}
    (hPiCancels : IsConstant π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (hASmul : IsConstant a) (hBSmul : IsConstant b) (cd : IsConstant d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.Good 2 fun v => R.ρ v f) (hg : R.Good 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    unitBallNu f < 1 ∧ unitBallNu g < 1 := by
  have hGrowth72 : R.Good 1 fun v => R.T v := hGrowthT3
  obtain ⟨c, cc, hc⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 2) (k := 2) o hGrowthT3 hi 0 0
    (ReductionSystem.Good.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, e2 v)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v f + R.ρ v b) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.reduceR π f c b hPiCancels h0 hr cc hBSmul ((R.ker _).2 fun v => ?_),
    N.reduceS π g (c + d) a hPiCancels h0 hs (cc.add cd) hASmul ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem size_alpha_seven_lt_size_alpha_two : unitBallNu (al ^ 7) < unitBallNu (al ^ 2) := (congrArg unitBallNu (by ring)).trans_lt
  ((N.hASmul.pow 2).val_mul_lt_of_lt_one (pow_ne_zero 2 N.alpha_ne_zero) ((size_mul_le_left al (al ^ 4)).trans_lt N.nu_alpha_lt_one))
theorem exists_constant_factor_alpha_sq : ∃ m, IsConstant m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.hCancelQ; have := N.hKCancels; have := N.cl
  have hGP : IsConstant (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.hASmul.pow 2).exists_factor_of_le (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := hGP.exists_factor_of_le h.le
    have hNormLt := hGP.hSteps ((congrArg unitBallNu hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', hu7, huPrime3, e⟩, -⟩ := N.paired_cubic_reduction_identities (f := θ * r) (g := θ * s) hGP (N.size_alpha_seven_lt_size_alpha_two.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨hu7, huPrime3⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z hNormLt, map_one] at this
    exact CharTwoValuedField.pow_five_not_seventh_split (R.rootAvoids R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm hGP, hm⟩
theorem nu_r_and_s_lt_one [IsAlgClosed K] : unitBallNu r < 1 ∧ unitBallNu s < 1 := by
  have := N.cp; have := N.hCancelQ; have := N.hKCancels; have := N.cl
  have hGK : IsConstant (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.exists_constant_factor_alpha_sq
  obtain ⟨d, hd, cd, -⟩ := (N.hASmul.pow 2).exists_factor_of_le (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := hGK.exists_factor_of_le h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.exists_reduction_with_cubic_decomposition [] trivial hGK (mul_one _).symm hθ
    have := e R.root
    rw [R.z (hGK.hSteps ((congrArg unitBallNu hθ.symm).trans_lt h)), map_one] at this
    exact CharTwoValuedField.pow_five_not_seventh_split (R.rootAvoids R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd hGK
  obtain ⟨n, hNBound28, hn⟩ := (cm.sub2 cd).root4 four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', hu7, huPrime3, e1⟩, w, w', exists_cubic_residue_decomposition, hProdEq59, e2⟩ := N.paired_cubic_reduction_identities (N.hASmul.pow 2) N.size_alpha_seven_lt_size_alpha_two hm rfl rfl
  obtain ⟨R, ⟨o, hGrowthT3, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', hValFactor⟩ := N.exists_reduction_with_cubic_decomposition
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.rRenaming, N.sRenaming, hu7, huPrime3, exists_cubic_residue_decomposition, hProdEq59⟩ (N.hASmul.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.sqApprox
  replace hr : R.Good 2 fun v => R.ρ v r := hr
  replace hs : R.Good 2 fun v => R.ρ v s := hs
  replace hu' : R.Good 3 fun v => R.ρ v u' := hu'
  replace hw : R.Good 3 fun v => R.ρ v w := hw
  have hGrowth72 : R.Good 1 fun v => R.T v := hGrowthT3
  choose i hi a ha b hb f1 f2 hRelA2 hRelU hRelB hWeight4 using fun v => CharTwoValuedField.quadratic_pair_and_sq_split_relations (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.rootAvoids v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (ReductionSystem.constant_mem hNBound28 v) (ReductionSystem.constant_mem cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := hValFactor v; rwa [map_one, one_mul] at this)
  obtain ⟨a', hASmul, hASpec6⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 6) (k := 9) o hGrowthT3 ha 1 2 (ReductionSystem.Good.congr (by prove_complexity_bound o) hRelA2)
    (ReductionSystem.Good.congr (by prove_complexity_bound o) hRelU)
  obtain ⟨b', hBSmul, hBSpec20⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 9) (k := 6) o hGrowthT3 hb 2 1 (ReductionSystem.Good.congr (by prove_complexity_bound o) hRelB)
    (ReductionSystem.Good.congr (by prove_complexity_bound o) hWeight4)
  exact N.nu_f_and_g_lt_one_of_residue_forms o hGrowthT3 (d := d + a' ^ 2 + b' ^ 2) IsConstant.one2 one_ne_zero (one_mul _).symm (one_mul _).symm hASmul hBSmul (by cn) hi hr hs
    (fun v => by rw [← hBSpec20 v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← hASpec6 v, ← hBSpec20 v]; linear_combination f2 v
theorem coefficient_bounds2 [IsAlgClosed K] : unitBallNu r ≤ unitBallNu (al ^ 5) ∧ unitBallNu s ≤ unitBallNu (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.exists_constant_factor_alpha_sq
  obtain ⟨r1, s1⟩ := N.nu_r_and_s_lt_one
  obtain ⟨mid, -, e1⟩ := exists_constant_max_size r s
  obtain ⟨y, hyCancel, e⟩ := exists_constant_max_size mid m
  rw [e1] at e
  have hLeOne18 := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have hOneLeNorm4 := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : unitBallNu y ≤ unitBallNu (al ^ 5) from ⟨hLeOne18.trans h, hOneLeNorm4.trans h⟩
  refine le_of_not_gt fun h => ?_
  have hLt := ne_zero_of_size_pos ((val_nonneg2 _).trans_lt h)
  obtain ⟨f, hf, -, hFProp⟩ := hyCancel.exists_factor_of_le hLeOne18
  obtain ⟨g, hg, -, hGProp⟩ := hyCancel.exists_factor_of_le hOneLeNorm4
  obtain ⟨n, hn, hNBound28, -⟩ := hyCancel.exists_factor_of_le ((le_max_right _ _).trans e.ge)
  replace hNBound28 := hNBound28 cm
  obtain ⟨⟨u, u', hu7, huPrime3, e2⟩, -⟩ := N.paired_cubic_reduction_identities (m := n) (f := f) (g := g) ((N.hASmul.pow 2).mul hyCancel)
    ((congrArg unitBallNu (by ring)).trans_lt ((N.hASmul.pow 2).up (pow_ne_zero 2 N.alpha_ne_zero) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, hGrowthT3, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨hFProp _ N.rRenaming, hGProp _ N.sRenaming, hu7, huPrime3⟩
  replace hr : R.Good 2 fun v => R.ρ v f := hr
  replace hs : R.Good 2 fun v => R.ρ v g := hs
  replace hu : R.Good 3 fun v => R.ρ v u := hu
  replace hu' : R.Good 3 fun v => R.ρ v u' := hu'
  have hGrowth72 : R.Good 1 fun v => R.T v := hGrowthT3
  have hValFactor : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 hRelA2 hRelU using fun v => CharTwoValuedField.quadratic_pair_and_split_components (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.rootAvoids v) (hr.1 v) (hs.1 v) (ReductionSystem.constant_mem hNBound28 v) (hu.1 v) (hu'.1 v) (hValFactor v)
  obtain ⟨a', hASmul, hASpec6⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 3) (k := 7) o hGrowthT3 ha 0 0 (hu.congr fun v => by linear_combination -hRelA2 v)
    (ReductionSystem.Good.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by prove_complexity_bound o) fun v => by c2 (R.G v).two, hValFactor v + R.T v ^ 7 * hRelA2 v)
  obtain ⟨b', hBSmul, hBSpec20⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 4) (k := 3) o hGrowthT3 hb 0 0
    (ReductionSystem.Good.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by prove_complexity_bound o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * hASpec6 v)
    (hu'.congr fun v => by linear_combination -hRelU v)
  obtain ⟨c1, hCLt⟩ := N.nu_f_and_g_lt_one_of_residue_forms o hGrowthT3 hyCancel hLt hf hg hASmul hBSmul hNBound28 hi hr hs (fun v => by rw [← hBSpec20 v]; exact f1 v)
    fun v => by rw [← hASpec6 v]; exact f2 v
  have hRoot := hValFactor R.root
  rw [R.z c1, R.z hCLt] at hRoot
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (CharTwoValuedField.H.constant_mem (zero_mem _)).mono (by decide)
  have hRootBound := R.size_lt_one _ hNBound28 _ (CharTwoValuedField.seventh_pow_decomposition_unique (R.rootAvoids R.root) (ReductionSystem.constant_mem hNBound28 _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination hRoot)).1
  exact (max_lt (max_lt ((congrArg unitBallNu hf).trans_lt (hyCancel.val_mul_lt_of_lt_one hLt c1)) ((congrArg unitBallNu hg).trans_lt (hyCancel.val_mul_lt_of_lt_one hLt hCLt)))
    ((congrArg unitBallNu hn).trans_lt (hyCancel.val_mul_lt_of_lt_one hLt hRootBound))).ne e.symm
end CoefficientReductionData

end ArithmeticCore.GaussNorm
