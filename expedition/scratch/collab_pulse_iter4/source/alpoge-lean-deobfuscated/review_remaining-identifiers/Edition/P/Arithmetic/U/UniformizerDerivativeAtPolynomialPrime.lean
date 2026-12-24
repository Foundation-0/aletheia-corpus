/- Reading edition
Uses finite dimensionality to factor an evaluated irreducible polynomial into a
uniformizer power and a unit, then studies the uniformizer derivative with respect to the
parameter.
-/

module
public import P.Arithmetic.R.RegularDifferentialTraceStatements
public import P.Arithmetic.D.DifferentialsRankOneOverCurve

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace UniformizerDerivativeBound

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem trdeg_eq_one_of_finite_dimensional_adjoin {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    Algebra.trdeg k K = 1 := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set K)
  rw [Cardinal.mk_singleton] at hle
  have : Algebra.Transcendental k K := ⟨⟨t, ht⟩⟩
  exact le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr this))

theorem parameter_differential_ne_zero_spans [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    KaehlerDifferential.D k K t ≠ 0 ∧ ∀ w : Ω[K⁄k], ∃ a : K, w = a • KaehlerDifferential.D k K t := by
  obtain ⟨b, hb⟩ := DifferentialsRankOne.exists_pair_det_eq_vanishingProduct (trdeg_eq_one_of_finite_dimensional_adjoin ht) t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp

theorem d_eq_directional_derivative_smul [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] {w : K}
    (hw : KaehlerDifferential.D k K w ≠ 0) (u : K) :
    KaehlerDifferential.D k K u = differentialRatio k K w u • KaehlerDifferential.D k K w := by
  obtain ⟨-, hrep⟩ := parameter_differential_ne_zero_spans ht
  obtain ⟨a, ha⟩ := hrep (KaehlerDifferential.D k K u)
  obtain ⟨c, hc⟩ := hrep (KaehlerDifferential.D k K w)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw (by rw [hc, zero_smul])
  have hex : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K w :=
    ⟨a / c, by rw [ha, hc, smul_smul, div_mul_cancel₀ a hc0]⟩
  rw [differentialRatio, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

variable {t : K} {P : k[X]} {O : ValuationSubring K}

theorem valuation_eq_one_of_unit {x : K} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff x).mpr h1) ?_
  have h := O.valuation.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, map_one] at h
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).mpr h2) _
    _ = O.valuation x := mul_one _

theorem aeval_mem (hk : ContainsConstants k K O) (ht : t ∈ O) (f : k[X]) : aeval t f ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)

theorem valuation_aeval_eq_one {f : k[X]} (hO : TowerMatchesFrame k K t P O) (hc : IsCoprime P f) :
    O.valuation (aeval t f) = 1 := by
  obtain ⟨hk, ht, hq⟩ := hO
  obtain ⟨A, B, hAB⟩ := hc
  have hm : ∀ g : k[X], O.valuation (aeval t g) ≤ 1 := fun g =>
    (O.valuation_le_one_iff _).mpr (aeval_mem hk ht g)
  refine le_antisymm (hm f) (not_lt.mp fun hf => ?_)
  have h1 : aeval t A * aeval t P + aeval t B * aeval t f = 1 := by
    simpa using congrArg (aeval t) hAB
  have hA : O.valuation (aeval t A * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm A) _) (by rwa [one_mul])
  have hB : O.valuation (aeval t B * aeval t f) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm B) _) (by rwa [one_mul])
  have h := O.valuation.map_add_lt hA hB
  rw [h1, map_one] at h
  exact lt_irrefl _ h

theorem valuation_aeval_eq_prime_pow (hO : TowerMatchesFrame k K t P O) (hP : Irreducible P) {f : k[X]}
    (hf : f ≠ 0) : ∃ a : ℕ, O.valuation (aeval t f) = O.valuation (aeval t P) ^ a := by
  obtain ⟨a, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf hP
  refine ⟨a, ?_⟩
  rw [map_mul, map_pow, map_mul, map_pow,
    valuation_aeval_eq_one hO ((hP.coprime_iff_not_dvd).mpr hg), mul_one]

theorem valuation_gap_on_parameter_field (hO : TowerMatchesFrame k K t P O) (hP : Irreducible P) (hAevalNe4 : aeval t P ≠ 0) {c : K}
    (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) : 1 ≤ O.valuation c ∨ O.valuation c ≤ O.valuation (aeval t P) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).mp hc
  have hs : aeval t s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval t r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  obtain ⟨a, ha⟩ := valuation_aeval_eq_prime_pow hO hP (f := r) (by rintro rfl; simp at hr)
  obtain ⟨b, hb⟩ := valuation_aeval_eq_prime_pow hO hP (f := s) (by rintro rfl; simp at hs)
  have hx1 : O.valuation (aeval t P) ≤ 1 := hO.2.2.le
  have hx0 : O.valuation (aeval t P) ≠ 0 := (Valuation.ne_zero_iff _).mpr hAevalNe4
  rw [map_div₀, ha, hb]
  rcases le_or_gt a b with hab | hab
  · left
    rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hx0)), one_mul]
    exact pow_le_pow_right_of_le_one' hx1 hab
  · right
    obtain ⟨n, hn⟩ : ∃ n, a - b = n + 1 := ⟨a - b - 1, by omega⟩
    rw [div_eq_mul_inv, ← pow_sub₀ _ hx0 hab.le, hn, pow_succ]
    exact (mul_le_mul_left (pow_le_one' hx1 n) _).trans (one_mul _).le

theorem independent_powers_of_valuation_bound (hO : TowerMatchesFrame k K t P O) (hP : Irreducible P) (hAevalNe4 : aeval t P ≠ 0)
    {π : K} (hπ : IsUniformizer K O π) (h : ∀ n : ℕ, O.valuation (aeval t P) ≤ O.valuation π ^ n) :
    LinearIndependent k⟮t⟯ fun n : ℕ => π ^ n := by
  classical
  obtain ⟨hPiMem, hPiNe26, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π hPiMem).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hValPiNeZero : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hPiNe26
  have hIndep : ∀ (c d : k⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hdNe : (d : K) ≠ 0 := by exact_mod_cast hd
    have hDivNe : ((c / d : k⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i hValPiNeZero) heq, mul_comm]
    have hValDiv : O.valuation ((c / d : k⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr hdNe) hcd
    rcases valuation_gap_on_parameter_field hO hP hAevalNe4 (SetLike.coe_mem _) hDivNe with h1 | h1
    · rw [hValDiv] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [hValDiv] at h1
      have h2 := h1.trans (h (m + 2))
      rw [pow_succ] at h2
      have h3 := mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr (pow_ne_zero (m + 1) hValPiNeZero))
      rw [mul_one] at h3
      exact absurd h2 (not_le.mpr h3)
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have hsum' : ∑ n ∈ s, (g n : K) * π ^ n = 0 := by
    simpa [Algebra.smul_def] using hsum
  rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0) (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
  obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
    (fun n => O.valuation ((g n : K) * π ^ n)) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hGJNeZero : g j ≠ 0 := (Finset.mem_filter.mp hj).2
  have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
    obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
    have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hnj : n ≠ j := by simpa using hnj
    refine lt_of_le_of_ne (hmax n hn) ?_
    rcases lt_or_gt_of_ne hnj with hl | hl
    · exact hIndep _ _ _ _ hgn hGJNeZero hl
    · exact (hIndep _ _ _ _ hGJNeZero hgn hl).symm
  rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
  exact mul_ne_zero (by exact_mod_cast hGJNeZero) (pow_ne_zero j hPiNe26) heq

theorem exists_pow_lt_prime_valuation [FiniteDimensional k⟮t⟯ K] (hO : TowerMatchesFrame k K t P O) (hP : Irreducible P)
    (hAevalNe4 : aeval t P ≠ 0) {π : K} (hπ : IsUniformizer K O π) :
    ∃ n : ℕ, ¬ O.valuation (aeval t P) ≤ O.valuation π ^ n := by
  by_contra! h
  have : Finite ℕ := (independent_powers_of_valuation_bound hO hP hAevalNe4 hπ h).finite
  exact _root_.not_finite ℕ

theorem factor_of_truncInvSymPow_eq_zero [FiniteDimensional k⟮t⟯ K] (hO : TowerMatchesFrame k K t P O) (hP : Irreducible P)
    (hAevalNe4 : aeval t P ≠ 0) {π : K} (hπ : IsUniformizer K O π) :
    ∃ (m : ℕ) (w : K), w ∈ O ∧ O.valuation w = 1 ∧ aeval t P = π ^ (m + 1) * w := by
  classical
  have hUniformizer := exists_pow_lt_prime_valuation hO hP hAevalNe4 hπ
  obtain ⟨hPiMem, hPiNe26, hiff⟩ := hπ
  obtain ⟨hk, ht, hOMax⟩ := hO
  have hle : ∀ x ∈ O, O.valuation x < 1 → O.valuation x ≤ O.valuation π := fun x hx hx1 => by
    obtain ⟨y, hy, rfl⟩ := (hiff x hx).mp hx1
    rw [map_mul]
    exact (mul_le_mul_right ((O.valuation_le_one_iff y).mpr hy) _).trans (mul_one _).le
  have hValLe := hle _ (aeval_mem hk ht P) hOMax
  have hn := Nat.find_spec hUniformizer
  have h0 : Nat.find hUniformizer ≠ 0 := fun h => hn (by rw [h, pow_zero]; exact hOMax.le)
  have h1 : Nat.find hUniformizer ≠ 1 := fun h => hn (by rw [h, pow_one]; exact hValLe)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hUniformizer = m + 2 := ⟨Nat.find hUniformizer - 2, by omega⟩
  rw [hm] at hn
  have hValAevalLe : O.valuation (aeval t P) ≤ O.valuation π ^ (m + 1) :=
    not_not.mp (Nat.find_min hUniformizer (by omega : m + 1 < Nat.find hUniformizer))
  have hPiPowNe : π ^ (m + 1) ≠ 0 := pow_ne_zero _ hPiNe26
  have hq : aeval t P = π ^ (m + 1) * (aeval t P / π ^ (m + 1)) := by field_simp
  set w := aeval t P / π ^ (m + 1)
  have hValPiNeZero : O.valuation π ^ (m + 1) ≠ 0 := by rw [← map_pow]; exact (Valuation.ne_zero_iff _).mpr hPiPowNe
  have hw1 : O.valuation w ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr hValPiNeZero)).mpr hValAevalLe
  have hWMem3 : w ∈ O := (O.valuation_le_one_iff w).mp hw1
  refine ⟨m, w, hWMem3, le_antisymm hw1 (not_lt.mp fun hlt => hn ?_), hq⟩
  rw [hq, map_mul, map_pow, pow_succ]
  exact mul_le_mul_right (hle w hWMem3 hlt) _

end UniformizerDerivativeBound

open Polynomial UniformizerDerivativeBound in
theorem establish_uniformizer_derivative_bound : UniformizerDerivativeBound := by
  intro hD k K _ _ _ _ t P O π ht hfin hP hO hπ
  set s := differentialRatio k K t π
  by_cases hs : s = 0
  · simp [hs]
  have hAevalNe4 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  obtain ⟨hSep, -⟩ := parameter_differential_ne_zero_spans (K := K) ht
  have hPiEq : KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t :=
    d_eq_directional_derivative_smul ht hSep π
  have hDPiNe : KaehlerDifferential.D k K π ≠ 0 := by
    rw [hPiEq]
    exact smul_ne_zero hs hSep
  obtain ⟨m, w, hWMem3, hw1, hqw⟩ := factor_of_truncInvSymPow_eq_zero hO hP hAevalNe4 hπ
  obtain ⟨hPiMem, hPiNe26, hiff⟩ := hπ
  have hCoordMem : differentialRatio k K π w ∈ O := hD k K t ht hfin O π hO.1 ⟨hPiMem, hPiNe26, hiff⟩ w hWMem3
  set d := differentialRatio k K π w
  have hWEq : KaehlerDifferential.D k K w = d • KaehlerDifferential.D k K π :=
    d_eq_directional_derivative_smul ht hDPiNe w
  have key : aeval t (derivative P) = π ^ m * (((m + 1 : ℕ) : K) * w + π * d) * s := by
    apply smul_left_injective K hSep
    simp only
    rw [← Derivation.map_aeval, hqw, Derivation.leibniz, Derivation.leibniz_pow, hWEq, hPiEq, Nat.add_sub_cancel]
    module
  have hValPiLt : O.valuation π < 1 := (hiff π hPiMem).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have hCastEq : ((m + 1 : ℕ) : K) = algebraMap k K ((m + 1 : ℕ) : k) := (map_natCast _ _).symm
  have hc0 : ((m + 1 : ℕ) : K) ≠ 0 := by
    rw [hCastEq]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hc1 : O.valuation ((m + 1 : ℕ) : K) = 1 := by
    refine valuation_eq_one_of_unit hc0 (by rw [hCastEq]; exact hO.1 _) ?_
    rw [hCastEq, ← map_inv₀]
    exact hO.1 _
  have hU : O.valuation (((m + 1 : ℕ) : K) * w + π * d) = 1 := by
    have hlt : O.valuation (π * d) < O.valuation (((m + 1 : ℕ) : K) * w) := by
      rw [map_mul, map_mul, hc1, hw1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right ((O.valuation_le_one_iff d).mpr hCoordMem) _)
        (by rwa [mul_one])
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hc1, hw1, one_mul]
  have hP' : O.valuation (aeval t (derivative P)) = 1 := valuation_aeval_eq_one hO hP.separable
  have hX : s * aeval t P / π * (((m + 1 : ℕ) : K) * w + π * d) = aeval t (derivative P) * w := by
    rw [key, hqw]
    field_simp
    ring
  have hValOne : O.valuation (s * aeval t P / π) = 1 := by
    have h := congrArg O.valuation hX
    rwa [map_mul, map_mul, hU, hP', hw1, mul_one, mul_one] at h
  refine ⟨(O.valuation_le_one_iff _).mp hValOne.le, ?_⟩
  rw [← inv_div]
  exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hValOne, inv_one])

end ArithmeticCore.HankelDeterminantsAndCurves
