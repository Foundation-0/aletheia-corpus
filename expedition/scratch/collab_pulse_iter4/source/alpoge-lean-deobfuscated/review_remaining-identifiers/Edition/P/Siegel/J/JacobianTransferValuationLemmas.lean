/- Reading edition
Collects tools for the Jacobian transfer step including covering characteristic sets,
discrete valuations on number fields, Galois fixing of roots of unity, and exponential
identities for roots of unity.
-/

import P.Siegel.P.PolynomialBoundedFunctionsAndValuations
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex NumberField IsDedekindDomain
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem stepIndex (g M : ℕ) : ∃ (m : ℕ) (I : BoundedIndexData g M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : LayeredIndex g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (LayeredIndex g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 hSix h7 hEight i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]

theorem log_sum_le_sum_bounds {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (B : ι → ℝ) (𝒬 : Finset ℕ) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (hB : ∀ i (s : Finset ℕ), (∀ p ∈ s, R i p) → ∑ p ∈ s, Real.log p ≤ B i) :
    ∑ p ∈ 𝒬, Real.log p ≤ ∑ i, B i := by
  classical
  calc _ ≤ ∑ p ∈ 𝒬, ∑ i, if R i p then Real.log p else 0 := Finset.sum_le_sum fun p hp => by
        obtain ⟨i, hi⟩ := h p hp
        refine le_trans (by rw [if_pos hi]) (Finset.single_le_sum (f := fun i => if R i p then Real.log p else 0)
          (fun j _ => ?_) (Finset.mem_univ i))
        split_ifs
        exacts [Real.log_natCast_nonneg p, le_rfl]
    _ = ∑ i, ∑ p ∈ 𝒬.filter (R i), Real.log p := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hB i _ fun p hp => (Finset.mem_filter.1 hp).2

theorem exists_char_set_of_cover {g M : ℕ} (M0 : 0 < M) (W : LayeredIndex g M → Prop) (h : ∀ b : AuxVar2 g, ∃ c, SchemeClass b c ∧ W c) :
    ∃ T, IsCharacteristicCover T ∧ ∀ c ∈ T, W c := by
  classical
  choose f hf1 hf2 using h
  have inj : Function.Injective fun m : SymplecticIndex g → Fin 2 => f (basisThreePointLimit m) := by
    intro m m' e
    funext i
    have a := hf1 (basisThreePointLimit m) i
    have b := hf1 (basisThreePointLimit m') i
    have e' : f (basisThreePointLimit m) = f (basisThreePointLimit m') := e
    rw [e'] at a
    have c : (M : ℤ) * 2 ∣ M * (basisThreePointLimit m i - basisThreePointLimit m' i) := by
      have := dvd_sub b a
      convert this using 1 <;> ring
    have d := Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 M0.ne') c
    unfold basisThreePointLimit at d
    have := (m i).2
    have := (m' i).2
    apply Fin.ext
    omega
  refine ⟨Finset.univ.image fun m : SymplecticIndex g → Fin 2 => f (basisThreePointLimit m), ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    simp [pow_add, ← mul_pow]
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    have b := hf1 (basisThreePointLimit fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have e : basisThreePointLimit (fun i => ⟨(a i % 2).toNat, by omega⟩) i = a i - 2 * (a i / 2) := by
      show (((a i % 2).toNat : ℕ) : ℤ) = _
      omega
    rw [e] at b
    have := dvd_sub b (Dvd.intro (a i / 2) rfl)
    convert this using 1
    ring
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf2 _

theorem exists_heightOneSpectrum {k : Type} [Field k] [NumberField k] (w : ValuationSubring k) {x : k} (x0 : x ≠ 0)
    (hx : w.valuation x < 1) : ∃ v : HeightOneSpectrum (𝓞 k), w = (v.valuation k).valuationSubring := by
  have hint : ∀ a : 𝓞 k, algebraMap (𝓞 k) k a ∈ w := fun a =>
    (FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral (algebraMap ℤ k)).1 a.isIntegral_coe w fun n => intCast_mem w n
  let φ : 𝓞 k →+* w := (algebraMap (𝓞 k) k).codRestrict w hint
  have mem : ∀ a : 𝓞 k, a ∈ (IsLocalRing.maximalIdeal w).comap φ ↔ w.valuation (algebraMap (𝓞 k) k a) < 1 :=
    fun a => by rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]; rfl
  have ne : (IsLocalRing.maximalIdeal w).comap φ ≠ ⊥ := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) x
    have hbNeZero : algebraMap (𝓞 k) k b ≠ 0 := fun e => x0 (by rw [e, div_zero])
    intro e
    have : a ∈ (IsLocalRing.maximalIdeal w).comap φ := by
      rw [mem, ← div_mul_cancel₀ (algebraMap (𝓞 k) k a) hbNeZero, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (hint b))) hx
    rw [e, Ideal.mem_bot] at this
    exact x0 (by rw [this, map_zero, zero_div])
  refine ⟨⟨_, Ideal.comap_isPrime φ _, ne⟩, ?_⟩
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine (ValuationSubring.eq_of_le_of_ne_top _ ?_ ?_).symm
  · rintro y ⟨a, s, hs, rfl⟩
    refine mul_mem (hint a) ((w.valuation_le_one_iff _).1 ?_)
    have : w.valuation (algebraMap (𝓞 k) k s) = 1 :=
      le_antisymm ((w.valuation_le_one_iff _).2 (hint s)) (not_lt.1 fun h => hs ((mem s).2 h))
    rw [map_inv₀, this, inv_one]
  · rintro rfl
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hx
    exact hx.elim x0 fun h => h (ValuationSubring.mem_top _)

theorem exists_uniformizer8 {k : Type} [Field k] [NumberField k] (w : ValuationSubring k) {x : k} (x0 : x ≠ 0)
    (hx : w.valuation x < 1) : ∃ π : k, π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ y ∈ w, y ≠ 0 → ∃ a : ℕ, w.valuation y = w.valuation π ^ a := by
  obtain ⟨v, rfl⟩ := exists_heightOneSpectrum w x0 hx
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have eq := Valuation.isEquiv_valuation_valuationSubring (v.valuation k)
  have hPiLtOne : (v.valuation k).valuationSubring.valuation π < 1 := by
    rw [← eq.lt_one_iff_lt_one, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have key : ∀ y ∈ (v.valuation k).valuationSubring, y ≠ 0 → ∃ a : ℕ,
      (v.valuation k).valuationSubring.valuation y = (v.valuation k).valuationSubring.valuation π ^ a := by
    intro y hy hyNeZero
    have h0 : v.valuation k y ≠ 0 := (map_ne_zero _).2 hyNeZero
    have h1 : WithZero.log (v.valuation k y) ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]; exact hy
    have e : v.valuation k y = v.valuation k (π ^ (-WithZero.log (v.valuation k y)).toNat) := by
      rw [map_pow, hπ, ← WithZero.exp_nsmul]
      conv_lhs => rw [← WithZero.exp_log h0]
      congr 1
      simp only [nsmul_eq_mul]
      omega
    refine ⟨(-WithZero.log (v.valuation k y)).toNat, ?_⟩
    rw [← map_pow]
    exact le_antisymm ((eq _ _).1 e.le) ((eq _ _).1 e.ge)
  refine ⟨π, by rintro rfl; exact WithZero.exp_ne_zero (by rw [← hπ, map_zero]), hPiLtOne, fun y hy => ?_, key⟩
  rcases eq_or_ne y 0 with rfl | hyNeZero
  · simp
  obtain ⟨a, ha⟩ := key y ((ValuationSubring.valuation_le_one_iff _ _).1 hy.le) hyNeZero
  rw [ha] at hy ⊢
  exact pow_le_of_le_one zero_le hPiLtOne.le (by rintro rfl; simp at hy)

theorem compatible_of_admissible {g : ℕ} {𝔥 : Lie g} {τ : CoordinateFamily g} (h : IsAdmissibleExtension 𝔥 τ) : TorsionMatrixCompatibility 𝔥 τ := by
  refine ⟨h.1, h.2.1, fun A hA => ?_⟩
  have := h.2.2
  generalize hcLe2 τ = Y at this
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    refine Submodule.subset_span ⟨⁅B, A⁆, 𝔥.lie_mem hB hA, ?_⟩
    exact (map_sub (Rat.castHom ℝ).mapMatrix (B * A) (A * B)).trans (by rw [map_mul, map_mul]; rfl)
  | zero => simp
  | add x y _ _ hx hy => have := add_mem hx hy; convert this using 1; noncomm_ring
  | smul a x _ hx => have := Submodule.smul_mem _ a hx; convert this using 1; simp [smul_sub]

theorem val_eval2_eq_zero {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ} (n0 : n ≠ 0) {a : F} (ha : a ^ n = 1) :
    O.valuation a = 1 := by
  have := congrArg O.valuation ha
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le n0).1 this

theorem galois_fixes_unit_roots {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1) {a : ℂ}
    (ha : a ^ n = 1) : σ a = a := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va := val_eval2_eq_zero O n0 ha
  have a0 : a ≠ 0 := by rintro rfl; simp at va
  have h1 := h a (IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (by rw [ha]; exact isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 va.le)
  by_contra hNonzero
  obtain ⟨η, hη⟩ : ∃ η, η = σ a / a := ⟨_, rfl⟩
  have hEtaNeOne : η ≠ 1 := fun e => hNonzero (by rwa [hη, div_eq_one_iff_eq a0] at e)
  have hEtaPow : η ^ n = 1 := by rw [hη, div_pow, ← map_pow, ha, map_one, div_one]
  have hValLt := val_eval2_eq_zero O n0 hEtaPow
  have v1 : O.valuation (η - 1) < 1 := by
    have : η - 1 = (σ a - a) / a := by rw [hη]; field_simp
    rw [this, map_div₀, va, div_one]; exact h1
  have hValPowLt : ∀ i : ℕ, O.valuation (η ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      refine O.valuation.map_add_lt ?_ v1
      rw [map_mul, hValLt, one_mul]; exact ih
  have s0 : ∑ i ∈ Finset.range n, η ^ i = 0 := by
    have := mul_geom_sum η n
    rw [hEtaPow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hEtaNeOne)
  have h2 := O.valuation.map_sum_lt (s := Finset.range n) (f := fun i => η ^ i - 1) one_ne_zero fun i _ => hValPowLt i
  rw [Finset.sum_sub_distrib, s0] at h2
  simp [hn] at h2

theorem ex_pow_eq_ex_mul (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring

theorem root_of_unity_pow {M : ℕ} (M0 : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 ∧ ex (1 / (8 * M ^ 2)) ^ 4 = seq2 M := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  constructor
  · rw [ex_pow_eq_ex_mul, ex]; convert Complex.exp_two_pi_mul_I using 2; push_cast; field_simp
  · rw [ex_pow_eq_ex_mul, seq2]; congr 1; push_cast; field_simp; norm_num

theorem small_or_prime_log_sum_bound (hC : SchemeClassFromZeroBound) (hH : boundedFieldExtensionStatement) (g M m : ℕ) (lv : logT g M) : ∃ c : ℕ, ∀ (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M)
    (τ τ' : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (v' : ℕ → TensorMatrix g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → FieldInequalityAt I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → relMatrix l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O t) →
    Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, hC⟩ := hC g M m lv
  obtain ⟨c', hc⟩ := ((((((encodedChartWitness.const (m * (4 ^ g + 4))).mul ((encodedChartWitness.id2.pow 2).mul encodedChartWitness.id2)).add (encodedChartWitness.id2.pow 2)).add encodedChartWitness.id2).add
    (encodedChartWitness.const (M + 2 * g))).pow c).add ((encodedChartWitness.const (m * 2)).mul (encodedChartWitness.id2.pow 2))
  refine ⟨c', fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz hIntegral hpr hProj hk hN hy hQ => ?_⟩
  have hc := hc P hProj
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (isTagged_map_mono (RingHom.id k) his PQ) hz hIntegral hpr (hProj.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, hwPos, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, hwPos, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (small_mono27 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have hOneLeQ : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left hOneLeQ n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
