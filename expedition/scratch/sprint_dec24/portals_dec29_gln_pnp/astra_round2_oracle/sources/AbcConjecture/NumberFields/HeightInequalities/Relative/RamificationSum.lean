import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols

noncomputable section
namespace AbcNumberFields.Relative
open NumberField Module AbcNumberFields.DegreeFree

namespace RamificationSum

variable {F : Type} [Field F] [NumberField F]

theorem apply_le_apply_iff (P : FinitePlace F) (x y : F) :
    P x ≤ P y ↔ P.maximalIdeal.valuation F x ≤ P.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq P x, ← FinitePlace.norm_embedding_eq P y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P.maximalIdeal)).le_iff_le

theorem apply_lt_apply_iff (P : FinitePlace F) (x y : F) :
    P x < P y ↔ P.maximalIdeal.valuation F x < P.maximalIdeal.valuation F y := by
  simpa only [not_le] using (apply_le_apply_iff P y x).not

theorem valuation_eq_exp (P : FinitePlace F) {x : F} {n : ℤ} (hx : x ≠ 0) (h : order P x = n) :
    P.maximalIdeal.valuation F x = WithZero.exp (-n) := by
  have hv : P.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [← WithZero.exp_log hv, ← h, order, neg_neg]

theorem order_zero (P : FinitePlace F) : order P (0 : F) = 0 := by
  simp [order]

variable {k : Type} [Field k] [NumberField k] [Algebra k F]

theorem apply_lt_one {w : FinitePlace k} {π : k} (hπ : order w π = 1) : w π < 1 := by
  have h0 : π ≠ 0 := by rintro rfl; simp [order_zero] at hπ
  rw [← map_one w, apply_lt_apply_iff, valuation_eq_exp w h0 hπ, map_one, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num

theorem apply_intCast_le {w : FinitePlace k} {π : k} (hπ : order w π = 1) (n : ℤ)
    (hn : w (n : k) < 1) : w (n : k) ≤ w π := by
  have h0 : π ≠ 0 := by rintro rfl; simp [order_zero] at hπ
  have hcast : ((n : 𝓞 k) : k) = (n : k) := by simp
  rw [apply_le_apply_iff, valuation_eq_exp w h0 hπ, ← hcast,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), ← map_one
      (w.maximalIdeal.valuation k), ← apply_lt_apply_iff, map_one]
    simpa using hn
  have := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd w.maximalIdeal (n : 𝓞 k) 1).mpr
    (by rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hmem)
  simpa using this

theorem pos_and_pow_dvd_differentIdeal {P : FinitePlace F} {w : FinitePlace k} {π : k} {e : ℤ}
    (hP : LiesOver P w) (hπ : order w π = 1) (he : order P (algebraMap k F π) = e) :
    0 < e ∧ P.maximalIdeal.asIdeal ^ (e.toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  obtain ⟨m, hm, hPw⟩ := hP
  have h0 : π ≠ 0 := by rintro rfl; simp [order_zero] at hπ
  have h0' : algebraMap k F π ≠ 0 := (map_ne_zero _).mpr h0
  have hvP := valuation_eq_exp P h0' he
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hPw]; exact pow_lt_one₀ (apply_nonneg w π) (apply_lt_one hπ) hm.ne'
  have hepos : 0 < e := by
    rw [← map_one P, apply_lt_apply_iff, hvP, map_one, ← WithZero.exp_zero,
      WithZero.exp_lt_exp] at hlt
    omega
  refine ⟨hepos, ?_⟩
  have hmax : (P.maximalIdeal.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ _
  have hdvd : P.maximalIdeal.asIdeal ^ e.toNat ∣
      (P.maximalIdeal.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 F)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    intro n hn
    rw [Ideal.under, Ideal.mem_comap] at hn
    rw [Ideal.mem_comap]
    simp only [algebraMap_int_eq, eq_intCast] at hn ⊢
    have hnF : P (n : F) < 1 := by
      have := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)
        P.maximalIdeal (n : 𝓞 F)).mpr hn
      rw [← map_one P, apply_lt_apply_iff, map_one]
      simpa using this
    have hkF : P (n : F) = w (n : k) ^ m := by
      rw [← hPw, map_intCast (algebraMap k F)]
    have hwn : w (n : k) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      exact absurd (hkF ▸ hnF) (not_lt.mpr (one_le_pow₀ hc))
    have hle : P (n : F) ≤ P (algebraMap k F π) := by
      rw [hkF, hPw]
      exact pow_le_pow_left₀ (apply_nonneg w _) (apply_intCast_le hπ n hwn) m
    rw [apply_le_apply_iff, hvP] at hle
    have hcast : ((n : 𝓞 F) : F) = (n : F) := by simp
    rw [← hcast, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hle' : P.maximalIdeal.intValuation (n : 𝓞 F) ≤ WithZero.exp (-(e.toNat : ℤ)) := by
      rwa [Int.toNat_of_nonneg hepos.le]
    exact Ideal.dvd_span_singleton.mp
      ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd _ _ _).mp hle')
  exact pow_sub_one_dvd_differentIdeal ℤ P.maximalIdeal.asIdeal e.toNat
    (Ideal.under_ne_bot ℤ P.maximalIdeal.ne_bot) hdvd

theorem isCoprime_pow {P Q : FinitePlace F} (h : P ≠ Q) (a b : ℕ) :
    IsCoprime (P.maximalIdeal.asIdeal ^ a) (Q.maximalIdeal.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne P.maximalIdeal.isMaximal
    Q.maximalIdeal.isMaximal fun h' => h (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext h')))).pow

theorem sum_mul_log_absNorm_le (s : Finset (FinitePlace F)) (a : FinitePlace F → ℕ)
    (hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ a P) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
      Real.log |(discr F : ℝ)| := by
  have hpos : ∀ P : FinitePlace F, 0 < Ideal.absNorm P.maximalIdeal.asIdeal := fun P =>
    Nat.pos_of_ne_zero fun h => P.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  calc ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
      = Real.log ((∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · exact Finset.sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
        · exact fun P _ => by exact_mod_cast (pow_pos (hpos P) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) :=
        Real.log_le_log (by exact_mod_cast Finset.prod_pos fun P _ => pow_pos (hpos P) _)
          (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

end RamificationSum

open RamificationSum in
theorem ramificationSum : RamificationSum := by
  intro k F _ _ _ _ _ s e h
  have key : ∀ P ∈ s,
      0 < e P ∧ P.maximalIdeal.asIdeal ^ ((e P).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro P hP
    obtain ⟨w, π, hPw, hπ, he⟩ := h P hP
    exact pos_and_pow_dvd_differentIdeal hPw hπ he
  have hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ ((e P).toNat - 1)) ∣ differentIdeal ℤ (𝓞 F) :=
    Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => isCoprime_pow hPQ _ _) fun P hP => (key P hP).2
  have hsum := sum_mul_log_absNorm_le s (fun P => (e P).toNat - 1) hdvd
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logRootDisc, mul_div_cancel₀ _ hd]
  refine (Finset.sum_congr rfl fun P hP => ?_).trans_le hsum
  have h1 : 1 ≤ (e P).toNat := by have := (key P hP).1; omega
  rw [Nat.cast_sub h1, Nat.cast_one]
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg (key P hP).1.le).symm

end AbcNumberFields.Relative
