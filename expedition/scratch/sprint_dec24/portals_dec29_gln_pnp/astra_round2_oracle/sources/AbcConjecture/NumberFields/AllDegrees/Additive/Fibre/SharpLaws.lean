import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

namespace SharpLawsOf

theorem not_dvd_norm {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ hne)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx


theorem place_bounds {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ} {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem logNorm_bounds {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ logNorm (s - (c : 𝓞 F)) ∧ logNorm (s - (c : 𝓞 F)) ≤ Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => place_bounds w h1 h2 hs
  have hpow : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← hpow]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤ (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← hpow]
    gcongr with w
    linarith [(hb w).2]
  unfold logNorm AbcNumberFields.lp
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith


theorem nrm_le {A : Host} {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) : nrm y ≤ R :=
  (mesh_iff_intLab.2 hy).within.nrm_le R.cast_nonneg A.mass.le

theorem norm_centred_le_of_isIntegerLabel {A : Host} {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) : nrm y.ctr ≤ R :=
  (Fil.norm_centered_le (L := A.M.Sub Unit) A.mass y).trans (nrm_le hy)

theorem abs_mean_le {A : Host} {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) : |y.mean| ≤ R :=
  (Fil.abs_mean_le_nrm (L := A.M.Sub Unit) A.mass y).trans (nrm_le hy)

theorem neg_sum_mul_le {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L) (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem margin_le (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), volumeMargin F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K), volumeMargin F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * mg (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with hldef
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have hmg : 0 ≤ mg (4 * K + 1) := by
    unfold mg
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), volumeMargin F (j + 2) 1 + volumeMargin F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * mg (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hjK : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := margin_mono₂ (show j + 2 ≤ 4 * K + 1 by omega)
    have m2 := margin_mono₂ (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold volumeMargin sharpLoss
    push_cast
    rw [← hldef]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left hjK (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have a4 := mul_le_mul_of_nonneg_left hjK (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem mul_mulLogTwoMul_le_twenty_mul_sq_mul_log (K : ℕ) : (K : ℝ) * mg (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : mg (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [mg, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem isCoprime_sub {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ} (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (hcH : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have cop : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hcH; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (cop.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem bar_bot (A : Host) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] : A.B.bar ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (PlaceTorsion.eq_of_pure PlaceTorsion.pure_bot (A.B.bar_pure ℓ ⊥).1 bot_le
    (by rw [(A.B.bar_pure ℓ ⊥).2, PlaceTorsion.rk_bot, FiniteLengthSystem.length_bot₂])).symm

end SharpLawsOf

open SharpLawsOf in
theorem sharpLawsOf : SharpLawsOf := by
  intro hSum hSec hDiv hEv hShape hTor hRed A hA
  refine ⟨fun C s Q hs hQ => ⟨(hShape A C s Q hs hQ).1, (hShape A C s Q hs hQ).2.1⟩, ?_, fun C => hRed A C⟩
  intro k R H N z C q m R' s y hy hyR hHq hN hcop hhouse
  set Q : ℕ := (q : ℕ) ^ m with hQdef
  set n := (A.pl q).nu y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQc : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [hQdef]
  have hn0 : (A.pl q).vol n = 0 := ((A.pl q).nu_ray_laws y y).2.1
  have hst : A.B.IsStable q n := hA.1.nu q y hy
  have hh0 := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.O) * (Q : A.O) : A.O) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hQr] at h1
    rw [← hQc] at hhouse
    nlinarith
  have hcopQ : IsCoprime s (Q : A.O) := by simpa [hQdef] using hcop
  have hhQ : house (s : A.F) ≤ Q := by rw [hQc]; linarith
  have hword : ∀ e, A.B.toLeveledPartitionPartyModel.Word (C.E.Gam e) := fun e => (C.E.word_hFam (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, lab, mean, steps, lgsum⟩ := hShape A C s Q hs hQ
  obtain ⟨𝔓, x, h𝔓, hx, tor⟩ := hTor A C s Q hA hs hQ hcopQ
  have hq𝔓 : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, hv⟩ := h𝔓 q hq
    have hu : s - (N v : A.O) * (Q : A.O) ≠ 0 := sub_ne_zero.2 (hs v)
    refine not_dvd_norm q.2 hu ?_ hv
    exact isCoprime_sub q.2 hHq (hN v) (C.le v) hcop hhouse
  have hsum := hSum A q n (fibAt C s Q) (k * R) hn0 fin lab
  have hsec := hSec A C.E q n hn0
  have ev := fun j => hEv A q n s Q j (C.E.Gam (j + 1)) 𝔓 hA hst hQ hcopQ hhQ (hword _) hq𝔓
  have dv := fun j => hDiv A q n s Q j (C.E.Gam j) hA hst hQ hcopQ hhQ (hword _)
  have step : ∀ j : ℕ, -twistedDegree A q n ((fibAt C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      twistedDegree A q n (C.E.Gam j) - twistedDegree A q n (C.E.Gam (j + 1)) -
      Real.log Q * (FiniteLengthSystem.lg (C.E.Gam j) - j * FiniteLengthSystem.lg ((fibAt C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.tauOver ℓ (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) (C.E.Gam (j + 1))).toReal +
      (volumeMargin A.F (j + 2) 1 + volumeMargin A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := dv j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at A1
  have tele : ∑ j ∈ Finset.range (2 * (k * R)), twistedDegree A q n (C.E.Gam j) -
      ∑ j ∈ Finset.range (2 * (k * R)), twistedDegree A q n (C.E.Gam (j + 1)) =
      twistedDegree A q n (C.E.Gam 0) - twistedDegree A q n (C.E.Gam (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at lgsum
  rw [← hsum, tele, lgsum] at A1
  have hRR : C.E.RR = k * R := by simp [HarderNarasimhan.Data.RR, C.range]
  rw [hRR, C.H_eq] at hsec
  simp only [C.lab, Finset.sum_neg_distrib] at hsec
  have gam0 : twistedDegree A q n (C.E.Gam 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (hword 0)
    have b0 : A.B.bAt q (C.E.Gam 0) n = 0 := by
      rw [PP.Sub.eq_of_isEmpty (C.E.Gam 0) ⊥, ArithOver.bAt, bar_bot, Closed.bSub_bot n.pt.2]
    unfold twistedDegree
    rw [b0, mul_zero, add_zero]
    exact d0
  have marg := margin_le A.F (k * R)
  have mgk := mul_mulLogTwoMul_le_twenty_mul_sq_mul_log (k * R)
  set f := fibAt C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with hLdef
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at hsec marg mgk
  have hzlab : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab, C.range] at this
  have hmf := abs_mean_le lab
  have hnf := norm_centred_le_of_isIntegerLabel lab
  rw [hK] at hmf hnf
  have hL0 : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hdel : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have hNv : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have hNH : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have l2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hQr]
      exact le_mul_of_one_le_left hQr.le hNv
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hQr]
      exact mul_le_mul_of_nonneg_right hNH hQr.le
    obtain ⟨lo, hi⟩ := logNorm_bounds (s := s) hQ h1 h2 (by rw [hQc]; exact hhouse)
    have cast : s - ((N v * Q : ℤ) : A.O) = s - (N v : A.O) * (Q : A.O) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, x2⟩ := hx v
    have := mul_nonneg hk0 hL0
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.mean) * (R - (z v).mean) - nrm f.ctr * nrm (z v).ctr| ≤ 5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.mean| ≤ 2 * (k * R) := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).mean| ≤ 2 * R := (abs_sub _ _).trans (by rw [abs_of_nonneg hR0]; linarith [abs_mean_le (hzlab v)])
    have a3 := norm_centred_le_of_isIntegerLabel (hzlab v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hnf a3 (nrm_nonneg _) (by positivity)
    have p3 := mul_nonneg (nrm_nonneg f.ctr) (nrm_nonneg (z v).ctr)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg p3]
    linarith
  have key := neg_sum_mul_le t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.mean) * (R - (z v).mean) - nrm f.ctr * nrm (z v).ctr) hdel hM
  have sumM : ∑ v, ((k * R + f.mean) * (R - (z v).mean) - nrm f.ctr * nrm (z v).ctr) =
      (k * R + f.mean) * (k * R - f.mean) - nrm f.ctr * ∑ v, nrm (z v).ctr := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [sumM] at key
  have hnrm := Fil.norm_centered_sq (L := A.M.Sub Unit) A.mass f
  have alg : -t * (nrm f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.mean) * (k * R - f.mean) -
      nrm f.ctr * ∑ v, nrm (z v).ctr) = t * (nrm f.ctr * (∑ v, nrm (z v).ctr - nrm f.ctr)) := by
    rw [show nrm f ^ 2 = nrm f.ctr ^ 2 + f.mean ^ 2 by linarith]
    ring
  have hlogQ : t = m * Real.log (q : ℕ) := by rw [ht, hQc, Real.log_pow]
  have hk2 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 hk2) (mul_nonneg (sq_nonneg (R : ℝ)) hL0)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) = 5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have hlog2K : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) hL0
      rw [this]
      linarith
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, hk1⟩)).trans (C.le ⟨0, hk1⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k * R) := by
        rw [hLdef, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hk2 (mul_nonneg (sq_nonneg (R : ℝ)) hL0)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k : ℝ) * R))
      linarith
  have herr : 0 ≤ twistedFiberError 2000 k R H := by unfold twistedFiberError; positivity
  have herrk : twistedFiberError 2000 k R H ≤ (k + 1) * twistedFiberError 2000 k R H := le_mul_of_one_le_left herr (by linarith)
  have hcube : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * degreeLoss A.F := by unfold degreeLoss; positivity
  have errE : twistedFiberError 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold twistedFiberError; ring
  have dlE : ((k : ℝ) * R) ^ 2 * degreeLoss A.F = 100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold degreeLoss; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at mgk
  rw [← hlogQ]
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
