import PCurvature.KatzTheorems.Kronecker.VanishingSequences
import GaussianModel.Foundations.Zeros.RiemannZeta.Mertens

namespace PCurvatureTheory.Katz.Kronecker
open Filter Finset Real
variable {K ι : Type*} [Field K] {x : K}

theorem isIntegral_of_mem (h : ∀ v : ValuationSubring K, x ∈ v) : IsIntegral ℤ x := by
  by_contra hx
  have : IsIntegrallyClosedIn (integralClosure ℤ K).toSubring K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ K) K)
  obtain ⟨v, -, hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring) hx
  exact hv (h v)

theorem collisions (s : Finset ι) {p : ℕ} [NeZero p] (g : ι → ZMod p) :
    (#s ^ 2 / p - #s : ℝ) ≤ #{a ∈ s.offDiag | g a.1 = g a.2} := by
  classical
  have h1 : #{a ∈ s ×ˢ s | g a.1 = g a.2} = #s + #{a ∈ s.offDiag | g a.1 = g a.2} := by
    rw [← diag_union_offDiag, filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_diag_offDiag s)),
      filter_true_of_mem (by simp +contextual), diag_card]
  have h2 : #{a ∈ s ×ˢ s | g a.1 = g a.2} = ∑ r, #{a ∈ s | g a = r} ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun a => g a.1) (t := univ) (by simp)]
    refine sum_congr rfl fun r _ => ?_
    rw [sq, ← card_product]; congr 1; ext a; simp only [mem_filter, mem_product]; grind
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun r => #{a ∈ s | g a = r})
  rw [← h2, h1, ← card_eq_sum_card_fiberwise (by simp), card_univ, ZMod.card] at this
  rw [sub_le_iff_le_add', div_le_iff₀' (mod_cast NeZero.pos p)]
  exact_mod_cast this

def Near (v : ValuationSubring K) (x : K) : Prop := ∃ r : ℤ, v.valuation (r - x) ≤ v.valuation (char v)

theorem valuation_disc (s : Finset ι) {z : ι → K} {v : ValuationSubring K} [NeZero (char v)] (hz : ∀ i, z i ∈ v)
    (h : ∀ i, Near v (z i)) :
    v.valuation (∏ a ∈ s.offDiag, (z a.1 - z a.2)) ≤ v.valuation (char v) ^ ⌈(#s ^ 2 / char v - #s : ℝ)⌉₊ := by
  choose r hr using h
  refine le_trans ?_ (pow_le_pow_right_of_le_one' ((v.valuation_le_one_iff _).2 (natCast_mem v _))
    (Nat.ceil_le.2 (collisions s fun i => (r i : ZMod (char v)))))
  rw [map_prod, ← prod_const, prod_filter]
  gcongr with a
  · simp
  split_ifs with e
  · obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have hm := congrArg (Int.cast (R := K)) hm
    push_cast at hm
    rw [show z a.1 - z a.2 = r a.2 - z a.2 - (r a.1 - z a.1) - char v * m by linear_combination -hm]
    refine v.valuation.map_sub_le (v.valuation.map_sub_le (hr _) (hr _)) ?_
    rw [map_mul]
    exact mul_le_of_le_one_right' ((v.valuation_le_one_iff _).2 (intCast_mem v m))
  · exact (v.valuation_le_one_iff _).2 (sub_mem (hz _) (hz _))

theorem spread {F : Type*} [Field F] [NumberField F] [Algebra F K] (s : Finset ι) {z : ι → F} (hi : z.Injective)
    (hz : ∀ i, IsIntegral ℤ (z i)) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (h : ∀ v, char v ∈ S → ∀ i, Near v (algebraMap F K (z i))) {R : ℝ} (h1 : 1 ≤ R)
    (hR : ∀ φ : F →+* ℂ, ∀ i ∈ s, ∀ j ∈ s, ‖φ (z i - z j)‖ ≤ R) :
    ∑ p ∈ S, (#s ^ 2 / p - #s : ℝ) * log p ≤ #s ^ 2 * log R := by
  set V := ∏ a ∈ s.offDiag, (z a.1 - z a.2)
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ p ∈ S, p ^ ⌈(#s ^ 2 / p - #s : ℝ)⌉₊ := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ prod_pos fun p hp => pow_pos (hS p hp).pos _
  have V0 : V ≠ 0 := prod_ne_zero_iff.2 fun a ha => sub_ne_zero.2 (hi.ne (mem_offDiag.1 ha).2.2)
  have int : IsIntegral ℤ (V / D) := by
    refine .tower_bot_of_field (B := K) (isIntegral_of_mem fun v => ?_)
    have m i : algebraMap F K (z i) ∈ v := mem_of_isIntegral (hz i).algebraMap v
    have u (p) (hp : p ∈ S) (n : p ≠ char v) (k : ℕ) : v.valuation (p ^ k : ℕ) = 1 := by
      rw [Nat.cast_pow, map_pow, natCast_eq_one, one_pow]
      rw [Nat.dvd_prime (hS p hp)]; exact not_or.2 ⟨CharP.ringChar_ne_one, n.symm⟩
    rw [← v.valuation_le_one_iff, map_div₀, map_div₀, map_natCast]
    refine div_le_one_of_le₀ ?_ zero_le
    rw [hD, Nat.cast_prod, map_prod v.valuation, map_prod]
    simp only [map_sub]
    by_cases c : char v ∈ S
    · have : NeZero (char v) := ⟨(hS _ c).ne_zero⟩
      rw [prod_eq_single_of_mem _ c fun p hp n => u p hp n _, Nat.cast_pow, map_pow]
      exact valuation_disc s m (h v c)
    · rw [prod_eq_one fun p hp => u p hp (by grind) _, v.valuation_le_one_iff]
      exact prod_mem fun a _ => sub_mem (m _) (m _)
  obtain ⟨φ, hφ⟩ := NumberField.exists_conjugate_one_le_norm (K := F) (α := ⟨_, int⟩)
    fun e => div_ne_zero V0 (Nat.cast_ne_zero.2 D0.ne') (congrArg Subtype.val e)
  have le : (D : ℝ) ≤ R ^ #s ^ 2 := calc
    _ ≤ ‖φ V‖ := (one_le_div (by positivity)).1 (by change 1 ≤ ‖φ (V / D)‖ at hφ; simpa using hφ)
    _ ≤ ∏ a ∈ s.offDiag, R := by
      rw [map_prod, norm_prod]; gcongr with a ha
      exact hR φ _ (mem_offDiag.1 ha).1 _ (mem_offDiag.1 ha).2.1
    _ ≤ _ := by rw [prod_const, offDiag_card, sq]; exact pow_le_pow_right₀ h1 (Nat.sub_le _ _)
  refine le_trans ?_ ((log_le_log (by positivity) le).trans_eq (by simp))
  rw [hD, Nat.cast_prod, log_prod fun p hp => by have := (hS p hp).pos; positivity]
  gcongr with p
  rw [Nat.cast_pow, log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_natCast_nonneg p)

theorem prime_sum (b : ℕ) : ∃ C, ∀ N : ℕ, 0 < N →
    (N : ℝ) ^ 2 * (log N - C) ≤ ∑ p ∈ {p ∈ Ioc 0 N | p.Prime} \ range b, (N ^ 2 / p - N : ℝ) * log p := by
  obtain ⟨C, hC⟩ := GaussianFoundations.Zeros.mertens_primes
  refine ⟨C + ∑ p ∈ range b, log p / p + log 4, fun N hN => ?_⟩
  have h1 := (abs_le.1 (hC N (mod_cast hN))).1
  have h2 := Chebyshev.theta_le_log4_mul_x N.cast_nonneg
  rw [Chebyshev.theta] at h2
  rw [Nat.floor_natCast] at h1 h2
  generalize {p ∈ Ioc 0 N | p.Prime} = S at *
  rw [← sum_inter_add_sum_sdiff S (range b)] at h1
  have h3 : ∑ p ∈ S ∩ range b, log p / p ≤ ∑ p ∈ range b, log p / p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
  have h4 : ∑ p ∈ S \ range b, log p ≤ ∑ p ∈ S, log p := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
  simp only [sub_mul, div_mul_eq_mul_div, mul_div_assoc, sum_sub_distrib, ← mul_sum]
  linear_combination (N : ℝ) ^ 2 * (h1 + h3) + (N : ℝ) * (h2 + h4)

theorem rat_of_integral {F : Type*} [Field F] [NumberField F] [Algebra F K] [CharZero K] {x : F} (hx : IsIntegral ℤ x)
    (h : Fixed (algebraMap F K x)) : ∃ q : ℚ, x = q := by
  by_contra! irr
  have hi : IsIntegral ℤ (algebraMap F K x) := hx.algebraMap
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.1 (h.near hi))
  obtain ⟨C, hC⟩ := prime_sum b
  obtain ⟨B, B0, hB⟩ : ∃ B ≥ 0, ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B := ⟨_, NumberField.house_nonneg x, NumberField.norm_embedding_le_house x⟩
  obtain ⟨m, m1, hm⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (C + log (2 * (B + 1))))).exists
  let z (a : ℕ × ℕ) : F := a.1 * x + a.2
  have inj : z.Injective := by
    rintro ⟨i, j⟩ ⟨k, l⟩ e
    obtain rfl | n := eq_or_ne i k
    · simpa [z] using e
    refine (irr ((l - j) / (i - k)) ?_).elim
    push_cast
    exact eq_div_of_mul_eq (sub_ne_zero.2 (mod_cast n)) (by simp only [z] at e; linear_combination e)
  have le (φ : F →+* ℂ) (a) (ha : a ∈ range m ×ˢ range m) : ‖φ (z a)‖ ≤ m * B + m := by
    simp only [mem_product, mem_range] at ha
    simp only [z, map_add, map_mul, map_natCast]
    grw [norm_add_le, norm_mul, hB, Complex.norm_natCast, Complex.norm_natCast, ha.1.le, ha.2.le]
  have := spread (K := K) (range m ×ˢ range m) inj
    (fun a => ((isIntegral_natCast _).mul hx).add (isIntegral_natCast _))
    (S := {p ∈ Ioc 0 (m * m) | p.Prime} \ range b) (by simp +contextual) (R := 2 * (B + 1) * m) ?_
    (one_le_mul_of_one_le_of_one_le (by linarith) (mod_cast m1))
    fun φ i hi j hj => by grw [map_sub, norm_sub_le, le φ i hi, le φ j hj]; linarith
  · rw [card_product, card_range] at this
    have := le_of_mul_le_mul_left ((hC _ (by positivity)).trans this) (by positivity)
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at this
    simp only [Function.comp] at hm
    linarith
  · intro v hv a
    obtain ⟨r, hr⟩ := hb _ (by simpa using (mem_sdiff.1 hv).2) v rfl
    refine ⟨a.1 * r + a.2, le_trans ?_ hr⟩
    simpa [z, ← mul_sub] using mul_le_of_le_one_left' (a := v.valuation (r - algebraMap F K x)) ((v.valuation_le_one_iff _).2 (natCast_mem v a.1))

open IntermediateField in
theorem Fixed.rat [CharZero K] (h : Fixed x) (hx : IsAlgebraic ℤ x) : ∃ q : ℚ, x = q := by
  obtain ⟨n, hn, hi⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  have : NumberField ℚ⟮n * x⟯ := { to_finiteDimensional := adjoin.finiteDimensional hi.tower_top }
  obtain ⟨q, hq⟩ := rat_of_integral (K := K) (x := AdjoinSimple.gen ℚ (n * x)) (.tower_bot_of_field (B := K) hi)
    ((fixed_intCast n).mul h (isIntegral_intCast n).isAlgebraic hx)
  have hq : n * x = q := by simpa using congrArg Subtype.val hq
  exact ⟨q / n, by simp [← hq, hn]⟩

end PCurvatureTheory.Katz.Kronecker
