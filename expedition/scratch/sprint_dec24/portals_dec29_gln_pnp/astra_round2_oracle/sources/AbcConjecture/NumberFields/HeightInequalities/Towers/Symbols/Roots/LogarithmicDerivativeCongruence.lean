module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols

private lemma intCast_le_one {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma one_le_natCast {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hbez := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hbez
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hbez
    push_cast at h
    exact h
  have hqinv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (intCast_le_one hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (intCast_le_one hw _)) hqinv
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma ratCast_le_one {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := one_le_natCast (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (intCast_le_one hw r.num).trans hden

private lemma not_dvd_den_add {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma not_dvd_den_mul {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma not_dvd_den_shift {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine not_dvd_den_add hq he (not_dvd_den_mul hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma sum_lt {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem congJet : CongJet := by
  intro L _ _ w q N ρ j z jz e f hq hw hwq hρ hf hz0 hG hzle hzk heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with hGdef
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) hne
  have hzk₀ : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hk₀N : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzk k₀ hk₀N hzk₀
  have hGpos : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (jz i - ρ * e i) + ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * jz i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1), z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0, mul_zero, sub_zero] at hsum
  have hkey : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkey, w.map_neg]
    refine sum_lt hw ⟨0, by simp⟩ t fun i hi => ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hGpos
    obtain ⟨hei, hvi, hδi⟩ := hzk i hiN hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (jz i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hδi) (hzle i hiN)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hv : e i + i * f = μ
      · simpa [hv] using hGpos
      have hqgt : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have hzlt : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweq => hv ?_
        rw [hvi, hv₀] at hweq
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hqgt).mp hweq.le)
          ((Real.rpow_le_rpow_left_iff hqgt).mp hweq.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine ratCast_le_one hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine not_dvd_den_add hq (not_dvd_den_shift hq i hei hf) ?_
        rw [Rat.neg_den]
        exact not_dvd_den_shift hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hzlt
        _ ≤ w G := hzle k₀ hk₀N
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hGpos).mp hlt

end AbcNumberFields.Extra.Towers.Symbols
