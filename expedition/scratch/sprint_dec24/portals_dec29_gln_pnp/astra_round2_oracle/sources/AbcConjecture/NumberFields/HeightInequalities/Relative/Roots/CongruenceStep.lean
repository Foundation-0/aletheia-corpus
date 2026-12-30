module
public import AbcConjecture.NumberFields.HeightInequalities.Relative.Roots
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.CongruenceStep

@[expose] public section

noncomputable section
namespace AbcNumberFields.Relative
open Polynomial AbcNumberFields.TorusTowers AbcNumberFields.Extra.Towers.Symbols

namespace CongStepToOf

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem ratCast_le_one [CharZero L] (hC : NatCastUnit) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, hC L w q r.den hq hw hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem factorial_eq_one (hC : NatCastUnit) (hw : IsNonarchimedean w) (hq : q.Prime) (hwq : w (q : L) < 1)
    {m : ℕ} (hm : m < q) : w (m.factorial : L) = 1 :=
  hC L w q _ hq hw hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

theorem exists_congruent_add [CharZero L] (hC : NatCastUnit) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {N : ℝ} (hN : 1 < N) {ρ : L} (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {ea f : ℚ}
    (hea : ¬ q ∣ ea.den) (hf : ¬ q ∣ f.den) (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = N ^ (-(ea : ℝ)))
    (hy : w y₀ = N ^ (-(f : ℝ))) (hja : w (a₁ / a₀ - ρ * ea) < 1) (hjy : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = N ^ (-(e : ℝ)) ∧ w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have hN0 : (0 : ℝ) < N := one_pos.trans hN
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos hN0 _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos hN0 _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * ea) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (ea - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hv : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (ratCast_le_one w hC hw hq hwq hr)
      (by rw [w.map_neg]; exact ratCast_le_one w hC hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hyeq : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hyeq]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (CongStepOf.mul_lt_one w hu hja) (CongStepOf.mul_lt_one w hv hjy)
      (CongStepOf.mul_lt_one w hρ ?_)
    rw [mul_comm]
    exact CongStepOf.mul_lt_one w (hdiff ea f hea hf) hu'
  · refine ⟨ea, hea, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (CongStepOf.mul_lt_one w hu hja) (CongStepOf.mul_lt_one w hv hjy)
      (CongStepOf.mul_lt_one w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hyeq
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact CongStepOf.mul_lt_one w (hdiff f ea hf hea) hv'
    · have hfe : N ^ (-(f : ℝ)) = N ^ (-(ea : ℝ)) := by rw [← hy, ← ha, hyeq, heq]
      have h := congrArg (Real.logb N) hfe
      rw [Real.logb_rpow hN0 hN.ne', Real.logb_rpow hN0 hN.ne', neg_inj] at h
      have h' : f = ea := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end Values

end CongStepToOf

open CongStepToOf CongStepOf in
theorem congStepToOf : CongStepToOf := by
  intro hC hB hU hT hNC hP h2 hJ L _ _ _ w q n N ρ hq hnq hw hwq hN hρ ih g hg hd hsb hsc x hx hx0
  have hN0 : (0 : ℝ) < N := one_pos.trans hN
  have hsz : ∀ s ∈ symbols (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hsb s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hcv⟩ := hP L w n g x hg hd hsz hx
  have hma := monicDerivative_monic hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = N ^ (-(e : ℝ)) ∧
      w (logJet a - ρ * e) < 1 := fun ha0 =>
    ih _ hma.1 hma.2 (fun s hs => hsb s (mem_symbols_of_monicDerivative hs))
      (fun s hs => hsc s (mem_symbols_of_monicDerivative hs)) a (ha.resolve_left ha0) ha0
  have hE0 : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (logJet ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasseDeriv_eval_zero] at hc0 ⊢
        obtain ⟨e, he1, he2⟩ := hsc _ (coeff_mem_symbols g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using he2⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hmc := criticalValues_monic n k g
        exact ih _ hmc.1 hmc.2 (fun s hs => hsb s (mem_symbols_of_criticalValues (by omega) hs))
          (fun s hs => hsc s (mem_symbols_of_criticalValues (by omega) hs)) _ (hcv ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasseDeriv_top hg hd, logJet]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hydef
  have hxay : x = a + y := by rw [hydef]; ring
  obtain ⟨hsum, hjet⟩ := hT L g a y (by rw [← hxay]; exact hx) hy1 hcz
  rw [hd] at hsum hjet
  have hev : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) = PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hG1, hGd, hgx, hfar, hGc⟩ := hNC L w (g.map PowerSeries.constantCoeff) (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [hev, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hGdeg : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hGcoeff : ∀ k, G.coeff k = PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hGc k, hasseDeriv_map, hev, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivative_eval_one hGdeg]
    simp_rw [hGcoeff]
  have hG'ne : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) ≠ 0 := by
    rw [← hG', hGd]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hzle : ∀ k ≤ n + 1, w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hGdeg hG1 hfar).2 hw
    rwa [factorial_eq_one w hC hw hq hwq hnq, inv_one, one_mul, hGcoeff, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 → ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (logJet ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hE0 k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by simp [hasseDeriv_top hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) N (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hN hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hk0 => ⟨(he k hk hk0).1, (he k hk hk0).2.1⟩)
  have hzdata : ∀ k ≤ n + 1, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        N ^ (-((e k + k * f : ℚ) : ℝ)) ∧ w (logJet ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hz0
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hz0)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have hjy := hJ L w q (n + 1) N ρ (logJet y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => logJet ((hasseDeriv k g).eval a)) e f hq hw hwq hN hρ hf1 hsum hG'ne hzle hzdata hjet
  by_cases ha0 : a = 0
  · rw [hxay, ha0, zero_add]
    exact ⟨f, hf1, hf2, hjy⟩
  obtain ⟨ea, hea1, hea2, hea3⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hxay]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := exists_congruent_add w hC hw hq hwq hN hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hea1 hf1 hyx' hea2 hf2 hea3 hjy
  refine ⟨ex, h1, by rw [hxay, map_add]; exact h2, ?_⟩
  rw [logJet, hxay, map_add, map_add]
  exact h3

end AbcNumberFields.Relative
