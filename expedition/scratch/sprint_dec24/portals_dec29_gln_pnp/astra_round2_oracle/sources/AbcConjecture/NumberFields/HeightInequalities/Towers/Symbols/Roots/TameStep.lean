module

public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
open Polynomial AbcNumberFields.TorusTowers

namespace TameStepOf

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem monicDerivative_monic [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (monicDerivative n g).Monic ∧ (monicDerivative n g).natDegree = n := by
  have hc : ∀ m, (monicDerivative n g).coeff m = ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [monicDerivative, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (monicDerivative n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (monicDerivative n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have hdeg : (monicDerivative n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hn], hdeg⟩

theorem criticalValues_monic [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (criticalValues n k g).Monic ∧ (criticalValues n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [criticalValues, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem_symbols {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ symbols m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [symbols, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem mem_symbols_of_monicDerivative {n : ℕ} {g : R[X]} {s : R} (hs : s ∈ symbols n (monicDerivative n g)) :
    s ∈ symbols (n + 1) g := by
  simp only [symbols, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_symbols_of_criticalValues {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ symbols n (criticalValues n k g)) : s ∈ symbols (n + 1) g := by
  simp only [symbols, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_zero_or_unit [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hd : P.natDegree = m)
    (h : ∀ s ∈ symbols m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem_symbols P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_one_eq {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * logJet s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [logJet]
    field_simp

theorem eval_map_constantCoeff (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) = PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_at_apply]

theorem derivative_eval_one (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem abv_sum_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ) (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem abv_factorial_eq_one (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ} (hmd : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmd
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end TameStepOf

theorem tameStepOf : TameStepOf := by
  intro hCB hUR hTJ hNC hCP L _ _ _ w d n hnd hna hdf hB g hg hdeg hS x hx hx0
  have hmd := TameStepOf.monicDerivative_monic hg hdeg
  have hSmd : SymbolsBounded w n (monicDerivative n g) :=
    fun s hs => hS s (TameStepOf.mem_symbols_of_monicDerivative hs)
  have hunit : ∀ s ∈ symbols (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hdeg ▸ hg.coeff_natDegree
  have hx00 : PowerSeries.coeff 0 x ≠ 0 :=
    hUR L g x hg (TameStepOf.coeff_zero_or_unit hg hdeg hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, hnear, hc, hcv⟩ := hCP L w n g x hg hdeg hunit hx
  have hja : w (logJet a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, logJet]
    · exact hB _ hmd.1 hmd.2 hSmd a (ha.resolve_left ha0) ha0
  have ha1 : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * logJet a := by
    refine TameStepOf.coeff_one_eq fun h0 => ?_
    by_contra ha0
    exact hUR L _ a hmd.1 (TameStepOf.coeff_zero_or_unit hmd.1 hmd.2 fun s hs => (hSmd s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy hnear
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hja
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (logJet ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkn : k = n + 1
    · subst hkn
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [logJet]
    have hk' : k ≤ n := by omega
    by_cases hck : (hasseDeriv k g).eval a = 0
    · rw [hck]
      simp [logJet]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (TameStepOf.coeff_mem_symbols g (by omega))).2
    · have hcm := TameStepOf.criticalValues_monic n k g
      exact hB _ hcm.1 hcm.2 (fun s hs => hS s (TameStepOf.mem_symbols_of_criticalValues hk' hs)) _
        (hcv ha0 k hk') hck
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have hev : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [TameStepOf.eval_map_constantCoeff, hx, map_zero]
  have hne : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨hG1, hGd, hg0d, hfar, hGc⟩ := hNC L w (g.map PowerSeries.constantCoeff) _ _ hev hne
    fun b hb => by rw [hsub]; exact hnear b hb
  rw [hsub] at hG1 hGd hfar hGc
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = G.coeff k := by
    intro k
    rw [hGc, hasseDeriv_map, TameStepOf.eval_map_constantCoeff]
  have hGdeg : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [hGd]
    exact mul_ne_zero hy0 hg0d
  have hfac : w ((n + 1).factorial : L) = 1 := TameStepOf.abv_factorial_eq_one w hna hnd hdf
  have hzD : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k hGdeg hG1 hfar).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := hTJ L g a y hx hy0 hc
  rw [hdeg] at hT
  simp only [hz] at hT
  rw [← TameStepOf.derivative_eval_one G (n + 1) hGdeg] at hT
  have hjy : w (logJet y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * logJet y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine TameStepOf.abv_sum_le w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (logJet ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (hzD k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * logJet y := TameStepOf.coeff_one_eq fun h => absurd h hy0
  have hlx : logJet (a + y) =
      (PowerSeries.coeff 0 a * logJet a + PowerSeries.coeff 0 y * logJet y) / PowerSeries.coeff 0 (a + y) := by
    rw [logJet, map_add, ha1, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos hx00
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [hlx, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa hja (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hjy (w.nonneg _) hxpos.le).trans (mul_one _).le

end AbcNumberFields.Extra.Towers.Symbols
