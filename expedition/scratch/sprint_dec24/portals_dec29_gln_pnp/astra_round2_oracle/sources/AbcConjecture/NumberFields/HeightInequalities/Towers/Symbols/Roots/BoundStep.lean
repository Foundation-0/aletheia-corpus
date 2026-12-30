module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
namespace BoundStepOf
open Polynomial AbcNumberFields.TorusTowers

variable {L : Type} [Field L] [CharZero L]

theorem coeff_eq_zero_of_symbols {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hm : P.natDegree = m)
    (hs : ∀ s ∈ symbols m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [symbols, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem monicDerivative_monic {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (monicDerivative n g).Monic ∧ (monicDerivative n g).natDegree = n := by
  have hle : (monicDerivative n g).natDegree ≤ n := by
    unfold monicDerivative
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (monicDerivative n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [monicDerivative, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) = algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem criticalValues_monic (n k : ℕ) (g : (PowerSeries L)[X]) :
    (criticalValues n k g).Monic ∧ (criticalValues n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [criticalValues, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem mem_symbols_succ {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ symbols n (monicDerivative n g) → s ∈ symbols (n + 1) g) ∧
    (∀ k ≤ n, s ∈ symbols n (criticalValues n k g) → s ∈ symbols (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ symbols (n + 1) g) := by
  simp only [symbols, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem hasseDeriv_top {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, h1, C_1]

omit [CharZero L] in
theorem hasseDeriv_eval_zero (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem coeff_zero_eval (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_hom]

omit [CharZero L] in
theorem derivative_eval_one {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k), Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem coeff_zero_mul_logJet {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * logJet s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [logJet]
  · rw [logJet]
    field_simp

theorem const_le {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have hnd' : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have hd1 : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h4d : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hd1) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end BoundStepOf

open Polynomial AbcNumberFields.TorusTowers BoundStepOf in
theorem boundStepOf : BoundStepOf := by
  intro hCB hUR hTJ hNC hCP hFM L _ _ _ w d n hnd ih g hg hdeg hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with hMdef
  set c := 4 * (d : ℝ) * 4 ^ d * M with hcdef
  set B := c ^ n with hBdef
  have hM : 1 ≤ M := le_max_left _ _
  have hd1 : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have hsymD : SymbolsBounded w n (monicDerivative n g) := by
    intro s hs
    exact hsym s (mem_symbols_succ.1 hs)
  have hsymC : ∀ k ≤ n, SymbolsBounded w n (criticalValues n k g) := by
    intro k hk s hs
    exact hsym s (mem_symbols_succ.2.1 k hk hs)
  have hsymG : ∀ k ≤ n, w (logJet (g.coeff k)) ≤ 1 := fun k hk => (hsym _ (mem_symbols_succ.2.2 k hk rfl)).2
  obtain ⟨hDm, hDd⟩ := monicDerivative_monic hg hdeg
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    hUR L g x hg (coeff_eq_zero_of_symbols hg hdeg fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, hcv⟩ := hCP L w n g x hg hdeg (fun s hs => (hsym s hs).1) hx
  have hlog0 : logJet (0 : PowerSeries L) = 0 := by simp [logJet]
  have hlog1 : logJet (1 : PowerSeries L) = 0 := by simp [logJet]
  have haB : w (logJet a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hlog0, map_zero]
      linarith
    · exact ih _ hDm hDd hsymD a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (hUR L _ a hDm (coeff_eq_zero_of_symbols hDm hDd fun s hs => (hsymD s hs).1)
        (ha.resolve_left ha0) ha0)
  have hck : ∀ k < n + 1 + 1, w (logJet ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hlog0, map_zero]
      linarith
    by_cases hkn : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasseDeriv_eval_zero]
        exact (hsymG k hkn).trans hB
      · obtain ⟨hCm, hCd⟩ := criticalValues_monic n k g
        exact ih _ hCm hCd (hsymC k hkn) _ (hcv ha0 k hkn) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasseDeriv_top hg hdeg, eval_one, hlog1, map_zero]
      linarith
  rcases hy with hy0 | hyu
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (logJet x) ≤ B := haB
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hne : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply hyu
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← coeff_zero_eval, hx, map_zero]
  have hnear : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨hG1, hGd, hgd, hGc, hGk⟩ := hNC L w _ _ _ hg0 hne hnear
  have hGdeg : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans hdeg.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at hG1 hGd hGc hGk hGdeg
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k = G.coeff k := by
    intro k
    rw [hGk k, coeff_zero_eval, ← hasseDeriv_map, map_sub]
  obtain ⟨-, hT2⟩ := hTJ L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) hyu hc0
  rw [hdeg] at hT2
  simp only [hz] at hT2
  rw [← derivative_eval_one hGdeg] at hT2
  have hDne : (derivative G).eval 1 ≠ 0 := by
    rw [hGd]
    exact mul_ne_zero (sub_ne_zero.2 hne.symm) hgd
  have hGb : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k hGdeg hG1 hGc).1.trans ?_
    gcongr
    exact hFM L w (n + 1) d hnd
  have hjy : w (logJet (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have hwD : 0 < w ((derivative G).eval 1) := w.pos hDne
    have h1 : w ((derivative G).eval 1) * w (logJet (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hT2, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (hGb k) (hck k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hwD
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * logJet x =
      PowerSeries.coeff 0 a * logJet a + PowerSeries.coeff 0 (x - a) * logJet (x - a) := by
    rw [coeff_zero_mul_logJet (Or.inr hxu), coeff_zero_mul_logJet hau, coeff_zero_mul_logJet (Or.inr hyu),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (logJet x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 haB (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx hjy (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (logJet x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (const_le hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end AbcNumberFields.Extra.Towers.Symbols
