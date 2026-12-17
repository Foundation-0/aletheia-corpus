/- Reading edition
Slices a simplex subject to a bound on a partial coordinate sum.
A binomial upper tail gives the truncated volume. For positive
coordinate weights, divide by the product of the weights.
-/

module
public import P.Roth.W.WeightedSimplexLatticeAndVolume

public section

noncomputable section
namespace ArithmeticCore.Roth2
open MeasureTheory Set ENNReal

private def splitSimplexVolume (a b : ℕ) (E V : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (b + 1),
    V ^ (a + k) * (E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)

private def scaledSimplex (m : ℕ) (E : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E}

private def truncatedSimplex (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E ∧ ∑ j ∈ X, v j < V}

private lemma sum_eq_add_sum_succAbove {β : Type*} [AddCommMonoid β] {m : ℕ} (X : Finset (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ∈ X) (f : Fin (m + 1) → β) :
    ∑ j ∈ X, f j =
      f i + ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ X), f (i.succAbove k) := by
  have h : ∑ j ∈ X, f j = ∑ j, if j ∈ X then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h, Fin.sum_univ_succAbove _ i, ite_eq_left hi, Finset.sum_filter]

private lemma measurableSet_nonneg_orthant (m : ℕ) : MeasurableSet {v : Fin m → ℝ | ∀ j, 0 ≤ v j} := by
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)

private lemma measurableSet_scaledSimplex (m : ℕ) (E : ℝ) :
    MeasurableSet (scaledSimplex m E) :=
  (measurableSet_nonneg_orthant m).inter
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)

private lemma measurableSet_truncatedSimplex (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) :
    MeasurableSet (truncatedSimplex m X E V) :=
  (measurableSet_nonneg_orthant m).inter
    ((measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const).inter
      (measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const))

private lemma volume_eq_lintegral_insertNth {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ t, volume {v : Fin m → ℝ | Fin.insertNth i t v ∈ S} := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  rw [volume_pi, ← h.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage h.measurable)]
  rfl

private lemma lintegral_eq_intervalIntegral_of_support {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : Continuous g) (hg0 : ∀ t ∈ Icc 0 c, 0 ≤ g t)
    (hEqOnIoo : ∀ t ∈ Ioo 0 c, F t = ENNReal.ofReal (g t)) (hout : ∀ t ∉ Icc 0 c, F t = 0) :
    ∫⁻ t, F t = ENNReal.ofReal (∫ t in (0)..c, g t) := by
  have h1 : ∫⁻ t, F t = ∫⁻ t in Icc 0 c, F t := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc 0 c
    · simp [ht]
    · simp [ht, hout t ht]
  rw [h1, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := c)).symm,
    setLIntegral_congr_fun measurableSet_Ioo hEqOnIoo, setLIntegral_congr Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hc, ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => hg0 t (Ioc_subset_Icc_self ht))

private lemma nonneg_of_mem_scaledSimplex {m : ℕ} {E : ℝ} {v : Fin m → ℝ}
    (hWitness : v ∈ scaledSimplex m E) : 0 ≤ E :=
  (Finset.sum_nonneg fun j _ => hWitness.1 j).trans hWitness.2

private lemma insertNth_mem_scaledSimplex_iff {m : ℕ} (i : Fin (m + 1)) (t E : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ scaledSimplex (m + 1) E ↔ 0 ≤ t ∧ v ∈ scaledSimplex m (E - t) := by
  simp only [scaledSimplex, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, le_sub_iff_add_le', and_assoc]

private lemma volume_scaledSimplex :
    ∀ (m : ℕ) (E : ℝ), 0 ≤ E → volume (scaledSimplex m E) = ENNReal.ofReal (E ^ m / m.factorial)
  | 0, E, hE => by
    have h : scaledSimplex 0 E = univ := by
      ext v
      simp [scaledSimplex, hE]
    rw [h, volume_pi, Measure.pi_univ]
    simp
  | m + 1, E, hE => by
    rw [volume_eq_lintegral_insertNth 0 (measurableSet_scaledSimplex _ _),
      lintegral_eq_intervalIntegral_of_support (g := fun t => (E - t) ^ m / m.factorial) hE
        (by fun_prop) ?_ ?_ ?_]
    · congr 1
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ m) E (a := 0) (b := E)
      rw [intervalIntegral.integral_div, h, integral_pow, Nat.factorial_succ]
      simp only [sub_self, sub_zero]
      push_cast
      field_simp
      ring
    · intro t ht
      have : 0 ≤ E - t := by linarith [ht.2]
      positivity
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ scaledSimplex (m + 1) E} =
          scaledSimplex m (E - t) := by
        ext v
        rw [mem_ofPred_eq, insertNth_mem_scaledSimplex_iff]
        exact ⟨fun h => h.2, fun h => ⟨ht.1.le, h⟩⟩
      rw [h]
      exact volume_scaledSimplex m (E - t) (by linarith [ht.2])
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ scaledSimplex (m + 1) E} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, insertNth_mem_scaledSimplex_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 hWitness
        have := nonneg_of_mem_scaledSimplex hWitness
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma insertNth_mem_truncatedSimplex_iff {m : ℕ} (X : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∈ X) (t E V : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ truncatedSimplex (m + 1) X E V ↔
      0 ≤ t ∧
        v ∈ truncatedSimplex m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
  simp only [truncatedSimplex, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, sum_eq_add_sum_succAbove X hi,
    le_sub_iff_add_le', lt_sub_iff_add_lt', and_assoc]

private lemma splitSimplexVolume_zero (b : ℕ) (E V : ℝ) : splitSimplexVolume 0 b E V = E ^ b / b.factorial := by
  have h := add_pow V (E - V) b
  rw [show V + (E - V) = E by ring] at h
  rw [h, Finset.sum_div]
  unfold splitSimplexVolume
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ hk', zero_add]
  field_simp

private lemma integral_splitSimplexVolume (a b : ℕ) (E V : ℝ) :
    ∫ t in (0)..V, splitSimplexVolume a b (E - t) (V - t) = splitSimplexVolume (a + 1) b E V := by
  have h : ∀ t, splitSimplexVolume a b (E - t) (V - t) = ∑ k ∈ Finset.range (b + 1),
      (V - t) ^ (a + k) * ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)) := by
    intro t
    unfold splitSimplexVolume
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_sub_sub_cancel_right]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun t : ℝ => (V - t) ^ (a + k) *
      ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial))).intervalIntegrable _ _]
  unfold splitSimplexVolume
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (a + k)) V (a := 0) (b := V)
  simp only [sub_self, sub_zero] at hc
  have h1 : ((a + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [intervalIntegral.integral_mul_const, hc, integral_pow, show a + 1 + k = a + k + 1 by ring,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma splitSimplexVolume_nonneg (a b : ℕ) {E V : ℝ} (hV : 0 ≤ V) (hVLeE : V ≤ E) :
    0 ≤ splitSimplexVolume a b E V :=
  Finset.sum_nonneg fun k _ => div_nonneg
    (mul_nonneg (pow_nonneg hV _) (pow_nonneg (sub_nonneg.2 hVLeE) _)) (by positivity)

private lemma volume_truncatedSimplex : ∀ (a m : ℕ) (X : Finset (Fin m)) (E V : ℝ), X.card = a →
    0 < V → V ≤ E → volume (truncatedSimplex m X E V) = ENNReal.ofReal (splitSimplexVolume a (m - a) E V)
  | 0, m, X, E, V, hX, hV, hVLeE => by
    rw [Finset.card_eq_zero] at hX
    subst hX
    have h : truncatedSimplex m ∅ E V = scaledSimplex m E := by
      ext v
      simp [truncatedSimplex, scaledSimplex, hV]
    rw [h, volume_scaledSimplex m E (hV.le.trans hVLeE), Nat.sub_zero, splitSimplexVolume_zero]
  | a + 1, 0, X, E, V, hX, hV, hVLeE => by
    have : X.card = 0 := by
      rw [Finset.card_eq_zero]
      ext x
      exact x.elim0
    omega
  | a + 1, m + 1, X, E, V, hX, hV, hVLeE => by
    obtain ⟨i, hi⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    have hX' : (Finset.univ.filter (fun k => i.succAbove k ∈ X)).card = a := by
      have h := sum_eq_add_sum_succAbove X hi (fun _ => (1 : ℕ))
      simp only [← Finset.card_eq_sum_ones] at h
      omega
    rw [volume_eq_lintegral_insertNth i (measurableSet_truncatedSimplex _ _ _ _),
      lintegral_eq_intervalIntegral_of_support (g := fun t => splitSimplexVolume a (m - a) (E - t) (V - t))
        hV.le (by unfold splitSimplexVolume; fun_prop) ?_ ?_ ?_]
    · rw [integral_splitSimplexVolume, show m + 1 - (a + 1) = m - a by omega]
    · intro t ht
      exact splitSimplexVolume_nonneg _ _ (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ truncatedSimplex (m + 1) X E V} =
          truncatedSimplex m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
        ext v
        simp [insertNth_mem_truncatedSimplex_iff X hi, ht.1.le]
      rw [h]
      exact volume_truncatedSimplex a m _ (E - t) (V - t) hX' (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ truncatedSimplex (m + 1) X E V} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, insertNth_mem_truncatedSimplex_iff X hi, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 hWitness
        have := (Finset.sum_nonneg fun j _ => hWitness.1 j).trans_lt hWitness.2.2
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma splitSimplexVolume_eq_binomialUpperTail (n : ℕ) (hn : 1 ≤ n) (E V : ℝ) (hE : 0 < E) :
    splitSimplexVolume n (n - 1) E V = E ^ (2 * n - 1) / (2 * n - 1).factorial * binomialUpperTail n (V / E) := by
  unfold splitSimplexVolume binomialUpperTail
  rw [Finset.mul_sum, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  have h1 : n + k ≤ 2 * n - 1 := by omega
  have h2 : 2 * n - 1 - (n + k) = n - 1 - k := by omega
  have h3 : 2 * n - 1 = (n + k) + (n - 1 - k) := by omega
  have f1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : ((n - 1 - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hFactNe : (((n + k) + (n - 1 - k)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ h1, h2, h3, pow_add, one_sub_div hE.ne', div_pow, div_pow]
  field_simp
  ring

theorem weighted_truncated_simplex_volume : WeightedSimplexVolumeFormula := by
  intro n w X E V hn hw hX hE hV hVLeE
  have hProdPos : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  have hL : ∀ u, Matrix.toLin' (Matrix.diagonal w) u = fun j => w j * u j := fun u => by
    ext j
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hDetEq : LinearMap.det (Matrix.toLin' (Matrix.diagonal w)) = ∏ j, w j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hpre : ∀ S, volume (Matrix.toLin' (Matrix.diagonal w) ⁻¹' S) =
      ENNReal.ofReal (∏ j, w j)⁻¹ * volume S := by
    intro S
    rw [Measure.addHaar_preimage_linearMap _ (by rw [hDetEq]; exact hProdPos.ne'), hDetEq,
      abs_of_pos (inv_pos.2 hProdPos)]
  have hnn : ∀ j (x : ℝ), 0 ≤ w j * x ↔ 0 ≤ x := fun j x => mul_nonneg_iff_of_pos_left (hw j)
  have hSetEq : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
      ∑ j ∈ X, w j * u j < V} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' truncatedSimplex (2 * n - 1) X E V := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, truncatedSimplex, hnn]
  have hSimplexEq : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' scaledSimplex (2 * n - 1) E := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, scaledSimplex, hnn]
  have hfac : (0 : ℝ) < (2 * n - 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine ⟨?_, ?_⟩
  · rw [hSetEq, hpre]
    rcases hV.eq_or_lt with h0 | h0
    · subst h0
      have h : truncatedSimplex (2 * n - 1) X E 0 = ∅ := by
        ext v
        simp only [truncatedSimplex, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun h _ => Finset.sum_nonneg fun j _ => h j
      have hb : binomialUpperTail n (0 / E) = 0 := by
        rw [zero_div]
        exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega)]; ring
      rw [h, measure_empty, mul_zero, hb]
      simp
    · rw [volume_truncatedSimplex n _ X E V hX h0 hVLeE, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 hProdPos.le),
        ENNReal.toReal_ofReal (splitSimplexVolume_nonneg _ _ h0.le hVLeE),
        show 2 * n - 1 - n = n - 1 by omega,
        splitSimplexVolume_eq_binomialUpperTail n hn E V hE]
      field_simp
  · rw [hSimplexEq, hpre, volume_scaledSimplex _ E hE.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 hProdPos.le), ENNReal.toReal_ofReal (by positivity)]
    field_simp

end ArithmeticCore.Roth2
