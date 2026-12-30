module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat

theorem iotaAt_bounds : I1 := by
  intro A d U U' hU hU'
  have sup := d.sup_le hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (Arith.word_sup hU hU')
  have hi := d.nonpos _ (Arith.word_inf hU hU')
  unfold iotaAt
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem deg_eval_bound_of_iotaAt_bounds : W1_of := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨wa, ha⟩ := hx
    refine ⟨wa, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wy, dy⟩ := ih hx.1
    obtain ⟨wz, dz⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wy wz
    refine ⟨Arith.word_sup wy wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((nAt y + nAt z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wy, dy⟩ := ih hx.1
    obtain ⟨wz, dz⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wy wz
    refine ⟨Arith.word_inf wy wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((nAt y + nAt z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem mul_log_two_le {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes) (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (log_two_le P))

theorem card_bad_le_of_tsum : MarkovOverPrimes := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (mul_log_two_le hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => mul_log_two_le hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem card_bad_le_of_sum : MarkovFinitePrimeSum := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => mul_log_two_le hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem exists_atom {α : Type} {q : α → Prop} : ∀ {x : LatticeWord α}, x.All q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => exists_atom (x := x) h.1
  | .inf x _, h => exists_atom (x := x) h.1

private theorem redDef_le_of_nAt_le (hMK : MarkovOverPrimes) (hI : I1) (hW : W1) (A : Arith) (d : Degree A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : LatticeWord α)
    (hx : x.All (fun a => A.Word (f a) ∧ -D ≤ d.deg (f a))) (hN : (nAt x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ ((nAt x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → redDef A P f x ≤ ((nAt x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((nAt (LatticeWord.sup y z) : ℕ) : ℝ) = nAt y + nAt z := by
      change ((nAt y + nAt z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (nAt y : ℝ) + nAt z ≤ N := en ▸ hN
    have ny0 : (0 : ℝ) ≤ nAt y := Nat.cast_nonneg _
    have nz0 : (0 : ℝ) ≤ nAt z := Nat.cast_nonneg _
    obtain ⟨By, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨Bz, hBz, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wy, dy⟩ := hW A d α f D y hx.1
    obtain ⟨wz, dz⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wy wz
    unfold iotaAt at hi
    have hND : ((nAt y : ℝ) + nAt z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨Bo, hBo, ho⟩ := hMK (fun P => A.supDef P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (WindowLength.summable_supDef d wy wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.supDef P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨By ∪ Bz ∪ Bo, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (By ∪ Bz) Bo
      have c2 := Finset.card_union_le By Bz
      have hc : ((By ∪ Bz ∪ Bo).card : ℝ) ≤ By.card + Bz.card + Bo.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3 : A.supDef P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change redDef A P f y + redDef A P f z + A.supDef P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((nAt (LatticeWord.inf y z) : ℕ) : ℝ) = nAt y + nAt z := by
      change ((nAt y + nAt z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (nAt y : ℝ) + nAt z ≤ N := en ▸ hN
    have ny0 : (0 : ℝ) ≤ nAt y := Nat.cast_nonneg _
    have nz0 : (0 : ℝ) ≤ nAt z := Nat.cast_nonneg _
    obtain ⟨By, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨Bz, hBz, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wy, dy⟩ := hW A d α f D y hx.1
    obtain ⟨wz, dz⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wy wz
    unfold iotaAt at hi
    have hND : ((nAt y : ℝ) + nAt z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨Bo, hBo, ho⟩ := hMK (fun P => A.supDef P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (WindowLength.summable_supDef d wy wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.supDef P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨By ∪ Bz ∪ Bo, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (By ∪ Bz) Bo
      have c2 := Finset.card_union_le By Bz
      have hc : ((By ∪ Bz ∪ Bo).card : ℝ) ≤ By.card + Bz.card + Bo.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3 : A.supDef P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change redDef A P f y + redDef A P f z + A.supDef P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem redDef_le_off_card : M2_of := by
  intro hMK hI hW A d α f D η x hx hη
  obtain ⟨a, wa, ha⟩ := exists_atom hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ wa]
  obtain ⟨B, hB, hP⟩ := redDef_le_of_nAt_le hMK hI hW A d f D η (nAt x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ nAt x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (nAt x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end AbcNumberFields.E.Steps
