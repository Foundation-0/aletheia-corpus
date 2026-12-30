import AbcConjecture.NumberFields.Effective.Exact.StatementStages

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

theorem sum_windowLengthAtPrime_le_tau0 (h5 : C5) {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k) {s : ℤ} {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.Off (0, 1)) (h1 : E.Off ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, WindowLength.windowLengthAtPrime ℓ ((G : ℝ) * u.factorization ℓ) ((E.fib (0, 1)).step a)
      ((E.fib ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ Contact.evalZeroTorsion E ℓ := by
  set f : ℤ → ℝ := fun a => WindowLength.windowLengthAtPrime ℓ ((G : ℝ) * u.factorization ℓ) ((E.fib (0, 1)).step a)
    ((E.fib ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : HarderNarasimhan.IsIntegerLabel (E.fib (0, 1)) E.RR := by
    have h := E.toData.intLab_fib (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.hnCurve_fiber_of_off h0] at h
  have hI1 : HarderNarasimhan.IsIntegerLabel (E.fib ((s : ℚ), 1)) E.RR := by
    have h := E.toData.intLab_fib (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.hnCurve_fiber_of_off h1] at h
  have hGk : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.RR)).image (fun j : ℕ => (E.RR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.RR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.RR : ℝ) := by exact_mod_cast h
      have e0 : (E.fib (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.fib (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.fib ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.fib ((s : ℚ), 1)).anti (show (a : ℝ) - G * k ≤ -(E.RR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, WindowLength.windowLengthAtPrime, e0, e1, Closed.win]
      rw [(A.pl ℓ).T.rel_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.RR : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.RR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.RR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.fib (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.fib (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, WindowLength.windowLengthAtPrime, e0, Arith.bar_bot]
      rw [(A.pl ℓ).T.rel_of_le bot_le, ENNReal.toReal_zero]
  have hv : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have hin : ∀ j ∈ Finset.range (2 * E.RR),
      f ((E.RR : ℤ) - j) ≤ A.tauAt ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1)) := by
    intro j _
    have hc5 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [hv] at hc5
    have hne : A.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1)) ≠ ⊤ :=
      Arith.tauAtE_ne_top ℓ (d.summable _ _ (Arith.word_Gam E.toData E.fin (j + 1)))
    simp only [hf, WindowLength.windowLengthAtPrime, Arith.tauAt_eq]
    push_cast
    exact ENNReal.toReal_mono hne hc5
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.RR), f ((E.RR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.RR), A.tauAt ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1)) :=
        Finset.sum_le_sum hin
    _ = Contact.evalZeroTorsion E ℓ := rfl

theorem exists_mul_lenAt_le_tot : ExactSixthStageOfFirstFifth := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => Steps.lenAt A u G ((E.fib (0, 1)).step a)
    ((E.fib ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ Tot d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Heights.Setup.supp u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            WindowLength.windowLengthAtPrime ℓ ((G : ℝ) * u.factorization ℓ) ((E.fib (0, 1)).step a)
              ((E.fib ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, Steps.lenAt, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Heights.Setup.supp u, Real.log ℓ * Contact.evalZeroTorsion E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_windowLengthAtPrime_le_tau0 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ Heights.Setup.supp u, Contact.evalZeroTorsion E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ Tot d E := h1 A d k E h0 _
  have hne : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hne (f := fun a => (L : ℝ) * f a)
    (g := fun _ => Tot d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end AbcNumberFields.E.Exact
