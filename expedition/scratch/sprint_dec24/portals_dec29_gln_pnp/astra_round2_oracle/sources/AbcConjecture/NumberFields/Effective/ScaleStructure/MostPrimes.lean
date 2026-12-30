import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.ScaleData
open AbcNumberFields.E

theorem mostMono : MostMono := by
  intro A d n S m m' q q' h hm hqq
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hPB => hqq P hP (hq P hP hPB)⟩

theorem mostAnd : MostAnd := by
  classical
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hPB => ?_⟩
  · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at hPB
    exact ⟨hq P hP hPB.1, hq' P hP hPB.2⟩

theorem mostAll : MostAll := by
  classical
  intro A d n S ι s m r h
  have h' : ∀ i ∈ s, ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
  choose! B hB hr using h'
  refine ⟨s.biUnion B, ?_, fun P hP hPB i hi => hr i hi P hP fun hPi => hPB (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem mostExists : MostExists := by
  classical
  intro A d n S m q h hm
  obtain ⟨B, hB, hq⟩ := h
  have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm
  obtain ⟨P, hPW, hPB⟩ : ∃ P ∈ S.W, P ∉ B := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.card_le_card fun P hP => hcon P hP) (not_le.2 hlt)
  exact ⟨P, hPW, hq P hPW hPB⟩

theorem mostOfForall : MostOfForall := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩

theorem card_filter_lt_mul_le_of_sum_le (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (AbcFoundations.Heights.MostPrimes.half_le_log P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem mostOfSum : MostOfSum := by
  classical
  intro A d n S f T ε hf hε hT
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP hPB => ?_⟩
  · rw [le_div_iff₀ hε]
    linarith [card_filter_lt_mul_le_of_sum_le S.W f hf (ε := ε) (hT S.W)]
  · by_contra hcon
    exact hPB (Finset.mem_filter.2 ⟨hP, not_le.1 hcon⟩)

theorem mostNotDvd : MostNotDvd := by
  classical
  intro A d n S u T hu0 huT
  refine ⟨S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP hPB => ?_⟩
  · have hc : (S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤ u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        (fun P _ Q _ h => Subtype.ext h)
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      show (P : ℕ) ∈ u.natAbs.primeFactors
      rw [Nat.mem_primeFactors]
      exact ⟨P.2, by simpa using Int.natAbs_dvd_natAbs.2 hd, Int.natAbs_ne_zero.2 hu0⟩
    exact le_trans (by exact_mod_cast hc) (AbcFoundations.Heights.MostPrimes.card_primeFactors_le hu0 huT)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end AbcNumberFields.E.ScaleData
