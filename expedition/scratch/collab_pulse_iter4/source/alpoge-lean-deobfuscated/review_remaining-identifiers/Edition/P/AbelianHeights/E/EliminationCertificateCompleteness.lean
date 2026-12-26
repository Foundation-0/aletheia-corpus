/- Reading edition
Proves that sparse integer polynomial systems always admit a checked chain of elimination
steps reaching a nonzero integer constant in the generated ideal, giving certificate
completeness.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem exists_valid_steps_to_constant (hC : CheckedChartCertificateExistence) (n : ℕ) (ρ : List SparsePoly) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (target8 : List SparsePoly),
      Ideal.ofList ((ρ ++ target8).map (SparsePoly.toMvPolynomial2 n)) = J →
      ∃ l : List ChartCertificate2,
        (∀ t < l.length, (l.getD t default).check n ρ
          (target8 ++ (l.map (ChartCertificate2.substitutedDelta n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ target8 ++ l.map (ChartCertificate2.substitutedDelta n)).map (SparsePoly.toMvPolynomial2 n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro target8 hInd
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ target8).map (SparsePoly.toMvPolynomial2 n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ target8 fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (target8 ++ [s.substitutedDelta n])).map (SparsePoly.toMvPolynomial2 n)) := by
      rw [← hInd]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (target8 ++ [s.substitutedDelta n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem elimination_certificate_complete : ReductionFromCheckedCertificates := by
  intro hS hN hC n ρ
  obtain ⟨hShape, -, -, -, hconst, -, -, -, -, hsum, hSumAux, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := exists_valid_steps_to_constant hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (ChartCertificate2.substitutedDelta n)) (C c) hmem
  have hTakeLen : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have hDropLen : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (ChartCertificate2.substitutedDelta n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (ChartCertificate2.substitutedDelta n)) := by
    rw [← List.zip_append hTakeLen, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : SparsePoly.polyEqCheck n (SparsePoly.add (SparsePoly.sumProducts ((cs.take ρ.length).zip ρ))
      (SparsePoly.sumProducts ((cs.drop ρ.length).zip (l.map (ChartCertificate2.substitutedDelta n)))))
      (SparsePoly.const c) = true := by
    rw [hSumAux, hShape, hsum, hsum, hconst]
    exact hcs
  have hAllCheck : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (ChartCertificate2.substitutedDelta n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [checkCover, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, hTakeLen⟩, hDropLen⟩, heq⟩, hAllCheck⟩

end ArithmeticCore.AbelianHeights2
