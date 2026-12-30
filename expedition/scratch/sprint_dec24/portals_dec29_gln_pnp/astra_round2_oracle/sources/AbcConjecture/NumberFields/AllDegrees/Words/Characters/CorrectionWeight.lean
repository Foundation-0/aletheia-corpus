import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.BlockLift

theorem corrAtMem : CorrectionWeightAt := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : AddRel fun (m : ℕ) (w : Var dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (sum_pow_le D β.1.2), hw.2⟩) (F.prod_mem hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := exists_poly hc.zero (β.1.2 + 1) (-frobIter p i ξ) (n β i)
  rw [hg]
  refine aeval_mem (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end AbcNumberFields.DegreeFree.Words.Chars
