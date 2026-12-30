module
public import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Slow
open NumberField Height

private lemma log_le_log_max_one {t : ℝ} (ht : 0 ≤ t) : Real.log t ≤ Real.log (max t 1) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_right _ _)
  · exact Real.log_le_log h (le_max_left _ _)

private lemma finite_mulSupport_max {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.mulSupport fun w : FinitePlace F => max (w x) 1).Finite := by
  by_cases hx : x = 0
  · refine Set.finite_empty.subset ?_
    intro w hw
    simp [hx] at hw
  · refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h, max_self]

private lemma finsum_le_of_le {α : Type} {f g : α → ℝ} (hg : (Function.support g).Finite) (h0 : ∀ x, 0 ≤ g x)
    (h : ∀ x, f x ≤ g x) : ∑ᶠ x, f x ≤ ∑ᶠ x, g x := by
  by_cases hf : (Function.support f).Finite
  · exact finsum_le_finsum hf hg h
  · rw [finsum_of_infinite_support hf]
    exact finsum_nonneg h0

theorem frameSumLe : FrameSumLe := by
  intro F B τ _ _ _ j u a b
  classical
  set S : Finset (FinitePlace F) := Finset.univ.biUnion fun β => (finite_mulSupport_max (j β)).toFinset with hS
  have hsupp : ∀ β, (Function.mulSupport fun w : FinitePlace F => max (w (j β)) 1) ⊆ S := by
    intro β w hw
    rw [hS, Finset.coe_biUnion]
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.Finite.coe_toFinset]
    exact ⟨β, hw⟩
  have hpos : ∀ t : ℝ, 0 ≤ Real.log (max t 1) := fun t => Real.log_nonneg (le_max_right _ _)
  have hht : ∀ β, logHeight₁ (j β) = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v (j β)) 1) +
      ∑ w ∈ S, Real.log (max (w (j β)) 1) := by
    intro β
    have h1 : logHeight₁ (j β) = Real.log (mulHeight₁ (j β)) := rfl
    rw [h1, NumberField.mulHeight₁_eq, finprod_eq_prod_of_mulSupport_subset _ (hsupp β),
      Real.log_mul (Finset.prod_pos fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _).ne'
        (Finset.prod_pos fun w _ => zero_lt_one.trans_le (le_max_right _ _)).ne',
      Real.log_prod (fun v _ => (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _).ne'),
      Real.log_prod (fun w _ => (zero_lt_one.trans_le (le_max_right _ _)).ne')]
    simp only [Real.log_pow]
  simp only [hht, Finset.sum_add_distrib]
  unfold frameSum
  apply add_le_add
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (log_le_log_max_one (v.1.nonneg _)).trans
      (Finset.single_le_sum (fun β _ => hpos (v (j β))) (Finset.mem_univ (a v)))
  · rw [Finset.sum_comm]
    have hsub : (Function.support fun w : FinitePlace F => ∑ β, Real.log (max (w (j β)) 1)) ⊆ S := by
      intro w hw
      by_contra hwS
      apply hw
      refine Finset.sum_eq_zero fun β _ => ?_
      have hone : max (w (j β)) 1 = 1 := by
        by_contra hne
        exact hwS (hsupp β hne)
      rw [hone, Real.log_one]
    refine le_trans (finsum_le_of_le (g := fun w => ∑ β, Real.log (max (w (j β)) 1))
      (S.finite_toSet.subset hsub) (fun w => Finset.sum_nonneg fun β _ => hpos _) ?_)
      (finsum_eq_sum_of_support_subset _ hsub).le
    intro w
    refine (sub_le_self _ ?_).trans ((log_le_log_max_one (w.1.nonneg _)).trans
      (Finset.single_le_sum (fun β _ => hpos (w (j β))) (Finset.mem_univ (b w))))
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

end AbcNumberFields.V.Slow
