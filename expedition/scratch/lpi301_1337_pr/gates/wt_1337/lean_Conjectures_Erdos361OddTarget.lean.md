import Conjectures.FreimanSparse
For fixed `0 < c < 1` and all sufficiently large odd `t`, the
  `freimanSparseLemma_holds` from `Conjectures.FreimanSparse` for the sparse case
  and `card_add_dense` for the dense case;
lemma core (B : Finset ℕ) (L J t : ℕ) (h0 : 0 ∈ B) (hL : L ∈ B)
    have hFr := freimanSparseLemma_holds B L h0 hL hB hg hden
lemma eq_evens_of_finite (N t Q Q' J : ℕ)
    have hcore := core B L J t (mem_insert_self 0 G) (mem_insert_of_mem hLG)
/-- **Eventual structure of large avoiding sets**. For
theorem eventually_eq_evens (c : ℝ) (hc0 : 0 < c)
  exact eq_evens_of_finite N t Q Q' J A hQ1 hJ' hNt ha hb
/-- **Matijasevick's Conjecture 9.4, `0 < c < 1`**. For every
theorem matijasevick_conjecture_9_4 (c : ℝ)
  obtain ⟨T, hT⟩ := eventually_eq_evens c hc0 hc1
/-- **The size formula for `0 < c ≤ 1`.** At `c = 1`, `F_self_of_odd` applies to every odd target. -/
theorem size_formula (c : ℝ) (hc0 : 0 < c)
  · obtain ⟨T, hT⟩ := matijasevick_conjecture_9_4 c hc0 hc1
