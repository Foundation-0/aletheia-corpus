/- Reading edition
Uses the characteristic roots, integrality bounds and interpolation to represent a nonzero multiple of the
recurrence sequence by an exponential polynomial over a splitting field, assuming a nonzero last coefficient.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

theorem rec_seq_exp_poly_repr_of_root_facts : RecSeqExpPolyReprReduction := by
  classical
  intro hDeg hB hRoot hI K _ _ N M c u0 hlast hc hu hcard
  set g := (reverseStateCharacteristicPolynomial (N + 1) c).map (Int.castRingHom K) with hg
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hcard; simp at hcard
  have hAevalEq : ∀ x : K, aeval x (reverseStateCharacteristicPolynomial (N + 1) c) = g.eval x := fun x =>
    (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → K := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have hAlphaRoot : ∀ s, aeval (α s) (reverseStateCharacteristicPolynomial (N + 1) c) = 0 := fun s => by
    rw [hAevalEq]; exact ((mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2))
  have hAlphaNe : ∀ s, α s ≠ 0 := fun s h => by
    have := hAlphaRoot s
    rw [h, reverseStateCharacteristicPolynomial] at this
    simp only [map_sub, map_pow, aeval_X, map_sum, Fin.sum_univ_castSucc,
      Fin.rev_last, Fin.rev_castSucc, Fin.val_succ] at this
    simp at this
    exact hlast this
  have hAlphaBound := fun s => hRoot K (N + 1) M c hc _ (hAlphaRoot s)
  let m : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hm : ∑ s, m s = N + 1 := by
    rw [← hcard, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : K))
  have hMultLe : ∀ s, m s ≤ N + 1 := fun s =>
    hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  obtain ⟨D, P, hD, hPDeg, hPNe, hPc, hPe⟩ := hI K (N + 1) M _ α m u0 hinj hAlphaNe hAlphaBound hm hu
  refine ⟨_, α, D, P, hcard ▸ Multiset.toFinset_card_le _, hinj, hAlphaNe, hAlphaBound, ?_, hD, hPDeg, ?_, hPc, ?_⟩
  · intro x hx
    rw [hAevalEq] at hx
    exact ⟨e.symm ⟨x, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hx)⟩, by simp [α]⟩
  · intro i
    by_cases h : P i = 0
    · simp [h]
    · exact ((natDegree_lt_iff_degree_lt h).2 (hPNe i)).trans_le (hMultLe i)
  · have h1 : SatisfiesReverseStateRecurrence (N + 1) c fun k => D * (reverseStateRecurrenceTerm (N + 1) c u0 k : K) := by
      intro k
      simp only
      rw [(hB.1 (N + 1) c u0).2 k]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have hSeqFormula : ∀ k : ℕ, exponentialPolynomialValue α P k =
        ∑ s, ∑ j ∈ Finset.range (m s), (P s).coeff j * ((k : K) ^ j * α s ^ k) := by
      intro k
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : P s = 0
      · simp [h]
      · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).2 (hPNe s)), Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : SatisfiesReverseStateRecurrence (N + 1) c (exponentialPolynomialValue α P) := by
      intro k
      simp only [hSeqFormula, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := hDeg K (N + 1) c (α s) (m s) (hAlphaNe s)
        (by simp only [m]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
        (Finset.mem_range.1 hj) k
      simp only at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have := hB.2 K (N + 1) c _ _ h1 h2 (fun k hk => by
      have := (hB.1 (N + 1) c u0).1 ⟨k, hk⟩
      simp only at this
      simp only [this]
      exact hPe ⟨k, hk⟩)
    exact fun k => congrFun this k

end ArithmeticCore.Roth2.Subspace2
