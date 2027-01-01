import Ising.PaperII.MagneticField.Matchings.GadgetDefs

/-!
# Stage ExAL (local gadget): counting pairings

Generic finite combinatorics used by the seven-port matching representation
(`cubic_ising_onsager.tex`, l.4014-4031).

* `exAL_card_matchingsOn`: a finite set `S` has `(|S| - 1)!!` perfect matchings if `|S|` is even
  and none if `|S|` is odd; `exAL_card_matchingsOn_dfact` is the form `d_k = (2k-1)!!` for
  `|S| = 2k` (tex l.4027);
* `exAL_two_mul_card_matching`: a perfect matching of `S` has `|S| / 2` pairs;
* `exAL_even_card_oddVertices`: the handshake lemma, the number of vertices of odd degree of a
  finite loopless graph is even.

Proof outline. Incidences between points and pairs are counted in two ways
(`exAL_ct_double_count`), a non-diagonal pair having exactly two points
(`exAL_ct_card_filter_mem`). The count of perfect matchings follows the partner of a fixed
point `a`: the matchings of `insert a W` containing `s(a, j)` correspond to the matchings of
`W.erase j` (`exAL_ct_card_filter_partner`), every matching has exactly one such `j`
(`cubAI_cb_card_partner`), which gives the recursion `exAL_ct_card_matchingsOn_insert`; the
double factorial satisfies the same recursion (`exAL_ct_dfact_rec`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- **Double counting of incidences.** For a set `S` of points and a set `A` of unordered pairs,
summing over the points of `S` the number of pairs of `A` through the point equals summing over
the pairs of `A` the number of points of `S` on the pair. -/
theorem exAL_ct_double_count {W : Type*} [DecidableEq W] (S : Finset W)
    (A : Finset (Sym2 W)) :
    ∑ i ∈ S, (A.filter fun e ↦ i ∈ e).card = ∑ e ∈ A, (S.filter fun i ↦ i ∈ e).card := by
  simp_rw [card_filter]
  exact sum_comm

/-- A non-diagonal unordered pair with both endpoints in `S` contains exactly two points of
`S`. -/
theorem exAL_ct_card_filter_mem {W : Type*} [DecidableEq W] (S : Finset W) {e : Sym2 W}
    (he : ¬ e.IsDiag) (hS : ∀ x ∈ e, x ∈ S) : (S.filter fun i ↦ i ∈ e).card = 2 := by
  have h : (S.filter fun i ↦ i ∈ e) = e.toFinset := by
    ext x
    simp only [mem_filter, Sym2.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS x h, h⟩⟩
  rw [h, Sym2.card_toFinset_of_not_isDiag e he]

/-- The empty set has exactly one perfect matching, the empty one. -/
theorem exAL_ct_card_matchingsOn_empty {V : Type*} [Fintype V] [LinearOrder V] :
    (cubAI_matchingsOn (∅ : Finset V)).card = 1 := by
  simp [cubAI_matchingsOn, filter_singleton]

/-- The perfect matchings of `insert a W` (`a ∉ W`) containing the pair `s(a, j)`, `j ∈ W`, are
in bijection with the perfect matchings of `W.erase j`, by removing the pair `s(a, j)`. -/
theorem exAL_ct_card_filter_partner {V : Type*} [Fintype V] [LinearOrder V] {a : V}
    {W : Finset V} (ha : a ∉ W) {j : V} (hj : j ∈ W) :
    ((cubAI_matchingsOn (insert a W)).filter fun M ↦ s(a, j) ∈ M).card =
      (cubAI_matchingsOn (W.erase j)).card := by
  have hW : ((insert a W).erase a).erase j = W.erase j := by rw [erase_insert ha]
  have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
  refine card_bij' (fun M _ ↦ M.erase s(a, j)) (fun M _ ↦ insert s(a, j) M) ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    exact hW ▸ cubAI_cb_erase_mem hM1 hM2
  · intro M hM
    rw [← hW] at hM
    exact mem_filter.mpr ⟨cubAI_cb_insert_mem haj (mem_insert_self a W)
      (mem_insert_of_mem hj) hM, mem_insert_self _ _⟩
  · intro M hM
    exact insert_erase (mem_filter.mp hM).2
  · intro M hM
    rw [← hW] at hM
    exact erase_insert fun h ↦ (cubAI_cb_not_mem_of_erase hM h).1 (Sym2.mem_mk_left a j)

/-- **Recursion for the number of pairings.** For `a ∉ W`, the perfect matchings of
`insert a W` are counted by the partner `j ∈ W` of `a`:
`#matchings (insert a W) = ∑ j ∈ W, #matchings (W.erase j)`. -/
theorem exAL_ct_card_matchingsOn_insert {V : Type*} [Fintype V] [LinearOrder V] {a : V}
    {W : Finset V} (ha : a ∉ W) :
    (cubAI_matchingsOn (insert a W)).card =
      ∑ j ∈ W, (cubAI_matchingsOn (W.erase j)).card := by
  calc (cubAI_matchingsOn (insert a W)).card
      = ∑ M ∈ cubAI_matchingsOn (insert a W), (W.filter fun j ↦ s(a, j) ∈ M).card := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun M hM ↦ (cubAI_cb_card_partner hM).symm
    _ = ∑ j ∈ W, ((cubAI_matchingsOn (insert a W)).filter fun M ↦ s(a, j) ∈ M).card := by
        simp_rw [card_filter]
        exact sum_comm
    _ = ∑ j ∈ W, (cubAI_matchingsOn (W.erase j)).card :=
        sum_congr rfl fun j hj ↦ exAL_ct_card_filter_partner ha hj

/-- The function `f n = (n - 1)!!` for even `n`, `f n = 0` for odd `n` satisfies
`f n = (n - 1) f (n - 2)` for `n ≥ 1` (truncated subtraction, `f 0 = 1`). -/
theorem exAL_ct_dfact_rec (n : ℕ) (hn : 1 ≤ n) :
    (n - 1) * (if Even (n - 2) then Nat.doubleFactorial (n - 2 - 1) else 0) =
      if Even n then Nat.doubleFactorial (n - 1) else 0 := by
  rcases n with _ | _ | _ | m
  · omega
  · simp
  · simp
  · have h1 : m + 1 + 1 + 1 - 1 = m + 2 := by omega
    have h2 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
    have h3 : m + 1 - 1 = m := by omega
    rw [h1, h2, h3]
    by_cases h : Even (m + 1)
    · have h4 : Even (m + 1 + 1 + 1) := by
        rw [Nat.even_iff] at h ⊢
        omega
      simp only [h, h4, ↓reduceIte]
      exact (Nat.doubleFactorial_add_two m).symm
    · have h4 : ¬ Even (m + 1 + 1 + 1) := by
        rw [Nat.even_iff] at h ⊢
        omega
      simp only [h, h4, ↓reduceIte, mul_zero]

/-- The number of perfect matchings of a set with `n` elements is `(n - 1)!!` for even `n` and
`0` for odd `n` (strong induction on `n`, following the partner of a fixed point). -/
theorem exAL_ct_card_matchingsOn_aux {V : Type*} [Fintype V] [LinearOrder V] (n : ℕ) :
    ∀ S : Finset V, S.card = n → (cubAI_matchingsOn S).card =
      if Even n then Nat.doubleFactorial (n - 1) else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, haS⟩
    · rw [card_empty] at hS
      subst hS
      simp [exAL_ct_card_matchingsOn_empty]
    · have hWc : (S.erase a).card = n - 1 := by rw [card_erase_of_mem haS, hS]
      have hn1 : 1 ≤ n := by
        rw [← hS]
        exact card_pos.mpr ⟨a, haS⟩
      have key := exAL_ct_card_matchingsOn_insert (notMem_erase a S)
      rw [insert_erase haS] at key
      have hterm : ∀ j ∈ S.erase a, (cubAI_matchingsOn ((S.erase a).erase j)).card =
          if Even (n - 2) then Nat.doubleFactorial (n - 2 - 1) else 0 := by
        intro j hj
        refine ih (n - 2) (by omega) _ ?_
        rw [card_erase_of_mem hj, hWc]
        omega
      rw [key, sum_congr rfl hterm, sum_const, smul_eq_mul, hWc]
      exact exAL_ct_dfact_rec n hn1

/-- **The number of pairings.** A finite set `S` has `(|S| - 1)!!` perfect matchings if `|S|` is
even (with `(-1)!! = 1` for the empty set) and none if `|S|` is odd. -/
theorem exAL_card_matchingsOn {V : Type*} [Fintype V] [LinearOrder V] (S : Finset V) :
    (cubAI_matchingsOn S).card =
      if Even S.card then Nat.doubleFactorial (S.card - 1) else 0 :=
  exAL_ct_card_matchingsOn_aux S.card S rfl

/-- A set of `2k` points has `d_k = (2k-1)!!` pairings (tex l.4027). -/
theorem exAL_card_matchingsOn_dfact {V : Type*} [Fintype V] [LinearOrder V] (S : Finset V)
    (hS : Even S.card) : (cubAI_matchingsOn S).card = exAL_dfact (S.card / 2) := by
  rw [exAL_card_matchingsOn, exAL_dfact]
  simp only [hS, ↓reduceIte]
  have h := Nat.even_iff.mp hS
  congr 1
  omega

/-- A perfect matching of a finite set `S` has `|S| / 2` pairs. -/
theorem exAL_two_mul_card_matching {V : Type*} [Fintype V] [LinearOrder V] {S : Finset V}
    {M : Finset (Sym2 V)} (hM : M ∈ cubAI_matchingsOn S) : 2 * M.card = S.card := by
  obtain ⟨-, hdiag, hone⟩ := cubAI_cb_mem_matchingsOn.mp hM
  have h1 : ∑ i ∈ S, (M.filter fun e ↦ i ∈ e).card = S.card := by
    rw [sum_congr rfl hone, card_eq_sum_ones]
  have h2 : ∑ e ∈ M, (S.filter fun i ↦ i ∈ e).card = 2 * M.card := by
    rw [sum_congr rfl fun e he ↦ exAL_ct_card_filter_mem S (hdiag e he)
      fun x hx ↦ cubAI_cb_mem_of_mem hM he hx, sum_const, smul_eq_mul, mul_comm]
  rw [← h2, ← h1, exAL_ct_double_count]

/-- **Handshake lemma.** In a finite graph without loops the number of vertices of odd degree
is even. -/
theorem exAL_even_card_oddVertices {W : Type*} [Fintype W] [DecidableEq W]
    (A : Finset (Sym2 W)) (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    Even (univ.filter fun x : W ↦ Odd (A.filter fun e ↦ x ∈ e).card).card := by
  rw [← even_sum_iff_even_card_odd fun x : W ↦ (A.filter fun e ↦ x ∈ e).card,
    exAL_ct_double_count,
    sum_congr rfl fun e he ↦ exAL_ct_card_filter_mem univ (hA e he) fun x _ ↦ mem_univ x,
    sum_const, smul_eq_mul]
  exact even_two.mul_left _

end Ising3D
