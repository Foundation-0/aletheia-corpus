import ExtremalRamsey.Ramsey

/-!
# Several colours and Schur's theorem

Ramsey's theorem for any number of colours follows from the case of two colours by merging colours.
Colouring a pair by the colour of its difference turns a triangle in one colour into a solution of
`x + y = z` in one colour.
-/

namespace ExtremalRamsey

open Graph

/-- **Ramsey's theorem for `k` colours.** For all `k` and `m` there is an `N` such that every
colouring of the pairs of `N` points with `k` colours has `m` points whose pairs all have one colour. -/
theorem ramsey_multicolour (m : Nat) : ∀ k : Nat, ∃ N, ∀ c : Fin N → Fin N → Nat,
    (∀ x y, c x y = c y x) → (∀ x y, x ≠ y → c x y < k) →
      ∃ a, ∃ A : Fin N → Prop, card A = m ∧ ∀ x y, A x → A y → x ≠ y → c x y = a := by
  intro k
  induction k with
  | zero => exact ⟨2, fun c _ h => absurd (h 0 1 (by decide)) (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN⟩ := exists_arrows m M
    refine ⟨N, fun c hs hc => ?_⟩
    let G : Graph (Fin N) :=
      { adj := fun x y => !decide (x = y) && c x y == k
        symm := fun x y => by rw [hs x y, decide_eq_decide.2 (eq_comm (a := x) (b := y))]
        irrefl := fun x => by simp }
    rcases hN G with h | ⟨l, h1, h2⟩
    · obtain ⟨A, h1, h2⟩ := hasClique_iff_set.1 h
      exact ⟨k, A, h1, fun x y hx hy hne => by simpa [G, hne] using h2 x y hx hy hne⟩
    · -- no pair of `l` has colour `k`, so the induction hypothesis applies to `l`
      have hn : l.Nodup := h2.imp And.left
      let f : Fin M → Fin N := fun i => l[i.1]'(by rw [h1]; exact i.2)
      have hf : ∀ i j, f i = f j → i = j := fun i j e => Fin.ext (hn.getElem_inj.1 e)
      have hk : ∀ i j, i ≠ j → c (f i) (f j) < k := by
        intro i j hne
        have hne' : f i ≠ f j := fun e => hne (hf i j e)
        have h3 := rel_of_pairwise (fun x y h => ⟨h.1.symm, G.symm x y ▸ h.2⟩) h2 (f i) (f j)
          (List.getElem_mem _) (List.getElem_mem _) hne'
        have h4 : c (f i) (f j) ≠ k := by simpa [G, hne'] using h3.2
        have := hc _ _ hne'
        omega
      obtain ⟨a, A, h3, h4⟩ := hM (fun i j => c (f i) (f j)) (fun i j => hs _ _) hk
      refine ⟨a, fun y => ∃ i, A i ∧ f i = y, ?_, ?_⟩
      · rw [← h3]
        refine Nat.le_antisymm ?_ ?_
        · exact card_le_of_rel (fun y i => f i = y) (fun y ⟨i, hi, e⟩ => ⟨i, hi, e⟩)
            fun y y' i _ _ e e' => e.symm.trans e'
        · exact card_le_of_inj f (fun i hi => ⟨i, hi, rfl⟩) fun i j _ _ e => hf i j e
      · rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hne
        exact h4 i j hi hj fun e => hne (e ▸ rfl)

/-! ## Sum-free colourings -/

/-- The colouring `c` of `1, …, n` uses the colours `0, …, k-1` and has no solution of `x + y = z` in
one colour. The case `x = y` counts as a solution. -/
def SumFree (n k : Nat) (c : Nat → Nat) : Prop :=
  (∀ x, 1 ≤ x → x ≤ n → c x < k) ∧
    ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ n → ¬ (c x = c y ∧ c y = c (x + y))

theorem SumFree.mono {n m k : Nat} {c : Nat → Nat} (h : SumFree n k c) (hm : m ≤ n) : SumFree m k c :=
  ⟨fun x h1 h2 => h.1 x h1 (by omega), fun x y h1 h2 h3 => h.2 x y h1 h2 (by omega)⟩

/-- **Schur's theorem.** For every `k` there is an `N` such that every colouring of `1, …, N` with `k`
colours has `x + y = z` in one colour. -/
theorem schur (k : Nat) : ∃ N, ∀ c, ¬ SumFree N k c := by
  obtain ⟨N, hN⟩ := ramsey_multicolour 3 k
  refine ⟨N, fun c ⟨h1, h2⟩ => ?_⟩
  -- the distance of two points
  let d : Fin N → Fin N → Nat := fun x y => (x.1 - y.1) + (y.1 - x.1)
  obtain ⟨a, A, hA, h3⟩ := hN (fun x y => c (d x y)) (fun x y => congrArg c (Nat.add_comm _ _))
    fun x y hne => h1 _ (by have : x.1 ≠ y.1 := fun e => hne (Fin.ext e); simp only [d]; omega)
      (by have := x.2; have := y.2; simp only [d]; omega)
  -- three points in increasing order
  obtain ⟨l, hn, hl, hs⟩ := exists_list A
  rw [hA] at hl
  have sorted : ∃ x y z : Fin N, A x ∧ A y ∧ A z ∧ x.1 < y.1 ∧ y.1 < z.1 := by
    match l, hl with
    | [x, y, z], _ =>
      have hx := (hs x).1 (by simp)
      have hy := (hs y).1 (by simp)
      have hz := (hs z).1 (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff] at hn
      have h4 : x.1 ≠ y.1 := hn.1.1
      have h5 : x.1 ≠ z.1 := hn.1.2
      have h6 : y.1 ≠ z.1 := hn.2.1
      rcases Nat.lt_or_gt_of_ne h4 with g1 | g1 <;> rcases Nat.lt_or_gt_of_ne h5 with g2 | g2 <;>
        rcases Nat.lt_or_gt_of_ne h6 with g3 | g3
      · exact ⟨x, y, z, hx, hy, hz, g1, g3⟩
      · exact ⟨x, z, y, hx, hz, hy, g2, g3⟩
      · omega
      · exact ⟨z, x, y, hz, hx, hy, g2, g1⟩
      · exact ⟨y, x, z, hy, hx, hz, g1, g2⟩
      · omega
      · exact ⟨y, z, x, hy, hz, hx, g3, g2⟩
      · exact ⟨z, y, x, hz, hy, hx, g3, g1⟩
  obtain ⟨x, y, z, hx, hy, hz, h4, h5⟩ := sorted
  have e1 := h3 x y hx hy fun e => by rw [e] at h4; omega
  have e2 := h3 y z hy hz fun e => by rw [e] at h5; omega
  have e3 := h3 x z hx hz fun e => by rw [e] at h4; omega
  have hz' := z.2
  simp only [d] at e1 e2 e3
  rw [show x.1 - y.1 + (y.1 - x.1) = y.1 - x.1 by omega] at e1
  rw [show y.1 - z.1 + (z.1 - y.1) = z.1 - y.1 by omega] at e2
  rw [show x.1 - z.1 + (z.1 - x.1) = (y.1 - x.1) + (z.1 - y.1) by omega] at e3
  exact h2 (y.1 - x.1) (z.1 - y.1) (by omega) (by omega) (by omega) ⟨e1.trans e2.symm, e2.trans e3.symm⟩

/-- The Schur number `S(k)`: the largest `n` such that `1, …, n` has a sum-free colouring with `k`
colours. -/
noncomputable def schurNumber (k : Nat) : Nat := greatest fun n => ∃ c, SumFree n k c

/-- `1, …, n` has a sum-free colouring with `k` colours exactly when `n ≤ S(k)`. -/
theorem sumFree_iff {n k : Nat} : (∃ c, SumFree n k c) ↔ n ≤ schurNumber k := by
  obtain ⟨N, hN⟩ := schur k
  have h : IsGreatest (fun n => ∃ c, SumFree n k c) (schurNumber k) :=
    isGreatest_greatest (n₀ := 0) (b := N)
      ⟨fun _ => 0, fun x h1 h2 => by omega, fun x y h1 h2 h3 => by omega⟩
      fun n ⟨c, hc⟩ => Classical.byContradiction fun hn => hN c (hc.mono (by omega))
  exact ⟨fun hn => h.2 n hn, fun hn => let ⟨c, hc⟩ := h.1; ⟨c, hc.mono hn⟩⟩

theorem schur_eq {n k : Nat} {c : Nat → Nat} (h1 : SumFree n k c) (h2 : ∀ c, ¬ SumFree (n + 1) k c) :
    schurNumber k = n := by
  have h3 := sumFree_iff.1 ⟨c, h1⟩
  have h4 : ¬ n + 1 ≤ schurNumber k := fun h => let ⟨c, hc⟩ := sumFree_iff.2 h; h2 c hc
  omega

/-! ## Tests that can be evaluated -/

/-- The colour of `x` when the colours of `1, 2, …` are stored in a list. -/
def colourOf (l : List Nat) (x : Nat) : Nat := l.getD (x - 1) 0

/-- The test for a sum-free colouring. -/
def sumFreeB (n k : Nat) (c : Nat → Nat) : Bool :=
  allB n fun i => decide (c (i + 1) < k) &&
    allB i fun j => !(c (j + 1) == c (i - j) && c (i - j) == c (i + 1))

theorem sumFreeB_iff {n k : Nat} {c : Nat → Nat} : sumFreeB n k c = true ↔ SumFree n k c := by
  simp only [sumFreeB, allB_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_imp, beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · intro h
    refine ⟨fun x h1 h2 => ?_, fun x y h1 h2 h3 => ?_⟩
    · have := (h (x - 1) (by omega)).1
      rwa [Nat.sub_add_cancel h1] at this
    · have := (h (x + y - 1) (by omega)).2 (x - 1) (by omega)
      rw [Nat.sub_add_cancel h1, show x + y - 1 - (x - 1) = y by omega,
        Nat.sub_add_cancel (by omega)] at this
      exact fun h => this h.1 h.2
  · intro h i hi
    refine ⟨h.1 _ (by omega) (by omega), fun j hj h1 h2 => ?_⟩
    exact h.2 (j + 1) (i - j) (by omega) (by omega) (by omega)
      ⟨h1, by rw [show j + 1 + (i - j) = i + 1 by omega]; exact h2⟩

/-- Colour `c` may follow the history: no `x + y` equal to the new number has both parts in colour
`c`. The history lists the colours of `m, m-1, …, 1`, and the pairs are found by reading it in both
directions. -/
def mayFollow (prev : List Nat) (c : Nat) : Bool :=
  (prev.zip prev.reverse).all fun p => !(Nat.beq p.1 c && Nat.beq p.2 c)

/-- The backtracking search finds no sum-free colouring of `1, …, n` with `k` colours that starts with
the given colours, latest first. -/
def noSchur (n k : Nat) (start : List Nat) : Bool :=
  noPath (fun _ => List.range k) mayFollow (fun _ => true) (n - start.length) start

theorem getElem_history (ρ : Nat → Nat) : ∀ {n i : Nat} (h : i < (history ρ n).length),
    (history ρ n)[i] = ρ (n - 1 - i)
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, h => by
    have h1 : i < (history ρ n).length := by simpa [history] using h
    have := getElem_history ρ h1
    simp only [history, List.getElem_cons_succ, this]
    congr 1
    omega

theorem noSchur_sound {n k j : Nat} (hj : j ≤ n) (c : Nat → Nat)
    (h : noSchur n k (history (fun i => c (i + 1)) j) = true) : ¬ SumFree n k c := by
  rintro ⟨h1, h2⟩
  rw [noSchur, length_history] at h
  have := noPath_sound (n := n) (fun i => c (i + 1)) (fun i hi => List.mem_range.2 (h1 _ (by omega) (by omega)))
    (fun i hi => ?_) (n - j) j (by omega) h
  · cases this
  · refine List.all_eq_true.2 fun p hp => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj : j < i := by simpa [length_history] using hj
    rw [List.getElem_zip, List.getElem_reverse, getElem_history, getElem_history, Bool.not_eq_true',
      Bool.and_eq_false_imp]
    intro h3
    have h3 := Nat.eq_of_beq_eq_true h3
    refine Bool.eq_false_iff.2 fun h4 => ?_
    have h4 := Nat.eq_of_beq_eq_true h4
    simp only [length_history] at h4
    refine h2 (i - 1 - j + 1) (i - 1 - (i - 1 - j) + 1) (by omega) (by omega) (by omega) ⟨h3.trans h4.symm, ?_⟩
    rw [h4]
    congr 1
    omega

/-! ## Exact values -/

theorem schur_0 : schurNumber 0 = 0 :=
  schur_eq (c := fun _ => 0) ⟨fun x h1 h2 => by omega, fun x y h1 h2 h3 => by omega⟩
    fun c h => absurd (h.1 1 (by omega) (by omega)) (Nat.not_lt_zero _)

/-- `S(1) = 1`. -/
theorem schur_1 : schurNumber 1 = 1 :=
  schur_eq (c := colourOf [0]) (sumFreeB_iff.1 (by decide)) fun c => noSchur_sound (j := 0) (by omega) c
      (show noSchur 2 1 [] = true by decide +kernel)

/-- `S(2) = 4`, with the classes `{1, 4}` and `{2, 3}`. -/
theorem schur_2 : schurNumber 2 = 4 :=
  schur_eq (c := colourOf [0, 1, 1, 0]) (sumFreeB_iff.1 (by decide))
    fun c => noSchur_sound (j := 0) (by omega) c
      (show noSchur 5 2 [] = true by decide +kernel)

/-- With three colours, no colouring of `1, …, 14` is sum-free. The numbers `1` and `2` have different
colours because `1 + 1 = 2`. After renaming they are `0` and `1`, and the search starts there. -/
theorem schur_3_upper (c : Nat → Nat) : ¬ SumFree 14 3 c := by
  rintro ⟨h1, h2⟩
  have h3 : c 1 ≠ c 2 := fun e => h2 1 1 (by omega) (by omega) (by omega) ⟨rfl, e⟩
  let π : Nat → Nat := fun a => if a = c 1 then 0 else if a = c 2 then 1 else 2
  have hc1 := h1 1 (by omega) (by omega)
  have hc2 := h1 2 (by omega) (by omega)
  have hπ : ∀ a b, a < 3 → b < 3 → π a = π b → a = b := by
    intro a b ha hb e
    simp only [π] at e
    split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> omega
  refine noSchur_sound (n := 14) (k := 3) (j := 2) (by omega) (fun x => π (c x)) ?_
    ⟨fun x _ _ => ?_, fun x y hx hy hn => ?_⟩
  · have e1 : π (c 1) = 0 := by simp [π]
    have e2 : π (c 2) = 1 := by simp [π, h3.symm]
    show noSchur 14 3 [π (c 2), π (c 1)] = true
    rw [e1, e2]
    decide +kernel
  · simp only [π]
    split
    · omega
    · split <;> omega
  · rintro ⟨e1, e2⟩
    exact h2 x y hx hy hn ⟨hπ _ _ (h1 x hx (by omega)) (h1 y hy (by omega)) e1,
      hπ _ _ (h1 y hy (by omega)) (h1 _ (by omega) hn) e2⟩

/-- `S(3) = 13`, with the classes `{1, 4, 10, 13}`, `{2, 3, 11, 12}` and `{5, 6, 7, 8, 9}`. -/
theorem schur_3 : schurNumber 3 = 13 :=
  schur_eq (c := colourOf [0, 1, 1, 0, 2, 2, 2, 2, 2, 0, 1, 1, 0]) (sumFreeB_iff.1 (by decide +kernel))
    schur_3_upper

end ExtremalRamsey
