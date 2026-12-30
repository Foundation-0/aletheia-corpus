import ForMathlib.Compatibility02.Lemmas

open Finset

namespace Shellsort

variable {V : Type} [LinearOrder V] [BoundedOrder V] {N g h t : ℕ} {y : Fin N → V}

variable (y) in
def extend (u : ℤ) : V := if u < 0 then ⊥ else if lt : u.toNat < N then y ⟨_, lt⟩ else ⊤

@[simp] theorem extend_val (u : Fin N) : extend y u.1 = y u := by grind [extend]

theorem extend_of_neg {u : ℤ} (neg : u < 0) : extend y u = ⊥ := by grind [extend]

theorem extend_of_le {u : ℤ} (le : N ≤ u) : extend y u = ⊤ := by grind [extend]

variable (g y) in
def Ordered : Prop := ∀ u, extend y u ≤ extend y (u + g)

theorem ordered_of_le (le : N ≤ g) : Ordered g y := fun u => by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [extend_of_neg neg]
  · simp [extend_of_le (show N ≤ u + g by omega)]

variable (h y) in
def pass (u : Fin N) : V := max (extend y (u.1 - h)) (min (y u) (extend y (u.1 + h)))

theorem extend_pass (u : ℤ) :
    extend (pass h y) u = max (extend y (u - h)) (min (extend y u) (extend y (u + h))) := by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [extend_of_neg neg, extend_of_neg (show u - h < 0 by omega)]
  obtain le | lt := le_or_gt (N : ℤ) u
  · simp [extend_of_le le, extend_of_le (show N ≤ u + h by omega)]
  obtain ⟨u, rfl⟩ : ∃ v : Fin N, v.1 = u := ⟨⟨u.toNat, by omega⟩, by simpa⟩
  simp [pass]

theorem Ordered.pass (ordered : Ordered g y) : Ordered g (pass h y) := fun u => by
  simp only [extend_pass, add_sub_right_comm, add_right_comm u g]
  gcongr <;> apply ordered

theorem ordered_pass_self (two : Ordered (2 * h) y) (three : Ordered (3 * h) y) :
    Ordered h (pass h y) := fun u => by
  have third : extend y (u - h) ≤ extend y (u + h) := by convert two (u - h) using 2; lia
  have fourth : extend y (u - h) ≤ extend y (u + h + h) := by convert three (u - h) using 2; lia
  rw [extend_pass, extend_pass, add_sub_cancel_right, max_comm]
  exact max_le_max (min_le_left ..) (le_min third fourth)

theorem map_pass (two : Ordered (2 * h) y) : univ.val.map (pass h y) = univ.val.map y := by
  let x := extend y
  have apart (u) : x (u - h) ≤ x (u + h) := by convert two (u - h) using 2; lia
  let partner (u : ℤ) := if x u < x (u - h) then u - h else if x (u + h) < x u then u + h else u
  have back (u) : partner (partner u) = u := by grind [apart (u - h), apart (u + h), apart u]
  have takes (u) : max (x (u - h)) (min (x u) (x (u + h))) = x (partner u) := by
    have := apart u
    simp only [partner]
    split_ifs <;> order
  have inside (u : Fin N) : ∃ v : Fin N, v.1 = partner u.1 := by
    have left (lt : x u.1 < x (u.1 - h)) : 0 ≤ u.1 - (h : ℤ) :=
      not_lt.1 fun neg => lt.ne_bot (extend_of_neg neg)
    have right (lt : x (u.1 + h) < x u.1) : u.1 + h < (N : ℤ) :=
      not_le.1 fun le => lt.ne_top (extend_of_le le)
    have : 0 ≤ partner u.1 ∧ partner u.1 < N := by
      simp only [partner]
      split_ifs with before after
      exacts [⟨left before, by omega⟩, ⟨by omega, right after⟩, by omega]
    exact ⟨⟨(partner u.1).toNat, by omega⟩, by simpa using this.1⟩
  choose π val using inside
  have involutive : π.Involutive := fun u => Fin.ext (Int.ofNat_inj.1 (by rw [val, val, back]))
  have swaps : pass h y = y ∘ involutive.toPerm := funext fun u => by
    simpa [x, ← val, pass] using takes u.1
  rw [swaps, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem exists_passes_of_closed {S : Finset ℕ}
    (closed : ∀ h ∈ S, 0 < h ∧ (2 * h < N → 2 * h ∈ S) ∧ (3 * h < N → 3 * h ∈ S)) :
    ∃ l : List ℕ, l.length = #S ∧ ∀ y : Fin N → V,
      (∀ h, (h < N → h ∈ S) → Ordered h (l.foldr pass y)) ∧
      univ.val.map (l.foldr pass y) = univ.val.map y := by
  induction S using induction_on_min with
  | empty => exact ⟨[], rfl, fun y => ⟨fun h far => ordered_of_le (by grind), rfl⟩⟩
  | insert h S least ih =>
    obtain ⟨l, length, sorts⟩ := ih (by grind)
    refine ⟨h :: l, by grind, fun y => ?_⟩
    obtain ⟨ordered, same⟩ := sorts y
    have two : Ordered (2 * h) (l.foldr pass y) := ordered _ (by grind)
    have three : Ordered (3 * h) (l.foldr pass y) := ordered _ (by grind)
    refine ⟨fun g hg => ?_, (map_pass two).trans same⟩
    obtain rfl | ne := eq_or_ne g h
    · exact ordered_pass_self two three
    · exact (ordered g (by grind)).pass

variable (V) in
theorem exists_passes_eq_sort (hN : N ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ y : Fin N → V, List.ofFn (l.foldr pass y) = (univ.val.map y).sort := by
  let S := (range t ×ˢ range t).image fun (a, e) => 2 ^ a * 3 ^ e
  have mem (a e) (lt : 2 ^ a * 3 ^ e < N) : 2 ^ a * 3 ^ e ∈ S := by
    have : 2 ^ (a + e) < 2 ^ t := by grw [pow_add, Nat.pow_le_pow_left (Nat.le_succ 2) e, lt, hN]
    exact mem_image.2 ⟨(a, e), by grind [Nat.pow_lt_pow_iff_right], rfl⟩
  have closed : ∀ h ∈ S, 0 < h ∧ (2 * h < N → 2 * h ∈ S) ∧ (3 * h < N → 3 * h ∈ S) := by
    refine forall_mem_image.2 fun (a, e) _ => ⟨by positivity, ?_, ?_⟩
    · simpa only [pow_succ', mul_assoc] using mem (a + 1) e
    · simpa only [pow_succ', mul_left_comm] using mem a (e + 1)
  obtain ⟨l, length, sorts⟩ := exists_passes_of_closed (V := V) closed
  have few : #S ≤ t ^ 2 := card_image_le.trans_eq (by simp [sq])
  refine ⟨l, by omega, fun y => ?_⟩
  obtain ⟨ordered, same⟩ := sorts y
  have increases : Monotone (l.foldr pass y) := fun u v le => by
    simpa using monotone_int_of_le_succ (ordered 1 (mem 0 0)) (Int.ofNat_le.2 le)
  rw [← same, Fin.univ_val_map, Multiset.coe_sort,
    List.mergeSort_eq_self _ increases.sortedLE_ofFn.pairwise]

end Shellsort
