import FiniteFieldsCyclotomy.Adjoin

/-!
# Orders, and cyclic groups of units

Every finite multiplicative subgroup of every field is cyclic. The proof counts elements by their
order: a polynomial `x^d - 1` has at most `d` roots, so there are at most `φ(d)` elements of order `d`,
and the totients of the divisors of `n` add up to `n`.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

/-! ## Orders -/

section Order

variable {R : Type u} [Ring R]

/-- `n` is the multiplicative order of `a`. -/
def IsOrder (a : R) (n : Nat) : Prop := 0 < n ∧ a ^ n = 1 ∧ ∀ m, 0 < m → a ^ m = 1 → n ≤ m

theorem exists_least {p : Nat → Prop} {n : Nat} (h : p n) : ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hk : ∃ k, p k ∧ k < n
    · obtain ⟨k, hk, hlt⟩ := hk; exact ih k hlt hk
    · exact ⟨n, h, fun k hp => Nat.not_lt.1 fun hlt => hk ⟨k, hp, hlt⟩⟩

theorem exists_order {a : R} {n : Nat} (hn : 0 < n) (h : a ^ n = 1) : ∃ m, IsOrder a m := by
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := exists_least (p := fun m => 0 < m ∧ a ^ m = 1) ⟨hn, h⟩
  exact ⟨m, h1, h2, fun k hk hk' => h3 k ⟨hk, hk'⟩⟩

/-- `a^m = 1` exactly when the order divides `m`. -/
theorem IsOrder.pow_eq_one_iff {a : R} {n : Nat} (h : IsOrder a n) (m : Nat) : a ^ m = 1 ↔ n ∣ m := by
  constructor
  · intro hm
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction
    intro h0
    have : a ^ (m % n) = 1 := by
      rw [← Nat.div_add_mod m n, Semiring.pow_add, pow_mul_eq, h.2.1, one_pow_eq, Semiring.one_mul] at hm
      exact hm
    have := h.2.2 _ (Nat.pos_of_ne_zero h0) this
    have := Nat.mod_lt m h.1
    omega
  · rintro ⟨k, rfl⟩; rw [pow_mul_eq, h.2.1, one_pow_eq]

theorem IsOrder.unique {a : R} {n m : Nat} (h : IsOrder a n) (h' : IsOrder a m) : n = m :=
  Nat.dvd_antisymm ((h.pow_eq_one_iff m).1 h'.2.1) ((h'.pow_eq_one_iff n).1 h.2.1)

end Order

section Field

variable {F : Type u} [Fld F]

theorem ne_zero_of_pow {a : F} {n : Nat} (hn : 0 < n) (h : a ^ n = 1) : a ≠ 0 := by
  rintro rfl
  rw [zero_pow_eq hn] at h
  exact DivRing.one_ne_zero h.symm

/-- Smaller powers of an element of order `n` are different. -/
theorem IsOrder.pow_inj {a : F} {n : Nat} (h : IsOrder a n) {i j : Nat} (hi : i < n) (hj : j < n)
    (e : a ^ i = a ^ j) : i = j := by
  have h0 := ne_zero_of_pow h.1 h.2.1
  have key : ∀ {i j : Nat}, i ≤ j → j < n → a ^ i = a ^ j → i = j := by
    intro i j hij hj e
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    rw [Semiring.pow_add] at e
    have : a ^ k = 1 := (mul_left_cancel (pow_ne_zero h0 i) ((Semiring.mul_one _).trans e)).symm
    have := Nat.eq_zero_of_dvd_of_lt ((h.pow_eq_one_iff k).1 this) (by omega)
    omega
  rcases Nat.le_total i j with hij | hij
  · exact key hij hj e
  · exact (key hij hi e.symm).symm

/-- The roots of `x^n - 1` are the powers of any element of order `n`. -/
theorem IsOrder.eq_pow {a : F} {n : Nat} (h : IsOrder a n) {b : F} (hb : b ^ n = 1) :
    ∃ i, i < n ∧ b = a ^ i := by
  apply Classical.byContradiction
  intro hn
  have hm := monicOf_X_pow_sub_one (R := F) h.1
  have hnd : ((List.range n).map fun i => a ^ i).Nodup :=
    nodup_map_of_inj List.nodup_range fun i j hi hj e => h.pow_inj (List.mem_range.1 hi) (List.mem_range.1 hj) e
  have hr : ∀ c : F, c ^ n = 1 → eval c (X ^ n - 1) = 0 := fun c hc => by
    rw [Hom.map_sub, Hom.map_pow, eval_X, hc, Hom.map_one]; grind
  have := roots_length_le (hm.ne_zero DivRing.one_ne_zero) hm.2 (l := b :: (List.range n).map fun i => a ^ i)
    (List.nodup_cons.2 ⟨fun hmem => ?_, hnd⟩) fun c hc => hr c ?_
  · rw [List.length_cons, List.length_map, List.length_range] at this; omega
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 hmem
    exact hn ⟨i, List.mem_range.1 hi, e.symm⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc
      rw [← pow_mul_eq, Nat.mul_comm, pow_mul_eq, h.2.1, one_pow_eq]

open Classical in
/-- At most `φ(d)` elements of a list without repetition have order `d`. -/
theorem order_count_le {G : List F} (hG : G.Nodup) (d : Nat) :
    (G.filter fun a => decide (IsOrder a d)).length ≤ totient d := by
  by_cases h : ∃ a, a ∈ G ∧ IsOrder a d
  · obtain ⟨a, _, ha⟩ := h
    have hsub : (G.filter fun a => decide (IsOrder a d)) ⊆
        ((List.range' 1 d).filter fun k => Nat.gcd k d == 1).map fun k => a ^ k := by
      intro b hb
      have hb := _root_.of_decide_eq_true (List.mem_filter.1 hb).2
      obtain ⟨i, hi, e⟩ := ha.eq_pow hb.2.1
      -- use the exponent `d` in place of `0`
      obtain ⟨j, h1, h2, e⟩ : ∃ j, 1 ≤ j ∧ j ≤ d ∧ b = a ^ j := by
        by_cases h0 : i = 0
        · exact ⟨d, ha.1, Nat.le_refl d, by rw [e, h0, ha.2.1, Semiring.pow_zero]⟩
        · exact ⟨i, by omega, by omega, e⟩
      refine List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), ?_⟩, e.symm⟩
      rw [beq_iff_eq]
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_left j d
      obtain ⟨m, hm⟩ := Nat.gcd_dvd_right j d
      have hg : 0 < Nat.gcd j d := Nat.gcd_pos_of_pos_right j ha.1
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hm; have := ha.1; omega
      have h3 : b ^ m = 1 := by
        rw [e, ← pow_mul_eq, ha.pow_eq_one_iff]
        exact ⟨c, by rw [hc, Nat.mul_right_comm, ← hm]⟩
      have h4 := hb.2.2 m hm0 h3
      apply Classical.byContradiction
      intro h5
      have : 2 * m ≤ Nat.gcd j d * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hf : (G.filter fun a => decide (IsOrder a d)).Nodup := hG.filter _
    have := hf.length_le_of_subset hsub
    rwa [List.length_map] at this
  · have : (G.filter fun a => decide (IsOrder a d)) = [] :=
      List.filter_eq_nil_iff.2 fun a ha hd => h ⟨a, ha, _root_.of_decide_eq_true hd⟩
    rw [this]; exact Nat.zero_le _

/-- In a finite set of nonzero elements closed under products, `a^n = 1` for the size `n`. -/
theorem pow_length_eq_one {G : List F} (hG : G.Nodup) (h0 : ∀ a, a ∈ G → a ≠ 0)
    (hmul : ∀ a b, a ∈ G → b ∈ G → a * b ∈ G) {a : F} (ha : a ∈ G) : a ^ G.length = 1 := by
  have hnd : (G.map fun b => a * b).Nodup := nodup_map_of_inj hG fun x y _ _ e => mul_left_cancel (h0 a ha) e
  have hsub : ∀ x, x ∈ G.map (fun b => a * b) → x ∈ G := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hmul a b ha hb
  have hp : (G.map fun b => a * b).Perm G := (List.perm_ext_iff_of_nodup hnd hG).2 fun x =>
    ⟨hsub x, subset_of_length_le hnd hsub (by rw [List.length_map]; exact Nat.le_refl _) x⟩
  have h1 := lprod_perm hp fun x => x
  rw [lprod_map, lprod_mul, lprod_const] at h1
  have h2 : lprod G (fun x => x) ≠ 0 := by
    have : ∀ l : List F, (∀ a, a ∈ l → a ≠ 0) → lprod l (fun x => x) ≠ 0 := by
      intro l
      induction l with
      | nil => exact fun _ => DivRing.one_ne_zero
      | cons b l ih => exact fun h => mul_ne_zero (h b (.head _)) (ih fun a ha => h a (.tail _ ha))
    exact this G h0
  exact mul_right_cancel h2 (h1.trans (Semiring.one_mul _).symm)

/-- **Every finite multiplicative subgroup of every field is cyclic.** The subgroup is given by the
list `G` of its elements; it contains `1` and is closed under products, and then it is also closed
under inverses. -/
theorem finite_subgroup_cyclic {G : List F} (hG : G.Nodup) (h1 : (1 : F) ∈ G) (h0 : ∀ a, a ∈ G → a ≠ 0)
    (hmul : ∀ a b, a ∈ G → b ∈ G → a * b ∈ G) :
    ∃ g, g ∈ G ∧ IsOrder g G.length ∧ ∀ a, a ∈ G ↔ ∃ k, k < G.length ∧ a = g ^ k := by
  classical
  have hn : 0 < G.length := List.length_pos_of_mem h1
  have hpow : ∀ a, a ∈ G → a ^ G.length = 1 := fun a ha => pow_length_eq_one hG h0 hmul ha
  have hex : ∀ a, a ∈ G → ∃ m, IsOrder a m := fun a ha => exists_order hn (hpow a ha)
  let o : F → Nat := fun a => if h : ∃ m, IsOrder a m then h.choose else 0
  have ho : ∀ a, a ∈ G → IsOrder a (o a) := fun a ha => by
    have h := hex a ha
    simp only [o, h, ↓reduceDIte]; exact h.choose_spec
  have h2 := length_eq_lsum G o (divisors G.length) (nodup_divisors _) fun a ha =>
    mem_divisors.2 ⟨hn, ((ho a ha).pow_eq_one_iff _).1 (hpow a ha)⟩
  have h3 : ∀ d, (G.filter fun a => o a == d) = G.filter fun a => decide (IsOrder a d) := fun d =>
    List.filter_congr fun a ha => by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact ⟨fun e => e ▸ ho a ha, fun h => (ho a ha).unique h⟩
  rw [lsum_congr fun d _ => congrArg List.length (h3 d), lsum_divisors hn] at h2
  have h4 := lsum_mono (l := properDivisors G.length) fun d _ => order_count_le hG d
  have h5 := sum_totient G.length
  rw [lsum_divisors hn] at h5
  have h6 := totient_pos hn
  have h7 : 0 < (G.filter fun a => decide (IsOrder a G.length)).length := by
    have e2 : G.length = (G.filter fun a => decide (IsOrder a G.length)).length +
      lsum (properDivisors G.length) fun d => (G.filter fun a => decide (IsOrder a d)).length := h2
    have e5 : totient G.length + lsum (properDivisors G.length) totient = G.length := h5
    omega
  obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos h7
  have hg := List.mem_filter.1 hg
  have hord : IsOrder g G.length := _root_.of_decide_eq_true hg.2
  have hclosed : ∀ k : Nat, g ^ k ∈ G := fun k => by
    induction k with
    | zero => rw [Semiring.pow_zero]; exact h1
    | succ k ih => rw [Semiring.pow_succ]; exact hmul _ _ ih hg.1
  exact ⟨g, hg.1, hord, fun a => ⟨fun ha => hord.eq_pow (hpow a ha), fun ⟨k, _, e⟩ => e ▸ hclosed k⟩⟩

variable [Fintype F]

open Classical in
/-- The nonzero elements of a finite field. -/
noncomputable def unitList (F : Type u) [Fld F] [Fintype F] : List F :=
  (Fintype.elems (α := F)).filter fun a => decide (a ≠ 0)

theorem mem_unitList {a : F} : a ∈ unitList F ↔ a ≠ 0 := by
  classical
  rw [unitList, List.mem_filter, decide_eq_true_iff]; exact ⟨And.right, fun h => ⟨Fintype.complete a, h⟩⟩

theorem nodup_unitList : (unitList F).Nodup := Fintype.nodup.filter _

theorem length_unitList : (unitList F).length + 1 = size F := by
  have h1 := card_erase (s := fun _ : F => True) (a := 0) trivial
  rw [card_univ] at h1
  rw [← h1, card_eq_length nodup_unitList fun x => ?_]
  rw [mem_unitList]; exact ⟨fun h => ⟨trivial, h⟩, And.right⟩

/-- **The nonzero elements of a finite field are the powers of one element** of order `|F| - 1`. -/
theorem exists_primitive (F : Type u) [Fld F] [Fintype F] :
    ∃ g : F, IsOrder g (size F - 1) ∧ ∀ a : F, a ≠ 0 → ∃ k, k < size F - 1 ∧ a = g ^ k := by
  obtain ⟨g, _, h1, h2⟩ := finite_subgroup_cyclic (nodup_unitList (F := F))
    (mem_unitList.2 DivRing.one_ne_zero) (fun a ha => mem_unitList.1 ha)
    fun a b ha hb => mem_unitList.2 (mul_ne_zero (mem_unitList.1 ha) (mem_unitList.1 hb))
  have e : (unitList F).length = size F - 1 := by have := length_unitList (F := F); omega
  rw [e] at h1 h2
  exact ⟨g, h1, fun a ha => (h2 a).1 (mem_unitList.2 ha)⟩

theorem size_ge_two (F : Type u) [Fld F] [Fintype F] : 2 ≤ size F := by
  have := length_unitList (F := F)
  have := List.length_pos_of_mem (mem_unitList.2 (DivRing.one_ne_zero (D := F)))
  omega

/-- Every element of a field with `q` elements satisfies `a^q = a`. -/
theorem pow_size (a : F) : a ^ size F = a := by
  by_cases h : a = 0
  · subst h; exact zero_pow_eq (by have := size_ge_two F; omega)
  · have h1 := pow_length_eq_one (nodup_unitList (F := F)) (fun a ha => mem_unitList.1 ha)
      (fun a b ha hb => mem_unitList.2 (mul_ne_zero (mem_unitList.1 ha) (mem_unitList.1 hb))) (mem_unitList.2 h)
    rw [← length_unitList, Semiring.pow_succ, h1, Semiring.one_mul]

end Field

end FiniteFieldsCyclotomy
