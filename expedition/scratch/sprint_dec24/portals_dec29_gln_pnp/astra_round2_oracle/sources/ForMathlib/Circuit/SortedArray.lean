import ForMathlib.Circuit.Code

open Finset

namespace Circuit

variable {T : Type} [LinearOrder T] {n a : ℕ} {y : Fin n → Option T}

def IsBefore (u v : Option T) : Prop := ∀ b ∈ v, ∃ a ∈ u, a < b

instance : IsTrans (Option T) IsBefore := ⟨by grind [IsBefore]⟩

theorem forall_isBefore_iff :
    (∀ p q, p < q → IsBefore (y p) (y q)) ↔ ∃ M : Finset T, #M ≤ n ∧ y = places n M.sort := by
  constructor
  ·
    intro increasing
    obtain ⟨l, short, rfl⟩ := exists_places_eq (y := y) fun p q lt filled =>
      (increasing p q lt _ (Option.get_mem filled)).elim fun _ h => Option.isSome_of_mem h.1
    have sorted : l.Pairwise (· < ·) := List.pairwise_iff_getElem.2 fun p q hp hq lt => by
      simpa [IsBefore, places, hp, hq] using increasing ⟨p, by omega⟩ ⟨q, by omega⟩ lt
    have eq : l.toFinset.sort = l := (List.toFinset_sort _ sorted.nodup).2 (sorted.imp le_of_lt)
    exact ⟨l.toFinset, l.toFinset_card_le.trans short, by rw [eq]⟩
  ·
    rintro ⟨M, -, rfl⟩ p q lt b hb
    obtain ⟨within, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    have filled : p < M.sort.length := (Fin.lt_def.1 lt).trans within
    have smaller : M.sort[p] < M.sort[q] :=
      M.sortedLT_sort.strictMono_get (a := ⟨_, _⟩) (b := ⟨_, _⟩) lt
    exact ⟨_, List.getElem?_eq_getElem filled, smaller⟩

@[mk_iff] structure PassesNeighbourTest (mates : T → Multiset T) (last : Prop) (u v : Option T) :
    Prop where
  blank : last → u = none
  before : ¬last → IsBefore u v
  outside : ∀ t, t ∈ u ∨ t ∈ v → ∀ w ∈ mates t, (∃ a ∈ u, w ≤ a) ∨ ∃ b ∈ v, b ≤ w

theorem forall_passesNeighbourTest_iff {mates : T → Multiset T}
    (convex : ∀ t, ∀ w ∈ mates t, ∀ u ∈ Set.uIcc t w, w ∈ mates u) [NeZero n] :
    (∀ p, PassesNeighbourTest mates (p + 1 = 0) (y p) (y (p + 1))) ↔
      ∃ M : Finset T, #M < n ∧ (∀ t ∈ M, ∀ w ∈ mates t, w ∈ M) ∧ y = places n M.sort := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  have last_iff (p : Fin (n + 1)) : p + 1 = 0 ↔ p = .last n := by
    rw [← Fin.last_add_one, add_left_inj]
  have next (p q : Fin (n + 1)) (lt : q < p + 1) : q ≤ p := by grind [Fin.val_add_one]
  have mem (M : Finset T) (le : #M ≤ n + 1) (t) : t ∈ M ↔ ∃ q, t ∈ places (n + 1) M.sort q := by
    simp [← mem_items_iff, items_places, le]
  have le_of (increasing : ∀ p q, p < q → IsBefore (y p) (y q)) {p q b} (le : p ≤ q)
      (hb : b ∈ y q) : ∃ a ∈ y p, a ≤ b := by
    obtain rfl | lt := le.eq_or_lt
    · exact ⟨b, hb, le_rfl⟩
    · exact (increasing p q lt b hb).imp fun _ => .imp_right le_of_lt
  simp only [last_iff]
  constructor
  · intro passes
    have increasing (p q) (lt : p < q) : IsBefore (y p) (y q) :=
      (Fin.liftFun_iff_succ IsBefore).2
        (fun p => by simpa using (passes p.castSucc).before p.castSucc_ne_last) lt
    have blank : y (.last n) = none := (passes _).blank rfl
    obtain ⟨M, le, eq⟩ := forall_isBefore_iff.1 increasing
    refine ⟨M, by simpa [eq, Nat.lt_succ_iff] using blank, fun t ht w mate => ?_, eq⟩
    rw [mem M le, ← eq] at ht ⊢
    obtain ⟨q, hq⟩ := ht
    by_contra absent
    obtain ⟨p, above, first⟩ :=
      wellFounded_lt.has_min {p | ¬∃ a ∈ y p, a < w} ⟨.last n, by simp [blank]⟩
    obtain ⟨p, rfl⟩ := add_right_surjective 1 p
    have below : p + 1 = 0 ∧ y p = none ∨ ∃ a ∈ y p, a < w := by
      obtain rfl | lt := p.le_last.eq_or_lt
      · simp [blank]
      · exact .inr (by_contra fun not => first p not (Fin.lt_add_one_iff.2 lt))
    obtain ⟨u, near, between⟩ : ∃ u, (u ∈ y p ∨ u ∈ y (p + 1)) ∧ u ∈ Set.uIcc t w := by
      obtain after | before := le_or_gt (p + 1) q
      · obtain ⟨b, hb, le⟩ := le_of increasing after hq
        exact ⟨b, .inr hb, by grind [Set.mem_uIcc]⟩
      · obtain ⟨a, ha, small⟩ := below.resolve_left (by grind)
        obtain ⟨b, hb, le⟩ := le_of increasing (next p q before) ha
        exact ⟨a, .inl ha, by grind [Set.mem_uIcc]⟩
    have outside : (∃ a ∈ y p, w ≤ a) ∨ ∃ b ∈ y (p + 1), b ≤ w :=
      (passes p).outside u near w (convex t w mate u between)
    grind
  · rintro ⟨M, few, closed, eq⟩ p
    have increasing := forall_isBefore_iff.2 ⟨M, few.le, eq⟩
    have before (ne : p ≠ .last n) : IsBefore (y p) (y (p + 1)) :=
      increasing _ _ (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 ne))
    refine ⟨fun last => by simpa [last, eq, Nat.lt_succ_iff] using few, before,
      fun t near w mate => ?_⟩
    simp only [mem M few.le, ← congrFun eq] at closed
    obtain ⟨q, hq⟩ := closed t (by grind) w mate
    obtain after | earlier := le_or_gt (p + 1) q
    · exact .inr (le_of increasing after hq)
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ y p := by grind [IsBefore]
      obtain ⟨b, hb, le⟩ := le_of increasing (next p q earlier) ha
      exact .inl ⟨a, ha, Option.mem_unique hb hq ▸ le⟩

@[mk_iff] structure IsBlock (mates : T → Multiset T) [NeZero n] (j : Fin n)
    (m : Fin (a + 1) → Option T) (next : Option T) : Prop where
  inside (i : Fin a) : PassesNeighbourTest mates False (m i.castSucc) (m i.succ)
  across : PassesNeighbourTest mates (j + 1 = 0) (m (.last a)) next

open Classical in
theorem sum_isBlock [Fintype T] [NeZero n] {A : Type} [AddCommMonoid A] {mates : T → Multiset T}
    (convex : ∀ t, ∀ w ∈ mates t, ∀ u ∈ Set.uIcc t w, w ∈ mates u) (f : Multiset T → A) :
    ∑ ω : Fin n → Fin (a + 1) → Option T with ∀ j, IsBlock mates j (ω j) (ω (j + 1) 0),
        f (∑ j, items (ω j)) =
      ∑ M : Finset T with #M < n * (a + 1) ∧ ∀ t ∈ M, ∀ w ∈ mates t, w ∈ M, f M.1 := by
  let e : Fin n × Fin (a + 1) ≃ Fin (n * (a + 1)) := finProdFinEquiv
  have val (j i) : (e (j, i) : ℕ) = i + (a + 1) * j := rfl
  have inside (j) (i : Fin a) : e (j, i.castSucc) + 1 = e (j, i.succ) := by
    have succ : (e (j, i.castSucc) : ℕ) + 1 = e (j, i.succ) := by simp [val, add_right_comm]
    exact Fin.ext ((Fin.val_add_one_of_lt' (succ.trans_lt (Fin.is_lt _))).trans succ)
  have across (j) : e (j, .last a) + 1 = e (j + 1, 0) := Fin.ext <|
    calc (e (j, .last a) + 1).val
      _ = (a + (a + 1) * j + 1) % (n * (a + 1)) := by simp [val, Fin.val_add]
      _ = (a + 1) * (j + 1) % ((a + 1) * n) := by ring_nf
      _ = (a + 1) * ((j + 1) % n) := Nat.mul_mod_mul_left ..
      _ = e (j + 1, 0) := by simp [val, Fin.val_add]
  have zero (u) : e u = 0 ↔ u = (0, 0) := e.injective.eq_iff' rfl
  let join := (Equiv.curry ..).symm.trans (e.arrowCongr (.refl (Option T)))
  have entry (ω j i) : join ω (e (j, i)) = ω j i := by simp [join]
  let Passes (y : Fin (n * (a + 1)) → Option T) (p) :=
    PassesNeighbourTest mates (p + 1 = 0) (y p) (y (p + 1))
  have block (ω j) :
      IsBlock mates j (ω j) (ω (j + 1) 0) ↔ ∀ i, Passes (join ω) (e (j, i)) := by
    rw [isBlock_iff, Fin.forall_fin_succ']
    simp [Passes, inside, across, entry, zero]
  trans ∑ y with ∀ p, Passes y p, f (items y)
  · refine sum_equiv join (fun ω => ?_) fun ω _ => ?_
    · simp only [mem_filter_univ, block, e.surjective.forall, Prod.forall]
    · simp only [items_eq_sum_singleton, ← e.sum_comp, Fintype.sum_prod_type, entry]
  have entries (M : Finset T) (few : #M < n * (a + 1)) :
      items (places (n * (a + 1)) M.sort) = M.1 := by
    rw [items_places (by simpa using few.le), M.sort_eq]
  refine .symm (sum_bij (fun M _ => places _ M.sort) ?mem ?injective ?onto ?terms) <;>
    simp only [mem_filter_univ, Passes, forall_passesNeighbourTest_iff convex]
  case mem => exact fun M ⟨few, closed⟩ => ⟨M, few, closed, rfl⟩
  case injective =>
    intro M hM M' hM' eq
    rw [← val_inj, ← entries M hM.1, eq, entries M' hM'.1]
  case onto => exact fun y ⟨M, few, closed, eq⟩ => ⟨M, ⟨few, closed⟩, eq.symm⟩
  case terms => exact fun M hM => by rw [entries M hM.1]

end Circuit
