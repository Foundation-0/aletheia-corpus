import ForMathlib.Circuit.Local
import ForMathlib.Circuit.FirstOrder
import ForMathlib.Circuit.Shellsort
later_mathlib

open Finset Shellsort
open Fintype (card)
open scoped Fin.CommRing Fin.IntCast

namespace Circuit

variable {α V : Type} {ℓ k b s : ℕ} {σ : GrowthScale}

def place : Node k × Fin b ≃ Fin (b * 2 ^ k) := (Equiv.prodComm ..).trans finProdFinEquiv

theorem val_place (j : Node k) (i : Fin b) : (place (j, i)).1 = j.1 + 2 ^ k * i.1 := rfl

def flatten : (Node k → Fin b → V) ≃ (Fin (b * 2 ^ k) → V) :=
  (Equiv.curry ..).symm.trans (place.arrowCongr (.refl V))

theorem flatten_place (x : Node k → Fin b → V) (j i) : flatten x (place (j, i)) = x j i := by
  simp [flatten]

abbrev entries (x : Node k → Fin b → V) : Multiset V := univ.val.map x.uncurry

theorem map_flatten (x : Node k → Fin b → V) : univ.val.map (flatten x) = entries x := by
  rw [← Multiset.map_univ_val_equiv place, Multiset.map_map]
  exact Multiset.map_congr rfl fun (j, i) _ => flatten_place x j i

section
variable [LinearOrder V] [BoundedOrder V]

theorem extend_flatten (x : Node k → Fin b → V) (j : Node k) (i : ℤ) :
    extend (flatten x) (j.1 + 2 ^ k * i) = extend (x j) i := by
  have low : (j.1 : ℤ) < 2 ^ k := mod_cast j.2
  obtain above | nonneg := lt_or_ge i 0
  · rw [extend_of_neg above, extend_of_neg (by nlinarith)]
  obtain below | within := le_or_gt (b : ℤ) i
  · rw [extend_of_le below, extend_of_le (by push_cast; nlinarith)]
  obtain ⟨i, rfl⟩ : ∃ v : Fin b, v.1 = i := ⟨⟨i.toNat, by omega⟩, by simpa⟩
  simpa [val_place, flatten_place] using extend_val (y := flatten x) (u := place (j, i))

def fetch (δ : ℤ) (i : Fin b) : Node k × (Fin b → V) → V
  | (j, y) => if j.1 < 2 ^ k - (δ : Node k).1 then extend y (i.1 + δ / 2 ^ k)
      else extend y (i.1 + δ / 2 ^ k + 1)

theorem fetch_eq (x : Node k → Fin b → V) (δ : ℤ) (j : Node k) (i : Fin b) :
    fetch δ i (j, x (j + δ)) = extend (flatten x) ((place (j, i)).1 + δ) := by
  set r := (δ : Node k) with hr
  have divide : r.1 + 2 ^ k * (δ / 2 ^ k) = δ := by
    simp [hr, Fin.val_intCast, Int.emod_nonneg, Int.emod_add_mul_ediv]
  have node := Fin.val_add_eq_ite j r
  simp only [fetch, ← hr, ← extend_flatten, val_place]
  have hj := j.2
  have hr' := r.2
  clear_value r
  split_ifs at node ⊢ <;> congr 1 <;> first
    | exfalso; omega
    | have e : ((j + r).1 : ℤ) = j.1 + r.1 := by omega
      push_cast; linarith
    | have e : ((j + r).1 : ℤ) = j.1 + r.1 - (2 ^ k : ℕ) := by omega
      push_cast at e ⊢; linarith

def nodePass (d : ℕ) (x : Node k → Fin b → V) (j : Node k) (i : Fin b) : V :=
  let read (δ : ℤ) := fetch δ i (j, x (j + δ))
  max (read (-d)) (min (x j i) (read d))

theorem pass_flatten (d) (x : Node k → Fin b → V) : pass d (flatten x) = flatten (nodePass d x) :=
  funext <| place.surjective.forall.2 fun (j, i) => by
    simp only [Shellsort.pass, flatten_place, nodePass, fetch_eq, sub_eq_add_neg]

variable (V) in
theorem exists_foldr_nodePass_eq_iff (few : b ≤ 2 ^ k) : ∃ l : List ℕ, l.length ≤ 4 * k ^ 2 ∧
    ∀ x y : Node k → Fin b → V, l.foldr nodePass x = l.foldr nodePass y ↔
      entries x = entries y := by
  have places : b * 2 ^ k ≤ 2 ^ (k + k) := by grw [few, pow_add]
  obtain ⟨l, length, sorts⟩ := exists_passes_eq_sort V places
  refine ⟨l, by lia, fun x y => ?_⟩
  have sorted (x : Node k → Fin b → V) :
      List.ofFn (flatten (l.foldr nodePass x)) = (entries x).sort := by
    rw [← List.foldr_hom flatten pass_flatten, sorts, map_flatten]
  rw [← flatten.injective.eq_iff, ← List.ofFn_inj, sorted, sorted]
  exact (Function.LeftInverse.injective (Multiset.sort_eq · (· ≤ ·))).eq_iff

theorem hasCircuitOfLevel_fetch [HasCode V] (hk : k ≤ σ s) (short : size V ≤ σ s) (δ i) :
    HasCircuitOfLevel ℓ σ (s + 50) fun z : Node k × (Fin b → V) => fetch δ i z := by
  have reads (i s) : HasCircuitOfLevel ℓ σ s fun y : Fin b → V => extend y i := by
    unfold extend
    split_ifs <;> fun_prop
  unfold fetch
  first_order

end

theorem entries_map_eq_iff {x : Node k → Fin b → Option V} {f : V → V} :
    entries (fun j i => (x j i).map f) = entries x ↔
      (∑ j, items (x j)).map f = ∑ j, items (x j) := by
  let blanks : Multiset (Option V) := ∑ j, ∑ i, (x j i).elim {none} 0
  have split (g : V → V) :
      entries (fun j i => (x j i).map g) = ((∑ j, items (x j)).map g).map some + blanks := by
    rw [entries, ← Multiset.bind_singleton]
    simp only [blanks, items_eq_sum_singleton, Multiset.map_finsetSum, ← sum_add_distrib,
      ← Fintype.sum_prod_type']
    exact sum_congr rfl fun (j, i) _ => by cases h : x j i <;> simp [h]
  have same : entries x = (∑ j, items (x j)).map some + blanks := by simpa using split id
  rw [split, same, add_left_inj, Multiset.map_eq_map (Option.some_injective V)]

theorem forall_eq_foldr_drop_iff {D X : Type} {f : D → X → X} {l : List D} {x : X}
    (y : Fin (l.length + 1) → X) : (∀ c, y c = (l.drop c).foldr f x) ↔
      y (.last _) = x ∧ ∀ c : Fin l.length, y c.castSucc = f l[c] (y c.succ) := by
  have next (c : Fin l.length) : (l.drop c).foldr f x = f l[c] ((l.drop (c + 1)).foldr f x) :=
    congrArg _ (List.drop_eq_getElem_cons c.2)
  refine ⟨fun eq => by simp [eq, next], fun ⟨start, steps⟩ c => ?_⟩
  induction c using Fin.reverseInduction with
  | last => simpa
  | cast c ih => simp [steps, ih, next]

theorem exists_isLocal_map_sum_eq [HasCode α] [HasCode V] {m : Node k × α → Multiset V} {f : V → V}
    (listed : IsListed ℓ σ s b m) (easy : HasCircuitOfLevel ℓ σ s f) (hk : k ≤ σ s)
    (lines : b ≤ 2 ^ k) :
    ∃ (Ω : Type) (_ : HasCode Ω) (T : _) (run : (Node k → α) → Node k → Ω),
      size Ω ≤ 2 * ((4 * k ^ 2 + 1) * (b * (1 + size V))) ∧
      IsLocal ℓ σ (s + 400) (size Ω) (8 * k ^ 2) T ∧ ∀ x ω, (∀ j, T (Function.prod x ω) j) ↔
        (∑ j, m (j, x j)).map f = ∑ j, m (j, x j) ∧ ω = run x := by
  obtain ⟨short : size V ≤ σ s, few : b ≤ σ s, g, writes : HasCircuitOfLevel ℓ σ s g,
    base_data_eq_of_heq : ∀ z, items (g z) = m z⟩ := listed
  let start (e : Bool) (z i) := if e then g z i else (g z i).map f
  let := codeOrder (Option V)
  have := Fintype.ofFinite (Option V)
  let := Fintype.toBoundedOrder (Option V)
  obtain ⟨l, length : l.length ≤ 4 * k ^ 2, sorts⟩ := exists_foldr_nodePass_eq_iff (Option V) lines
  let n := l.length
  let Ω := Bool → Fin (n + 1) → Fin b → Option V
  let run (x : Node k → α) (j) : Ω := fun e c =>
    (l.drop c).foldr nodePass (fun j => start e (j, x j)) j
  have sorted_eq_iff (x) : (run x · false 0) = (run x · true 0) ↔
      (∑ j, m (j, x j)).map f = ∑ j, m (j, x j) :=
    calc _ ↔ entries (fun j i => (g (j, x j) i).map f) = entries fun j => g (j, x j) := sorts _ _
      _ ↔ _ := by simp only [entries_map_eq_iff, base_data_eq_of_heq]
  let δ (c : Fin n × Bool) : ℤ := if c.2 then l[c.1] else -l[c.1]
  let test := fun ((j, (x, y), got) : Node k × (α × Ω) × (Fin n × Bool → Ω)) =>
    y false 0 = y true 0 ∧ ∀ e, y e (.last n) = start e (j, x) ∧ ∀ (c : Fin n) i,
      y e c.castSucc i = max (fetch (-l[c]) i (j, got (c, false) e c.succ))
        (min (y e c.succ i) (fetch l[c] i (j, got (c, true) e c.succ)))
  let T (z : Node k → α × Ω) (j) : Prop := test (j, z j, fun c => (z (j + δ c)).2)
  have tests : HasCircuitOfLevel ℓ σ (s + 400) test := by
    have entry : size (Option V) ≤ σ (s + 1) := by level
    have fetches (δ) (i : Fin b) :=
      (hasCircuitOfLevel_fetch (ℓ := ℓ) (k := k) (by level) entry δ i).mono
    have stages : n ≤ σ (s + 10) := length.trans (by level)
    simp only [test, max_def_lt, min_def_lt]
    first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) entry, writes, easy]
  have isLocal : IsLocal ℓ σ (s + 400) (size Ω) (8 * k ^ 2) T := by
    let send (z : Node k × α × Ω) : Ω := z.2.2
    have sends : HasCircuitOfLevel ℓ σ (s + 400) send := .snd (.snd .id)
    have reads : card (Fin n × Bool) ≤ 8 * k ^ 2 := by simpa using by omega
    exact ⟨Ω, Fin n × Bool, _, _, (δ ·), send, test, le_rfl, reads, sends, tests, rfl⟩
  have size_le : size Ω ≤ 2 * ((4 * k ^ 2 + 1) * (b * (1 + size V))) := by
    grw [← length]
    simp [Ω, n]
  refine ⟨Ω, _, T, run, size_le, isLocal, fun x y => ?_⟩
  have eq_run_iff : y = run x ↔ ∀ e, (y · e (.last n)) = (fun j => start e (j, x j)) ∧
      ∀ c : Fin n, (y · e c.castSucc) = nodePass l[c] (y · e c.succ) :=
    calc y = run x ↔ ∀ e c, (y · e c) = (l.drop c).foldr nodePass fun j => start e (j, x j) :=
          ⟨by rintro rfl e c; rfl, fun eq => funext₃ fun j e c => congrFun (eq e c) j⟩
      _ ↔ _ := forall_congr' fun e => forall_eq_foldr_drop_iff (l := l) fun c => (y · e c)
  calc (∀ j, T (Function.prod x y) j)
    _ ↔ (y · false 0) = (y · true 0) ∧ y = run x := by
        rw [eq_run_iff]
        simp only [T, test, forall_and, funext_iff, forall_comm (α := Node k) (β := Fin n),
          forall_comm (α := Node k) (β := Bool)]
        rfl
    _ ↔ (∑ j, m (j, x j)).map f = ∑ j, m (j, x j) ∧ y = run x :=
        and_congr_left fun eq => eq ▸ sorted_eq_iff x

end Circuit
