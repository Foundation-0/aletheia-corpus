import ExtremalRamsey.Graph

/-!
# Searches that the kernel can run

Bit masks, a clique search and a small backtracking search, each with the theorem that links the
Boolean result to a statement about all graphs or all colourings.
-/

namespace ExtremalRamsey

universe u

/-! ## Bit masks -/

/-- Bit `i` of a number. -/
def bit (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 i)) 2) 1

theorem bit_eq (m i : Nat) : bit m i = (m / 2 ^ i % 2 == 1) := rfl

/-- The number whose bit `i` is `p i` for `i < n`. -/
def maskOf (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maskOf p n + bif p n then 2 ^ n else 0

theorem maskOf_lt (p : Nat → Bool) : ∀ n, maskOf p n < 2 ^ n
  | 0 => Nat.one_pos
  | n + 1 => by
    have := maskOf_lt p n
    rw [maskOf, Nat.pow_succ]
    cases p n <;> simp <;> omega

theorem maskOf_congr {p q : Nat → Bool} : ∀ {n}, (∀ i, i < n → p i = q i) → maskOf p n = maskOf q n
  | 0, _ => rfl
  | n + 1, h => by rw [maskOf, maskOf, h n (by omega), maskOf_congr fun i hi => h i (by omega)]

theorem bit_of_lt {m i : Nat} (h : m < 2 ^ i) : bit m i = false := by
  simp [bit_eq, Nat.div_eq_of_lt h]

theorem bit_add_pow {m n i : Nat} (h : i < n) : bit (m + 2 ^ n) i = bit m i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e : 2 ^ (i + d + 1) = 2 ^ i * (2 * 2 ^ d) := by
    rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
  rw [bit_eq, bit_eq, e, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]

theorem bit_maskOf (p : Nat → Bool) : ∀ n i, bit (maskOf p n) i = (decide (i < n) && p i)
  | 0, i => by simp [maskOf, bit_eq]
  | n + 1, i => by
    rw [maskOf]
    rcases Nat.lt_trichotomy i n with h | h | h
    · have hi : bit (maskOf p n) i = p i := by rw [bit_maskOf p n i]; simp [h]
      have hd : decide (i < n + 1) = true := decide_eq_true (by omega)
      rw [hd, Bool.true_and, ← hi]
      cases p n
      · rfl
      · exact bit_add_pow h
    · subst h
      have := maskOf_lt p i
      have hp : 0 < 2 ^ i := Nat.pow_pos (by omega)
      cases hpi : p i
      · simp [bit_eq, Nat.div_eq_of_lt this]
      · simp [bit_eq, Nat.add_div_right _ hp, Nat.div_eq_of_lt this]
    · refine (bit_of_lt (m := maskOf p (n + 1)) (i := i) ?_).trans ?_
      · exact Nat.lt_of_lt_of_le (maskOf_lt p (n + 1)) (Nat.pow_le_pow_right (by omega) h)
      · simp; omega

theorem bit_and (x y i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by
  have h : ∀ m, bit m i = m.testBit i := fun m => by
    rw [Nat.testBit_eq_decide_div_mod_eq, bit_eq, Bool.eq_iff_iff]; simp
  rw [h, h, h, Nat.testBit_and]

/-- The low bits of a mask are the mask of a shorter range. -/
theorem maskOf_mod (p : Nat → Bool) {m : Nat} : ∀ {n}, m ≤ n → maskOf p n % 2 ^ m = maskOf p m := by
  intro n h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.mod_eq_of_lt (maskOf_lt p m)
  | succ d ih =>
    rw [← Nat.add_assoc, maskOf]
    cases p (m + d)
    · exact ih
    · show (maskOf p (m + d) + 2 ^ (m + d)) % 2 ^ m = _
      rw [Nat.pow_add, Nat.add_mul_mod_self_left]
      exact ih

/-! ## Graphs given by a function on numbers -/

/-- The graph on `Fin n` in which `i` and `j` are adjacent when `a i j` or `a j i` holds. -/
def ofFn (n : Nat) (a : Nat → Nat → Bool) : Graph (Fin n) where
  adj i j := i.1 != j.1 && (a i.1 j.1 || a j.1 i.1)
  symm i j := by rw [Bool.or_comm, bne, bne, BEq.comm]
  irrefl i := by simp

/-- The function `a` describes the graph `G`. -/
def Describes {n : Nat} (a : Nat → Nat → Bool) (G : Graph (Fin n)) : Prop := ∀ i j, G.adj i j = a i.1 j.1

/-- Twice the number of edges, evaluated. -/
def degSum (n : Nat) (a : Nat → Nat → Bool) : Nat := ((List.range n).map fun i => countB n (a i)).sum

theorem deg_eq {n : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G) (i : Fin n) :
    G.deg i = countB n (a i.1) := by
  rw [← card_fin]
  exact card_congr fun j => by rw [h]

theorem edges_eq {n : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G) :
    2 * G.edges = degSum n a := by
  rw [← G.handshake, sum_congr (deg_eq h), sum_fin n fun i => countB n (a i)]
  rfl

/-! ## Clique search -/

/-- The search finds no list of `k` further vertices from `cands` that are pairwise related and
related to all members of `chosen`. -/
def noClique (a : Nat → Nat → Bool) : List Nat → List Nat → Nat → Bool
  | _, _, 0 => false
  | [], _, _ + 1 => true
  | v :: rest, chosen, k + 1 =>
    (!chosen.all (a v) || noClique a rest (v :: chosen) k) && noClique a rest chosen (k + 1)

theorem noClique_sound {a : Nat → Nat → Bool} :
    ∀ (cands chosen : List Nat) (k : Nat), noClique a cands chosen k = true →
      ∀ l : List Nat, l.Nodup → l.length = k → (∀ x, x ∈ l → x ∈ cands) →
        (∀ x y, x ∈ l → y ∈ chosen → a x y = true) → ¬ ∀ x y, x ∈ l → y ∈ l → x ≠ y → a x y = true := by
  intro cands
  induction cands with
  | nil =>
    intro chosen k h l _ hk hc _ _
    cases k with
    | zero => cases h
    | succ k => cases l with
      | nil => cases hk
      | cons x l => exact absurd (hc x (.head _)) List.not_mem_nil
  | cons v rest ih =>
    intro chosen k h l hn hk hc hch hp
    cases k with
    | zero => cases h
    | succ k =>
      rw [noClique, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      by_cases hv : v ∈ l
      · rcases h.1 with h1 | h1
        · have : chosen.all (a v) = true := List.all_eq_true.2 fun y hy => hch v y hv hy
          rw [this] at h1; cases h1
        · have hm : ∀ x, x ∈ l.erase v ↔ x ≠ v ∧ x ∈ l := fun x => hn.mem_erase_iff
          refine ih (v :: chosen) k h1 (l.erase v) (hn.erase v)
            (by rw [List.length_erase_of_mem hv]; omega) (fun x hx => ?_) (fun x y hx hy => ?_)
            fun x y hx hy => hp x y ((hm x).1 hx).2 ((hm y).1 hy).2
          · exact (List.mem_cons.1 (hc x ((hm x).1 hx).2)).resolve_left ((hm x).1 hx).1
          · cases hy with
            | head => exact hp x v ((hm x).1 hx).2 hv ((hm x).1 hx).1
            | tail _ hy => exact hch x y ((hm x).1 hx).2 hy
      · exact ih chosen (k + 1) h.2 l hn hk
          (fun x hx => (List.mem_cons.1 (hc x hx)).resolve_left fun e => hv (e ▸ hx)) hch hp

/-- An unsuccessful search proves that the graph has no `K_k`. -/
theorem not_hasClique {n k : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G)
    (hc : noClique (fun x y => decide (x < n) && decide (y < n) && a x y) (List.range n) [] k = true) :
    ¬ G.HasClique k := by
  rintro ⟨l, h1, h2⟩
  refine noClique_sound _ _ _ hc (l.map Fin.val)
    (nodup_map_of_inj (Graph.nodup_of_clique h2) fun _ _ _ _ e => Fin.ext e) (by simp [h1])
    (fun x hx => ?_) (fun _ _ _ hy => absurd hy List.not_mem_nil) fun x y hx hy hne => ?_
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 i.2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have := Graph.rel_of_pairwise (fun _ _ h => G.adj_symm h) h2 i j hi hj fun e => hne (e ▸ rfl)
    rw [h] at this
    simp [this]

/-- The function that describes the complement. -/
def coAdj (a : Nat → Nat → Bool) (i j : Nat) : Bool := i != j && !a i j

theorem describes_compl {n : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G) :
    Describes (coAdj a) G.compl := fun i j => by
  have : decide (i = j) = (i.1 == j.1) := by
    rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
  simp [Graph.compl, coAdj, h i j, bne, this]

/-- An unsuccessful search in the complement proves that there are no `k` independent vertices. -/
theorem not_hasIndep {n k : Nat} {a : Nat → Nat → Bool} {G : Graph (Fin n)} (h : Describes a G)
    (hc : noClique (fun x y => decide (x < n) && decide (y < n) && coAdj a x y) (List.range n) [] k = true) :
    ¬ G.HasIndep k := by
  rw [Graph.hasIndep_iff_compl]
  exact not_hasClique (describes_compl h) hc

/-! ## Backtracking -/

/-- The values `ρ (n-1), …, ρ 0`, latest first. -/
def history (ρ : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => ρ n :: history ρ n

/-- Apply `f` to the evaluated number. The case split makes the kernel compute `m` once. -/
def force {α : Type u} (m : Nat) (f : Nat → α) : α :=
  match m with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

theorem force_eq {α : Type u} (m : Nat) (f : Nat → α) : force m f = f m := by cases m <;> rfl

/-- Extend a history by `n` values from `cands`, a list that may depend on the history. A value is tried only when `ok` allows it. The
result is `true` when no complete history passes the test `final`. -/
def noPath (cands : List Nat → List Nat) (ok : List Nat → Nat → Bool) (final : List Nat → Bool) :
    Nat → List Nat → Bool
  | 0, prev => !final prev
  | n + 1, prev => (cands prev).all fun c => force c fun c =>
      !ok prev c || noPath cands ok final n (c :: prev)

/-- If the search that starts from the first `k` values of `ρ` fails, then `ρ` breaks some test. -/
theorem noPath_sound {cands : List Nat → List Nat} {ok : List Nat → Nat → Bool} {final : List Nat → Bool}
    {n : Nat} (ρ : Nat → Nat) (h1 : ∀ i, i < n → ρ i ∈ cands (history ρ i))
    (h2 : ∀ i, i < n → ok (history ρ i) (ρ i) = true) : ∀ m k, m + k = n →
    noPath cands ok final m (history ρ k) = true → final (history ρ n) = false := by
  intro m
  induction m with
  | zero =>
    intro k e h
    rw [Nat.zero_add] at e
    rw [noPath, Bool.not_eq_true'] at h
    exact e ▸ h
  | succ m ih =>
    intro k e h
    have h3 := List.all_eq_true.1 h (ρ k) (h1 k (by omega))
    rw [force_eq, h2 k (by omega)] at h3
    exact ih (k + 1) (by omega) h3

theorem length_history (ρ : Nat → Nat) : ∀ n, (history ρ n).length = n
  | 0 => rfl
  | n + 1 => by rw [history, List.length_cons, length_history ρ n]

/-- Entry `n - 1 - i` of the history is the value at `i`. -/
theorem getD_history (ρ : Nat → Nat) : ∀ {n i : Nat}, i < n → (history ρ n).getD (n - 1 - i) 0 = ρ i
  | n + 1, i, h => by
    rw [history]
    by_cases e : i = n
    · subst e; simp
    · rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, List.getD_cons_succ]
      exact getD_history ρ (by omega)

end ExtremalRamsey
