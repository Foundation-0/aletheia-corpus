/-!
Bronze Dial v2: saturated copy queue, odd-stride banks, wait_group schedule safety.
Core `Init` only (no imports). Intended toolchain leanprover/lean4:v4.36.0. Check with `lean BronzeDialQueueTheorem.lean`.
STATUS: authored without running Lean, as the brief requires. Not yet elaborated.

(a) `Queue`  tile law `f (i+1) ≥ f i + g`, `f (i+b) ≥ f i + L`: closed form, optimality, monotonicity in `b`, exact knee
(b) `Banks`  a full warp of `2^k` lanes is conflict-free iff the stride is odd, iff `gcd s (2^k) = 1`; every bank is hit
(c) `Sched`  the emitted read / wait_group / sink sequence completes, and no reachable state breaks a slot or credit bound
-/

namespace BronzeDial

/-! ### (a) Saturated queue -/
namespace Queue

/-- `f i` is the finish time of copy `i`, measured from the finish of copy 0. `g` drain interval, `L` slot hold time. -/
structure Feasible (L g b : Nat) (f : Nat → Nat) : Prop where
  drain : ∀ i, f i + g ≤ f (i + 1)
  hold : ∀ i, f i + L ≤ f (i + b)

/-- The closed form: latency-bound below the knee, drain-bound above it. -/
def finish (L g b i : Nat) : Nat := if b * g ≤ L then L * (i / b) + g * (i % b) else g * i

/-- Least depth whose copies cover the hold time, `⌈L / g⌉`. -/
def sat (L g : Nat) : Nat := (L + g - 1) / g

theorem finish_low {L g b : Nat} (hc : b * g ≤ L) (i : Nat) :
    finish L g b i = L * (i / b) + g * (i % b) := by
  unfold finish
  rw [if_pos hc]

theorem finish_high {L g b : Nat} (hc : ¬ b * g ≤ L) (i : Nat) : finish L g b i = g * i := by
  unfold finish
  rw [if_neg hc]

theorem chain_drain {L g b : Nat} {f : Nat → Nat} (h : Feasible L g b f) (i k : Nat) :
    f i + g * k ≤ f (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := h.drain (i + k)
    have e : g * (k + 1) = g * k + g := Nat.mul_succ g k
    have e2 : i + (k + 1) = i + k + 1 := by omega
    rw [e, e2]
    omega

theorem chain_hold {L g b : Nat} {f : Nat → Nat} (h : Feasible L g b f) (j : Nat) :
    L * j ≤ f (b * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have s := h.hold (b * j)
    have e : L * (j + 1) = L * j + L := Nat.mul_succ L j
    have e2 : b * (j + 1) = b * j + b := Nat.mul_succ b j
    rw [e, e2]
    omega

/-- Lower bound: every feasible timeline finishes copy `i` no earlier than the closed form. -/
theorem finish_le {L g b : Nat} {f : Nat → Nat} (h : Feasible L g b f) (i : Nat) :
    finish L g b i ≤ f i := by
  by_cases hc : b * g ≤ L
  · rw [finish_low hc]
    have a := chain_hold h (i / b)
    have c := chain_drain h (b * (i / b)) (i % b)
    rw [Nat.div_add_mod i b] at c
    omega
  · rw [finish_high hc]
    have c := chain_drain h 0 i
    rw [Nat.zero_add] at c
    omega

/-- The closed form is itself feasible, so it is the exact optimum for every copy simultaneously. -/
theorem finish_feasible (L g b : Nat) (hb : 0 < b) : Feasible L g b (finish L g b) := by
  by_cases hc : b * g ≤ L
  · constructor
    · intro i
      rw [finish_low hc i, finish_low hc (i + 1)]
      have hr : i % b < b := Nat.mod_lt i hb
      have hi : b * (i / b) + i % b = i := Nat.div_add_mod i b
      by_cases hs : i % b + 1 < b
      · have e : i + 1 = i % b + 1 + b * (i / b) := by omega
        have q : (i + 1) / b = i / b := by
          rw [e, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hs, Nat.zero_add]
        have m : (i + 1) % b = i % b + 1 := by
          rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        have eg : g * (i % b + 1) = g * (i % b) + g := Nat.mul_succ g (i % b)
        rw [q, m, eg]
        omega
      · have hl : i % b + 1 = b := by omega
        have e : i + 1 = b * (i / b + 1) := by
          have t : b * (i / b + 1) = b * (i / b) + b := Nat.mul_succ b (i / b)
          omega
        have q : (i + 1) / b = i / b + 1 := by rw [e, Nat.mul_div_cancel_left _ hb]
        have m : (i + 1) % b = 0 := by rw [e, Nat.mul_mod_right]
        have eL : L * (i / b + 1) = L * (i / b) + L := Nat.mul_succ L (i / b)
        have eg : g * (i % b + 1) = g * (i % b) + g := Nat.mul_succ g (i % b)
        rw [hl, Nat.mul_comm g b] at eg
        rw [q, m, eL, Nat.mul_zero]
        omega
    · intro i
      have eL : L * (i / b + 1) = L * (i / b) + L := Nat.mul_succ L (i / b)
      have q : (i + b) / b = i / b + 1 := Nat.add_div_right i hb
      have m : (i + b) % b = i % b := Nat.add_mod_right i b
      rw [finish_low hc i, finish_low hc (i + b), q, m, eL]
      omega
  · constructor
    · intro i
      have e : g * (i + 1) = g * i + g := Nat.mul_succ g i
      rw [finish_high hc i, finish_high hc (i + 1)]
      omega
    · intro i
      have e : g * (i + b) = g * i + g * b := Nat.mul_add g i b
      rw [finish_high hc i, finish_high hc (i + b), e, Nat.mul_comm g b]
      omega

theorem Feasible.weaken {L g b b' : Nat} {f : Nat → Nat} (h : Feasible L g b f) (hbb : b ≤ b') :
    Feasible L g b' f := by
  refine ⟨h.drain, fun i => ?_⟩
  have a := h.hold i
  have c := chain_drain h (i + b) (b' - b)
  have e : i + b + (b' - b) = i + b' := by omega
  rw [e] at c
  exact Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) c)

/-- More slots never delay any copy. -/
theorem finish_antitone (L g : Nat) {b b' : Nat} (hb : 0 < b) (hbb : b ≤ b') (i : Nat) :
    finish L g b' i ≤ finish L g b i :=
  finish_le ((finish_feasible L g b hb).weaken hbb) i

/-- Throughput bound: no slot count beats the drain rate. -/
theorem drain_floor (L g : Nat) {b : Nat} (hb : 0 < b) (i : Nat) : g * i ≤ finish L g b i := by
  have c := chain_drain (finish_feasible L g b hb) 0 i
  rw [Nat.zero_add] at c
  omega

/-- Little's law with `b` slots: `b j` further copies cost at least `j` hold times, so the rate is at most `b / L`. -/
theorem little (L g : Nat) {b : Nat} (hb : 0 < b) (j : Nat) : L * j ≤ finish L g b (b * j) :=
  chain_hold (finish_feasible L g b hb) j

/-- Plateau: once `L ≤ b g`, the finish times are `g i`, independent of `b`. -/
theorem plateau {L g b : Nat} (h : L ≤ b * g) (i : Nat) : finish L g b i = g * i := by
  by_cases hc : b * g ≤ L
  · rw [finish_low hc]
    have e : L = g * b := by rw [Nat.mul_comm g b]; omega
    have hi : b * (i / b) + i % b = i := Nat.div_add_mod i b
    calc L * (i / b) + g * (i % b) = g * (b * (i / b)) + g * (i % b) := by rw [e, Nat.mul_assoc]
      _ = g * (b * (i / b) + i % b) := (Nat.mul_add g _ _).symm
      _ = g * i := by rw [hi]
  · exact finish_high hc i

/-- Below the knee copy `b` is strictly late, so the knee is exact. -/
theorem below_knee {L g b : Nat} (hb : 0 < b) (h : b * g < L) : g * b < finish L g b b := by
  rw [finish_low (Nat.le_of_lt h), Nat.div_self hb, Nat.mod_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Nat.mul_comm g b]
  exact h

theorem sat_spec {L g : Nat} (hg : 0 < g) (b : Nat) : sat L g ≤ b ↔ L ≤ b * g := by
  unfold sat
  have h1 : g * ((L + g - 1) / g) + (L + g - 1) % g = L + g - 1 := Nat.div_add_mod _ g
  have h2 : (L + g - 1) % g < g := Nat.mod_lt _ hg
  constructor
  · intro h
    have m : g * ((L + g - 1) / g) ≤ g * b := Nat.mul_le_mul_left g h
    rw [Nat.mul_comm b g]
    omega
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have m : g * (b + 1) ≤ g * ((L + g - 1) / g) := Nat.mul_le_mul_left g (Nat.succ_le_of_lt hlt)
    have e : g * (b + 1) = g * b + g := Nat.mul_succ g b
    rw [Nat.mul_comm b g] at h
    omega

/-- `sat L g` is exactly the least slot count that reaches the drain rate on every copy. -/
theorem knee {L g b : Nat} (hg : 0 < g) (hb : 0 < b) : (∀ i, finish L g b i = g * i) ↔ sat L g ≤ b := by
  constructor
  · intro h
    apply (sat_spec hg b).mpr
    apply Nat.le_of_not_lt
    intro hlt
    have s := below_knee (g := g) hb hlt
    rw [h b] at s
    exact Nat.lt_irrefl _ s
  · intro h i
    exact plateau ((sat_spec hg b).mp h) i

/-- The measured constants in tenths of a cycle: one-tile round trip 322.7, drain 64.1. The knee is 6. -/
theorem sm86_knee : sat 3227 641 = 6 := by decide

end Queue

/-! ### (b) Banks -/
namespace Banks

/-- An odd factor can be cancelled from divisibility by a power of two. -/
theorem odd_cancel (s : Nat) (hs : s % 2 = 1) (k : Nat) : ∀ d c, s * d = 2 ^ k * c → ∃ e, d = 2 ^ k * e := by
  induction k with
  | zero =>
    intro d _ _
    exact ⟨d, by rw [Nat.pow_zero, Nat.one_mul]⟩
  | succ k ih =>
    intro d c h
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, Nat.mul_assoc 2 (2 ^ k) c] at h
    obtain ⟨a, ha⟩ : ∃ a, s = 2 * a + 1 := ⟨s / 2, by omega⟩
    have h1 : s * d = 2 * (a * d) + d := by rw [ha, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    obtain ⟨x, hx⟩ : ∃ x, d = 2 * x := ⟨d / 2, by omega⟩
    have h2 : s * d = 2 * (s * x) := by rw [hx, Nat.mul_left_comm]
    obtain ⟨e, he⟩ := ih x c (by omega)
    exact ⟨e, by rw [hp, hx, he, Nat.mul_assoc]⟩

/-- Two lanes of an odd-stride row never share a bank. `c` is the row offset. -/
theorem odd_injective {s k c i j : Nat} (hs : s % 2 = 1) (hi : i < 2 ^ k) (hj : j < 2 ^ k)
    (h : (s * i + c) % 2 ^ k = (s * j + c) % 2 ^ k) : i = j := by
  have key : ∀ i j, i ≤ j → j < 2 ^ k → (s * i + c) % 2 ^ k = (s * j + c) % 2 ^ k → i = j := by
    intro i j hij hj h
    have hM : 0 < 2 ^ k := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    obtain ⟨d, hd⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have hmul : s * j = s * i + s * d := by rw [hd, Nat.mul_add]
    have a := Nat.div_add_mod (s * i + c) (2 ^ k)
    have b := Nat.div_add_mod (s * j + c) (2 ^ k)
    have hq : (s * i + c) / 2 ^ k ≤ (s * j + c) / 2 ^ k := Nat.div_le_div_right (by omega)
    obtain ⟨t, ht⟩ : ∃ t, (s * j + c) / 2 ^ k = (s * i + c) / 2 ^ k + t :=
      ⟨(s * j + c) / 2 ^ k - (s * i + c) / 2 ^ k, by omega⟩
    rw [ht, Nat.mul_add] at b
    obtain ⟨e, he⟩ := odd_cancel s hs k d t (by omega)
    by_cases he0 : e = 0
    · rw [he0, Nat.mul_zero] at he
      omega
    · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have e2 : 2 ^ k * (e' + 1) = 2 ^ k * e' + 2 ^ k := Nat.mul_succ (2 ^ k) e'
      rw [he', e2] at he
      omega
  by_cases hij : i ≤ j
  · exact key i j hij hj h
  · exact (key j i (by omega) hi h.symm).symm

theorem split_parity (M x u r : Nat) (h : x = 2 * u + r) : M * x = 2 * M * u + M * r := by
  rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M 2]

theorem lift_step {s M y i a b : Nat} (hs : s % 2 = 1) (h : s * i + M * a = y + M * b) :
    ∃ i' a' b', s * i' + 2 * M * a' = y + 2 * M * b' := by
  by_cases hab : a % 2 = b % 2
  · refine ⟨i, a / 2, b / 2, ?_⟩
    have ea := split_parity M a (a / 2) (a % 2) (by omega)
    have eb := split_parity M b (b / 2) (a % 2) (by omega)
    omega
  · obtain ⟨c, hc⟩ : ∃ c, s = 2 * c + 1 := ⟨s / 2, by omega⟩
    refine ⟨i + M, a / 2, (b + 1) / 2 + c, ?_⟩
    have ea := split_parity M a (a / 2) (a % 2) (by omega)
    have eb := split_parity M (b + 1) ((b + 1) / 2) (a % 2) (by omega)
    have eb1 : M * (b + 1) = M * b + M := Nat.mul_succ M b
    have es : s * M = 2 * M * c + M := by rw [hc, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 2 c M]
    have e1 : s * (i + M) = s * i + s * M := Nat.mul_add s i M
    have e2 : 2 * M * ((b + 1) / 2 + c) = 2 * M * ((b + 1) / 2) + 2 * M * c := Nat.mul_add (2 * M) _ c
    rw [e1, e2]
    omega

/-- Every residue is reached by an odd stride. -/
theorem lift (s : Nat) (hs : s % 2 = 1) (k y : Nat) : ∃ i a b, s * i + 2 ^ k * a = y + 2 ^ k * b := by
  induction k with
  | zero => exact ⟨0, y, 0, by simp⟩
  | succ k ih =>
    obtain ⟨i, a, b, h⟩ := ih
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    exact lift_step hs h

/-- Every bank is hit by some lane of the row. With `odd_injective` the row is a bijection onto the banks. -/
theorem odd_surjective {s k : Nat} (c : Nat) (hs : s % 2 = 1) (y : Nat) (hy : y < 2 ^ k) :
    ∃ i, i < 2 ^ k ∧ (s * i + c) % 2 ^ k = y := by
  have hM : 0 < 2 ^ k := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  have hc : c ≤ 2 ^ k * c := Nat.le_mul_of_pos_left c hM
  obtain ⟨i, a, b, h⟩ := lift s hs k (y + (2 ^ k * c - c))
  refine ⟨i % 2 ^ k, Nat.mod_lt _ hM, ?_⟩
  have e : s * i + c + 2 ^ k * a = y + 2 ^ k * (c + b) := by
    rw [Nat.mul_add (2 ^ k) c b]
    omega
  have l : (s * i + c + 2 ^ k * a) % 2 ^ k = (s * i + c) % 2 ^ k := Nat.add_mul_mod_self_left _ _ _
  have r : (y + 2 ^ k * (c + b)) % 2 ^ k = y % 2 ^ k := Nat.add_mul_mod_self_left _ _ _
  rw [e, r, Nat.mod_eq_of_lt hy] at l
  have t : s * i + c = s * (i % 2 ^ k) + c + 2 ^ k * (s * (i / 2 ^ k)) := by
    have d : 2 ^ k * (i / 2 ^ k) + i % 2 ^ k = i := Nat.div_add_mod i (2 ^ k)
    have m : s * (2 ^ k * (i / 2 ^ k) + i % 2 ^ k) = s * (2 ^ k * (i / 2 ^ k)) + s * (i % 2 ^ k) := Nat.mul_add s _ _
    rw [d, Nat.mul_left_comm s (2 ^ k) (i / 2 ^ k)] at m
    omega
  rw [t, Nat.add_mul_mod_self_left] at l
  exact l.symm

/-- Necessity: an even stride sends lanes `0` and `2^k` of a `2^(k+1)`-lane warp to one bank. -/
theorem even_collides {s : Nat} (hs : s % 2 = 0) (k c : Nat) :
    (s * 0 + c) % 2 ^ (k + 1) = (s * 2 ^ k + c) % 2 ^ (k + 1) := by
  obtain ⟨a, ha⟩ : ∃ a, s = 2 * a := ⟨s / 2, by omega⟩
  have e : s * 2 ^ k = 2 ^ (k + 1) * a := by
    rw [ha, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_right_comm 2 a (2 ^ k)]
  rw [e, Nat.mul_zero, Nat.zero_add, Nat.add_comm (2 ^ (k + 1) * a) c, Nat.add_mul_mod_self_left]

theorem odd_of_gcd {s k : Nat} (h : Nat.gcd s (2 ^ (k + 1)) = 1) : s % 2 = 1 := by
  apply Classical.byContradiction
  intro hn
  have a : 2 ∣ s := ⟨s / 2, by omega⟩
  have b : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have d : 2 ∣ Nat.gcd s (2 ^ (k + 1)) := Nat.dvd_gcd a b
  rw [h] at d
  have := Nat.le_of_dvd (by decide) d
  omega

/-- Main statement: a stride coprime to the bank count makes every full-warp row a bijection onto the banks. -/
theorem coprime_bijection {s k : Nat} (h : Nat.gcd s (2 ^ (k + 1)) = 1) (c : Nat) :
    (∀ i j, i < 2 ^ (k + 1) → j < 2 ^ (k + 1) →
      (s * i + c) % 2 ^ (k + 1) = (s * j + c) % 2 ^ (k + 1) → i = j) ∧
    (∀ y, y < 2 ^ (k + 1) → ∃ i, i < 2 ^ (k + 1) ∧ (s * i + c) % 2 ^ (k + 1) = y) :=
  ⟨fun _ _ hi hj e => odd_injective (odd_of_gcd h) hi hj e, fun y hy => odd_surjective c (odd_of_gcd h) y hy⟩

end Banks

/-! ### (c) Emitted schedules -/
namespace Sched

inductive Op where
  | read
  | wait (k : Nat)
  | sink

/-- `r` reads issued, `w` tiles consumed, `d` copies guaranteed finished. Tile `i` lives in slot `i % b`. -/
structure St where
  r : Nat
  w : Nat
  d : Nat

/-- Legal execution with `b` slots and 8 group credits. A copy counts as finished only when a wait proves it. -/
inductive Run (b : Nat) : St → List Op → St → Prop where
  | nil (s : St) : Run b s [] s
  | read {r w d : Nat} {os : List Op} {t : St} (slot : r < w + b) (credit : r < d + 8)
      (rest : Run b ⟨r + 1, w, d⟩ os t) : Run b ⟨r, w, d⟩ (Op.read :: os) t
  | wait {r w d k d' : Nat} {os : List Op} {t : St} (imm : k ≤ 7) (mono : d ≤ d') (issued : d' ≤ r)
      (covers : r ≤ d' + k) (tight : d' = d ∨ d' + k = r)
      (rest : Run b ⟨r, w, d'⟩ os t) : Run b ⟨r, w, d⟩ (Op.wait k :: os) t
  | sink {r w d : Nat} {os : List Op} {t : St} (landed : w < d)
      (rest : Run b ⟨r, w + 1, d⟩ os t) : Run b ⟨r, w, d⟩ (Op.sink :: os) t

theorem Run.append {b : Nat} {s t : St} {xs : List Op} (h : Run b s xs t) :
    ∀ {ys : List Op} {u : St}, Run b t ys u → Run b s (xs ++ ys) u := by
  induction h with
  | nil s =>
    intro ys u k
    exact k
  | read a c _ ih =>
    intro ys u k
    exact Run.read a c (ih k)
  | wait a c d e f _ ih =>
    intro ys u k
    exact Run.wait a c d e f (ih k)
  | sink a _ ih =>
    intro ys u k
    exact Run.sink a (ih k)

/-- Consumed ≤ finished ≤ issued, live slots ≤ `b`, outstanding groups ≤ 8. -/
def Inv (b : Nat) (s : St) : Prop := s.w ≤ s.d ∧ s.d ≤ s.r ∧ s.r ≤ s.w + b ∧ s.r ≤ s.d + 8

/-- Safety: every state a legal execution reaches satisfies all four bounds. -/
theorem Run.safe {b : Nat} {s t : St} {os : List Op} (h : Run b s os t) : Inv b s → Inv b t := by
  induction h with
  | nil s => exact id
  | read a c _ ih =>
    intro i
    apply ih
    simp only [Inv] at i ⊢
    omega
  | wait a c d e f _ ih =>
    intro i
    apply ih
    simp only [Inv] at i ⊢
    omega
  | sink a _ ih =>
    intro i
    apply ih
    simp only [Inv] at i ⊢
    omega

/-- Two live tiles never share a slot. -/
theorem slots_distinct {b i j : Nat} (h1 : i < j) (h2 : j < i + b) : i % b ≠ j % b := by
  intro h
  have a := Nat.div_add_mod i b
  have c := Nat.div_add_mod j b
  by_cases hq : j / b ≤ i / b
  · have m : b * (j / b) ≤ b * (i / b) := Nat.mul_le_mul_left b hq
    omega
  · have m : b * (i / b + 1) ≤ b * (j / b) := Nat.mul_le_mul_left b (by omega)
    have e : b * (i / b + 1) = b * (i / b) + b := Nat.mul_succ b (i / b)
    omega

/-- `r - w - 1` is the loosest wait that still covers tile `w`. -/
theorem loosest {r w k : Nat} (h : w < r) : w + 1 ≤ r - k ↔ k ≤ r - w - 1 := by omega

def fill : Nat → List Op
  | 0 => []
  | m + 1 => Op.read :: fill m

def steady (D : Nat) : Nat → List Op
  | 0 => []
  | m + 1 => Op.wait (D - 1) :: Op.sink :: Op.read :: steady D m

def drain : Nat → List Op
  | 0 => []
  | k + 1 => Op.wait k :: Op.sink :: drain k

/-- What `bronze::lag` emits for `D + m` tiles. The list depends on `D` and `m` only: every wait depth is a literal. -/
def emit (D m : Nat) : List Op := fill D ++ (steady D m ++ drain D)

theorem run_fill {b : Nat} (m : Nat) : ∀ r, r + m ≤ b → r + m ≤ 8 → Run b ⟨r, 0, 0⟩ (fill m) ⟨r + m, 0, 0⟩ := by
  induction m with
  | zero => intro r _ _; exact Run.nil _
  | succ m ih =>
    intro r h1 h2
    have e : r + (m + 1) = r + 1 + m := by omega
    rw [e]
    exact Run.read (by omega) (by omega) (ih (r + 1) (by omega) (by omega))

theorem run_steady {b D : Nat} (h0 : 0 < D) (hb : D ≤ b) (h8 : D ≤ 8) (m : Nat) :
    ∀ w, Run b ⟨w + D, w, w⟩ (steady D m) ⟨w + m + D, w + m, w + m⟩ := by
  induction m with
  | zero => intro w; exact Run.nil _
  | succ m ih =>
    intro w
    have e : w + (m + 1) = w + 1 + m := by omega
    rw [e]
    have next := ih (w + 1)
    have e2 : w + 1 + D = w + D + 1 := by omega
    rw [e2] at next
    exact Run.wait (d' := w + 1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Run.sink (by omega) (Run.read (by omega) (by omega) next))

theorem run_drain {b : Nat} (k : Nat) : ∀ w, k ≤ 8 → Run b ⟨w + k, w, w⟩ (drain k) ⟨w + k, w + k, w + k⟩ := by
  induction k with
  | zero => intro w _; exact Run.nil _
  | succ k ih =>
    intro w h
    have next := ih (w + 1) (by omega)
    have e : w + 1 + k = w + (k + 1) := by omega
    rw [e] at next
    exact Run.wait (d' := w + 1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Run.sink (by omega) next)

/-- Liveness: for any depth `1 ≤ D ≤ min b 8` the emitted sequence runs to the end and retires all `D + m` tiles. -/
theorem emit_live {b D : Nat} (h0 : 0 < D) (hb : D ≤ b) (h8 : D ≤ 8) (m : Nat) :
    Run b ⟨0, 0, 0⟩ (emit D m) ⟨D + m, D + m, D + m⟩ := by
  have a := run_fill (b := b) D 0 (by omega) (by omega)
  have s := run_steady (b := b) h0 hb h8 m 0
  have d := run_drain (b := b) D m h8
  have e1 : 0 + m = m := Nat.zero_add m
  have e2 : m + D = D + m := Nat.add_comm m D
  rw [e1] at s
  rw [e2] at s d
  exact a.append (s.append d)

/-- Safety and slot bound for every prefix: whatever state a prefix reaches, at most `D` slots are live. -/
theorem prefix_safe {D : Nat} {t : St} {os : List Op} (h : Run D ⟨0, 0, 0⟩ os t) :
    t.w ≤ t.d ∧ t.d ≤ t.r ∧ t.r ≤ t.w + D ∧ t.r ≤ t.d + 8 := by
  have i : Inv D ⟨0, 0, 0⟩ := by
    show (0 : Nat) ≤ 0 ∧ (0 : Nat) ≤ 0 ∧ (0 : Nat) ≤ 0 + D ∧ (0 : Nat) ≤ 0 + 8
    exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.zero_le _, Nat.zero_le _⟩
  exact h.safe i

end Sched
end BronzeDial

#print axioms BronzeDial.Queue.finish_le
#print axioms BronzeDial.Queue.finish_feasible
#print axioms BronzeDial.Queue.finish_antitone
#print axioms BronzeDial.Queue.little
#print axioms BronzeDial.Queue.knee
#print axioms BronzeDial.Banks.coprime_bijection
#print axioms BronzeDial.Banks.even_collides
#print axioms BronzeDial.Sched.emit_live
#print axioms BronzeDial.Sched.prefix_safe
