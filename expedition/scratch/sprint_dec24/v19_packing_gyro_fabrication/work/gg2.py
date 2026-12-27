p='PackingGyroFab/GoldenGaps.lean'
s=open(p).read()
s=s.replace("theorem Golden.decreasing","omit [DecidableLT K] in\ntheorem Golden.decreasing",1).replace("omit [DecidableLT K] in\nomit [DecidableLT K] in","omit [DecidableLT K] in")
s=s.replace('''  have q2 := fibN_pos (n + 1)
  have q3 := fibN_mono (n + 1)
''','''  have q2 : 0 < fibN (n + 2) := fibN_pos (n + 1)
  have q3 : fibN (n + 1) ≤ fibN (n + 2) := fibN_mono (n + 1)
''')
i=s.rindex("end PackingGyroFab")
s=s[:i]+'''/-! ## The golden angle -/

/-- `1/φ = φ - 1`, about 222.5 degrees. The golden angle of about 137.5 degrees is `1 - turn`. -/
def turn : Quad 5 := golden - 1

theorem eps_turn (n : Nat) : eps turn n = turn ^ n ∧ eps turn (n + 1) = turn ^ (n + 1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : turn * turn = 1 - turn := by decide +kernel
    simp only [eps, ih.1, ih.2, Semiring.pow_succ]; grind

theorem turn_golden (M : Nat) : Golden turn M :=
  ⟨by decide +kernel, fun n _ => by rw [(eps_turn n).1]; exact Quad.pow_pos (by decide +kernel) n⟩

/-- Every count `N ≥ 2` lies between two Fibonacci numbers. -/
theorem fib_bracket (N : Nat) (h : 2 ≤ N) : ∃ n, fibN (n + 2) < N ∧ N ≤ fibN (n + 3) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge N 2 with h1 | h1
    · exact ⟨0, by simp only [fibN]; omega, by simp only [fibN]; omega⟩
    · obtain ⟨n, h2, h3⟩ := ih h1
      rcases Nat.lt_or_ge N (fibN (n + 3)) with h4 | h4
      · exact ⟨n, by omega, by omega⟩
      · have e : fibN (n + 1 + 3) = fibN (n + 2) + fibN (n + 3) := rfl
        have := fibN_pos (n + 1)
        exact ⟨n + 1, by show fibN (n + 3) < N + 1; omega, by omega⟩

theorem turn_ratio (n : Nat) : eps turn n = golden * eps turn (n + 1) := by
  rw [(eps_turn n).1, (eps_turn n).2, Semiring.pow_succ]
  have : golden * turn = 1 := by decide +kernel
  grind

/-- The exact ratio of largest to smallest distance for every count: `φ` at Fibonacci numbers, `φ² = φ + 1` at all others. -/
theorem golden_spread {N n : Nat} (h1 : fibN (n + 2) < N) (h2 : N ≤ fibN (n + 3)) :
    Spread turn N (if N = fibN (n + 3) then golden else golden + 1) := by
  have h := (turn_golden (n + 3)).spread (Nat.le_refl _) h1 h2
  split
  · exact h.1 _ (by omega) (turn_ratio (n + 1))
  · exact h.2 _ (by omega) (by rw [turn_ratio n, turn_ratio (n + 1)]; have := golden_sq; grind)

/-- At a Fibonacci count at most two distances occur. -/
theorem fibonacci_two_gaps (n : Nat) {i : Nat} (hi : i < fibN (n + 3)) :
    IsGap turn (fibN (n + 3)) i (turn ^ (n + 1)) ∨ IsGap turn (fibN (n + 3)) i (turn ^ (n + 2)) := by
  have hlt : fibN (n + 2) < fibN (n + 3) := by
    show fibN (n + 2) < fibN (n + 1) + fibN (n + 2); have := fibN_pos n; omega
  rcases (turn_golden (n + 2)).distances (Nat.le_refl _) hlt (Nat.le_refl _) hi with h | h | h
  · rw [(eps_turn (n + 1)).1] at h; exact Or.inl h
  · rw [(eps_turn (n + 2)).1] at h; exact Or.inr h
  · omega

/-- One point later the ratio jumps from `φ` to `φ²`. -/
theorem one_past_fibonacci (n : Nat) : Spread turn (fibN (n + 4)) golden ∧ Spread turn (fibN (n + 4) + 1) (golden + 1) := by
  have h3 : fibN (n + 4) = fibN (n + 2) + fibN (n + 3) := rfl
  have h4 : fibN (n + 5) = fibN (n + 3) + fibN (n + 4) := rfl
  have h5 : fibN (n + 3) = fibN (n + 1) + fibN (n + 2) := rfl
  have p1 := fibN_pos n
  have p2 : 0 < fibN (n + 2) := fibN_pos (n + 1)
  constructor
  · have := golden_spread (N := fibN (n + 4)) (n := n + 1) (by show fibN (n + 3) < _; omega) (Nat.le_refl _)
    rwa [if_pos rfl] at this
  · have := golden_spread (N := fibN (n + 4) + 1) (n := n + 2) (by show fibN (n + 4) < _; omega) (by show _ ≤ fibN (n + 5); omega)
    rwa [if_neg (by show fibN (n + 4) + 1 ≠ fibN (n + 5); omega)] at this

theorem intCast_natCast {d : Nat} (n : Nat) : (((n : Int)) : Quad d) = (n : Quad d) := Ring.intCast_natCast n

/-- For every count and every point, distance times count is at least `2 - φ`. -/
theorem golden_gap_floor {N i : Nat} (hN : 2 ≤ N) (hi : i < N) {g : Quad 5} (hg : IsGap turn N i g) :
    2 - golden ≤ (N : Quad 5) * g := by
  obtain ⟨n, h1, h2⟩ := fib_bracket N hN
  have hd := turn_golden (n + 3)
  have hge : eps turn (n + 2) ≤ g := by
    have d1 := Std.le_of_lt (hd.decreasing (n + 1) (by omega))
    have d0 := Std.le_of_lt (hd.decreasing n (by omega))
    rcases hd.distances (by omega) h1 h2 hi with h | h | ⟨_, h⟩ <;> rw [hg.unique h]
    · exact d1
    · exact Std.le_refl _
    · exact Std.le_trans d1 d0
  have hf := golden_floor (fib (n + 3)) (fib (n + 2)) (fib_nonneg (n + 1)).2
  unfold miss at hf
  rw [fib_error_abs, ← (fibN_cast (n + 2)).1, intCast_natCast] at hf
  rw [(eps_turn (n + 2)).1] at hge
  have hp : 0 < turn ^ (n + 2) := Quad.pow_pos (by decide +kernel) _
  have hle : (fibN (n + 2) : Quad 5) ≤ (N : Quad 5) := by
    rw [← intCast_natCast, ← intCast_natCast]; exact Quad.intCast_le.mpr (by omega)
  have h0 : (0 : Quad 5) ≤ (N : Quad 5) := by
    rw [← intCast_natCast]; exact (Quad.intCast_le (a := 0)).mpr (by omega)
  have h3 := Quad.mul_nonneg (Quad.sub_nonneg.mpr hle) (Std.le_of_lt hp)
  have h4 := Quad.mul_nonneg h0 (Quad.sub_nonneg.mpr hge)
  have e : (golden - 1) ^ (n + 2) = turn ^ (n + 2) := rfl
  rw [e] at hf; grind

/-! ## Steps that are fractions -/

theorem spot_unit {N : Nat} (hN : 2 ≤ N) (k : Nat) (hk : k < N) : spot (1 / (N : Rat)) k = k / N := by
  have h0 : (0 : Rat) < N := Rat.natCast_pos.mpr (by omega)
  induction k with
  | zero => simp only [spot]; grind
  | succ k ih =>
    have h1 : ((k : Rat) + 1) < N := by
      have := Rat.natCast_lt_natCast.mpr hk; rw [Rat.natCast_add] at this; exact this
    have h2 : (k : Rat) / N + 1 / N < 1 := by
      have : (k : Rat) / N + 1 / N = (k + 1) / N := by grind
      rw [this]; exact Rat.div_lt_iff h0 |>.mpr (by grind)
    simp only [spot]; rw [ih (by omega), if_pos h2, Rat.natCast_add]; grind

/-- For a known count `N` the plain step `1/N` spaces the points evenly: ratio 1. -/
theorem equal_steps_even {N : Nat} (hN : 2 ≤ N) : Spread (1 / (N : Rat)) N 1 := by
  have h0 : (0 : Rat) < N := Rat.natCast_pos.mpr (by omega)
  have h1 : (1 : Rat) < N := Rat.natCast_lt_natCast.mpr (show 1 < N by omega)
  have s1 := spot_unit hN 1 (by omega)
  have s2 := spot_unit hN (N - 1) (by omega)
  have e2 : ((N - 1 : Nat) : Rat) = N - 1 := by
    have := Rat.natCast_add (N - 1) 1; rw [show N - 1 + 1 = N by omega] at this; grind
  have mono : ∀ {x y : Nat}, x ≤ y → (x : Rat) / N ≤ y / N := fun h =>
    Rat.div_le_iff h0 |>.mpr (by have := Rat.natCast_le_natCast.mpr h; grind)
  have hn : Nearest (1 / (N : Rat)) N 1 (N - 1) := by
    refine ⟨⟨by grind, Rat.div_lt_iff h0 |>.mpr (by grind)⟩, fun k h2 h3 => ?_, by omega, by omega, fun k h2 h3 => ?_, fun k h2 h3 => ?_⟩
    · rw [spot_unit hN k h3]
      exact Rat.lt_div_iff h0 |>.mpr (by have := Rat.natCast_pos.mpr h2; grind)
    · rw [s1, spot_unit hN k h3]; exact mono h2
    · rw [s2, spot_unit hN k h3]; exact mono (by omega)
  exact hn.spread (α := 1 / N) (β := 1 / N) (by rw [s1]; rfl) (by rw [s2, e2]; grind) (Or.inl rfl) (Std.le_refl _)
    (Std.le_refl _) (Or.inr ⟨by omega, Or.inl rfl, Std.le_refl _, Std.le_refl _⟩) (by grind)

/-- A step `p/q` returns to its start after `q` steps. From the count `q + 1` on, two points coincide. -/
theorem fraction_returns (p q : Nat) (hp : p < q) {N : Nat} (hN : q < N) : IsGap ((p : Rat) / q) N 0 0 := by
  have h0 : (0 : Rat) < q := Rat.natCast_pos.mpr (by omega)
  have hs : 0 ≤ (p : Rat) / q ∧ (p : Rat) / q < 1 :=
    ⟨Rat.le_div_iff h0 |>.mpr (by have := Quad.natCast_nonneg p; grind),
     Rat.div_lt_iff h0 |>.mpr (by have := Rat.natCast_lt_natCast.mpr hp; grind)⟩
  have key : ∀ k : Nat, ∃ m : Int, spot ((p : Rat) / q) k = k * ((p : Rat) / q) - m := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp only [spot]; grind⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      simp only [spot]; rw [Rat.natCast_add]
      split
      · exact ⟨m, by rw [hm]; grind⟩
      · exact ⟨m + 1, by rw [hm, Rat.intCast_add]; grind⟩
  have hz : spot ((p : Rat) / q) q = 0 := by
    obtain ⟨m, hm⟩ := key q
    have hr := spot_range hs.1 hs.2 q
    have e : (q : Rat) * ((p : Rat) / q) = p := by grind
    rw [e, ← Rat.intCast_natCast, ← Rat.intCast_sub] at hm
    rw [hm] at hr ⊢
    have h1 := Rat.intCast_lt_intCast (a := (p : Int) - m) (b := 1) |>.mp hr.2
    have h2 := Rat.intCast_le_intCast (a := 0) (b := (p : Int) - m) |>.mp hr.1
    rw [show (p : Int) - m = 0 by omega]; rfl
  refine ⟨⟨q, hN, by omega, ?_⟩, fun j _ _ => ?_⟩
  · rw [hz]; decide +kernel
  · have := spot_range hs.1 hs.2 j
    simp only [spot, ahead]; grind

/-- "The golden angle gives the most even spacing for each fixed number of points" fails for every number `N ≥ 2`:
the step `1/N` has ratio 1, the golden step `φ` or `φ²`. -/
theorem golden_never_best_for_known_count {N : Nat} (hN : 2 ≤ N) :
    Spread (1 / (N : Rat)) N 1 ∧ ∃ r, Spread turn N r ∧ 1 < r ∧ (r = golden ∨ r = golden + 1) := by
  obtain ⟨n, h1, h2⟩ := fib_bracket N hN
  refine ⟨equal_steps_even hN, _, golden_spread h1 h2, ?_, ?_⟩
  · split <;> decide +kernel
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ## Comparison with `√2` -/

instance {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K] [DecidableLT K] [DecidableLE K] (θ : K) (N a b : Nat) :
    Decidable (Nearest θ N a b) :=
  decidable_of_iff ((0 ≤ θ ∧ θ < 1) ∧ (∀ k, k < N → 0 < k → 0 < spot θ k) ∧ (0 < a ∧ a < N) ∧ (0 < b ∧ b < N) ∧
    (∀ k, k < N → 0 < k → spot θ a ≤ spot θ k) ∧ (∀ k, k < N → 0 < k → spot θ k ≤ spot θ b))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, fun k a b => h2 k b a, h3, h4, fun k a b => h5 k b a, fun k a b => h6 k b a⟩,
     fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, fun k a b => h2 k b a, h3, h4, fun k a b => h5 k b a, fun k a b => h6 k b a⟩⟩

/-- Six points with the step `√2 - 1` have ratio `2 + √2`, more than the golden step ever has. -/
theorem root_two_spread : Spread (rootTwo - 1) 6 (2 + rootTwo) ∧ 27/8 < 2 + rootTwo ∧ golden + 1 < 21/8 := by
  have h : Nearest (rootTwo - 1) 6 5 2 := by decide +kernel
  refine ⟨h.spread rfl rfl (Or.inl rfl) ?_ ?_ (Or.inl ⟨?_, rfl⟩) ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Fibonacci fractions as steps -/

/-- The step `F(k+2)/F(k+3)`. -/
def fibStep (k : Nat) : Rat := (fibN (k + 2) : Rat) / fibN (k + 3)

theorem eps_fibStep (k n : Nat) (hn : n ≤ k + 2) :
    eps (fibStep k) n = (fibN (k + 3 - n) : Rat) / fibN (k + 3) ∧
    eps (fibStep k) (n + 1) = (fibN (k + 3 - (n + 1)) : Rat) / fibN (k + 3) := by
  have h0 : (fibN (k + 3) : Rat) ≠ 0 := by
    have : (0 : Rat) < fibN (k + 3) := Rat.natCast_pos.mpr (fibN_pos (k + 2)); grind
  induction n with
  | zero => exact ⟨by simp only [eps, Nat.sub_zero]; grind, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n + 2 ≤ k + 3 by omega)
    have e : fibN (m + 2) = fibN m + fibN (m + 1) := rfl
    simp only [eps]; rw [h1, h2, hm, show n + 2 + m - n = m + 2 by omega, show n + 2 + m - (n + 1) = m + 1 by omega,
      show n + 2 + m - (n + 1 + 1) = m by omega, e, Rat.natCast_add]; grind

theorem fibStep_golden (k : Nat) : Golden (fibStep k) (k + 2) := by
  have h0 : (0 : Rat) < fibN (k + 3) := Rat.natCast_pos.mpr (fibN_pos (k + 2))
  have h1 : (0 : Rat) < fibN (k + 2) := Rat.natCast_pos.mpr (fibN_pos (k + 1))
  have h2 : (fibN (k + 2) : Rat) < fibN (k + 3) := Rat.natCast_lt_natCast.mpr (by
    show fibN (k + 2) < fibN (k + 1) + fibN (k + 2); have := fibN_pos k; omega)
  refine ⟨⟨Rat.lt_div_iff h0 |>.mpr (by grind), Rat.div_lt_iff h0 |>.mpr (by grind)⟩, fun n hn => ?_⟩
  rw [(eps_fibStep k n hn).1]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ k + 3 by omega)
  have h3 : (0 : Rat) < fibN (m + 1) := Rat.natCast_pos.mpr (fibN_pos m)
  rw [show k + 3 - n = m + 1 by omega]
  exact Rat.lt_div_iff h0 |>.mpr (by grind)

/-- With the step `F(k+2)/F(k+3)` and a Fibonacci number of points, at most two distances occur, both with
denominator `F(k+3)`. -/
theorem fibonacci_fraction_two_gaps {k n : Nat} (hn : n ≤ k) {i : Nat} (hi : i < fibN (n + 3)) :
    IsGap (fibStep k) (fibN (n + 3)) i ((fibN (k + 2 - n) : Rat) / fibN (k + 3)) ∨
    IsGap (fibStep k) (fibN (n + 3)) i ((fibN (k + 1 - n) : Rat) / fibN (k + 3)) := by
  have hlt : fibN (n + 2) < fibN (n + 3) := by
    show fibN (n + 2) < fibN (n + 1) + fibN (n + 2); have := fibN_pos n; omega
  have e1 := (eps_fibStep k (n + 1) (by omega)).1
  have e2 := (eps_fibStep k (n + 2) (by omega)).1
  rw [show k + 3 - (n + 1) = k + 2 - n by omega] at e1
  rw [show k + 3 - (n + 2) = k + 1 - n by omega] at e2
  rcases (fibStep_golden k).distances (n := n) (by omega) hlt (Nat.le_refl _) hi with h | h | h
  · rw [e1] at h; exact Or.inl h
  · rw [e2] at h; exact Or.inr h
  · omega

end PackingGyroFab
'''
open(p,'w').write(s)
