p='PackingGyroFab/GoldenGaps.lean'
s=open(p).read()
a=s.index("variable {θ : K} {M : Nat}")
s=s[:a]+'''/-- The rotation behaves like the golden one up to index `M`: the terms stay positive. -/
structure Golden (θ : K) (M : Nat) : Prop where
  step : 0 < θ ∧ θ < 1
  pos : ∀ n, n ≤ M → 0 < eps θ n

variable {θ : K} {M : Nat}

theorem Golden.decreasing (h : Golden θ M) (n : Nat) (hn : n + 2 ≤ M) : eps θ (n + 1) < eps θ n := by
  have := h.pos (n + 2) hn; simp only [eps] at this; grind

theorem Golden.le_one (h : Golden θ M) (n : Nat) (hn : n + 1 ≤ M) : eps θ n ≤ 1 := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih => have := h.decreasing n (by omega); have := ih (by omega); grind

/-- Fibonacci-numbered points fall alternately just after and just before the start. -/
theorem Golden.spot_fib (h : Golden θ M) (n : Nat) (hn : n + 2 ≤ M) :
    (alt (n + 1) = -1 → spot θ (fibN (n + 1)) = eps θ (n + 1)) ∧
    (alt (n + 1) = 1 → spot θ (fibN (n + 1)) = 1 - eps θ (n + 1)) ∧
    (alt (n + 1) = -1 → spot θ (fibN (n + 2)) = 1 - eps θ (n + 2)) ∧
    (alt (n + 1) = 1 → spot θ (fibN (n + 2)) = eps θ (n + 2)) := by
  induction n with
  | zero =>
    have := spot_one h.step.2
    simp only [fibN, alt, eps] at *
    exact ⟨fun _ => this, fun h => absurd h (by decide), fun _ => by rw [this]; grind, fun h => absurd h (by decide)⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have e : alt (n + 1 + 1) = -alt (n + 1) := rfl
    have hr := spot_range (Std.le_of_lt h.step.1) h.step.2 (fibN (n + 1) + fibN (n + 2))
    have hs := spot_add (Std.le_of_lt h.step.1) h.step.2 (fibN (n + 1)) (fibN (n + 2))
    have p2 := h.pos (n + 2) (by omega)
    have p3 := h.pos (n + 3) (by omega)
    have l1 := h.le_one (n + 1) (by omega)
    have e3 : eps θ (n + 3) = eps θ (n + 1) - eps θ (n + 2) := rfl
    refine ⟨fun he => h4 (by omega), fun he => h3 (by omega), fun he => ?_, fun he => ?_⟩
    · have g1 := h2 (by omega)
      have g2 := h4 (by omega)
      show spot θ (fibN (n + 1) + fibN (n + 2)) = 1 - eps θ (n + 3)
      rw [g1, g2] at hs; grind
    · have g1 := h1 (by omega)
      have g2 := h3 (by omega)
      show spot θ (fibN (n + 1) + fibN (n + 2)) = eps θ (n + 3)
      rw [g1, g2] at hs; grind

/-- Until the next Fibonacci number no point comes closer to the start. -/
theorem Golden.closest (h : Golden θ M) (n : Nat) (hn : n + 1 ≤ M) (k : Nat) (hk : 0 < k) (hk' : k < fibN (n + 2)) :
    (alt n = -1 → eps θ n ≤ spot θ k ∧ spot θ k ≤ 1 - eps θ (n + 1)) ∧
    (alt n = 1 → eps θ (n + 1) ≤ spot θ k ∧ spot θ k ≤ 1 - eps θ n) := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    match n, hk', ih, hn with
    | 0, hk', _, _ => simp only [fibN] at hk'; omega
    | 1, hk', _, _ =>
      have hk1 : k = 1 := by simp only [fibN] at hk'; omega
      have := spot_one h.step.2
      subst hk1
      refine ⟨fun _ => ?_, fun he => absurd he (by decide)⟩
      simp only [eps] at *; rw [this]; grind
    | n + 2, hk', ih, hn =>
      have e : alt (n + 2) = alt n := by simp only [alt]; omega
      have e1 : alt (n + 1) = -alt n := rfl
      have p3 := h.pos (n + 3) hn
      have p2 := h.pos (n + 2) (by omega)
      have e3 : eps θ (n + 3) = eps θ (n + 1) - eps θ (n + 2) := rfl
      have e2 : eps θ (n + 2) = eps θ n - eps θ (n + 1) := rfl
      have l1 := h.le_one (n + 1) (by omega)
      rcases Nat.lt_trichotomy k (fibN (n + 3)) with h1 | h1 | h1
      · obtain ⟨g1, g2⟩ := ih (n + 1) (by omega) (by omega) k hk h1
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have := g2 (by omega); grind
        · have := g1 (by omega); grind
      · subst h1
        obtain ⟨_, _, g3, g4⟩ := h.spot_fib (n + 1) (by omega)
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have := g3 (by simp only [alt] at *; omega); rw [this]; grind
        · have := g4 (by simp only [alt] at *; omega); rw [this]; grind
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h1
        rw [Nat.add_assoc] at *
        have hj : j + 1 < fibN (n + 2) := by
          have : fibN (n + 2 + 2) = fibN (n + 2) + fibN (n + 3) := rfl
          omega
        obtain ⟨f1, f2⟩ := ih n (by omega) (by omega) (j + 1) (by omega) hj
        obtain ⟨_, _, g3, g4⟩ := h.spot_fib (n + 1) (by omega)
        have hs := spot_add (Std.le_of_lt h.step.1) h.step.2 (fibN (n + 3)) (j + 1)
        have hr := spot_range (Std.le_of_lt h.step.1) h.step.2 (fibN (n + 3) + (j + 1))
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have a1 := g3 (by simp only [alt] at *; omega)
          have a2 := f1 (by omega)
          rw [show n + 1 + 2 = n + 3 from rfl] at a1
          rw [a1] at hs; grind
        · have a1 := g4 (by simp only [alt] at *; omega)
          have a2 := f2 (by omega)
          rw [show n + 1 + 2 = n + 3 from rfl] at a1
          rw [a1] at hs; grind

/-- Between two Fibonacci numbers the closest steps are the two last Fibonacci numbers. -/
theorem Golden.nearest (h : Golden θ M) {n N : Nat} (hn : n + 2 ≤ M) (h1 : fibN (n + 2) < N) (h2 : N ≤ fibN (n + 3)) :
    (alt (n + 1) = -1 → Nearest θ N (fibN (n + 1)) (fibN (n + 2)) ∧ spot θ (fibN (n + 1)) = eps θ (n + 1) ∧
      1 - spot θ (fibN (n + 2)) = eps θ (n + 2)) ∧
    (alt (n + 1) = 1 → Nearest θ N (fibN (n + 2)) (fibN (n + 1)) ∧ spot θ (fibN (n + 2)) = eps θ (n + 2) ∧
      1 - spot θ (fibN (n + 1)) = eps θ (n + 1)) := by
  obtain ⟨g1, g2, g3, g4⟩ := h.spot_fib n hn
  have c := h.closest (n + 1) hn
  have q1 := fibN_pos n
  have q2 := fibN_pos (n + 1)
  have q3 := fibN_mono (n + 1)
  have p1 := h.pos (n + 1) (by omega)
  have p2 := h.pos (n + 2) (by omega)
  have hs : 0 ≤ θ ∧ θ < 1 := ⟨Std.le_of_lt h.step.1, h.step.2⟩
  constructor
  · intro he
    have a1 := g1 he
    have a2 := g3 he
    refine ⟨⟨hs, fun k h3 h4 => ?_, ⟨q1, by omega⟩, ⟨q2, h1⟩, fun k h3 h4 => ?_, fun k h3 h4 => ?_⟩, a1, by rw [a2]; grind⟩
    all_goals have := (c k h3 (Nat.lt_of_lt_of_le h4 h2)).1 he
    · grind
    · rw [a1]; exact this.1
    · rw [a2]; exact this.2
  · intro he
    have a1 := g2 he
    have a2 := g4 he
    refine ⟨⟨hs, fun k h3 h4 => ?_, ⟨q2, h1⟩, ⟨q1, by omega⟩, fun k h3 h4 => ?_, fun k h3 h4 => ?_⟩, a2, by rw [a1]; grind⟩
    all_goals have := (c k h3 (Nat.lt_of_lt_of_le h4 h2)).2 he
    · grind
    · rw [a2]; exact this.1
    · rw [a1]; exact this.2

variable [DecidableLE K]

/-- The largest distance is `r` times the smallest one. -/
def Spread (θ : K) (N : Nat) (r : K) : Prop := ∃ lo hi, (∃ i, i < N ∧ IsGap θ N i lo) ∧ (∃ i, i < N ∧ IsGap θ N i hi) ∧
  (∀ i, i < N → ∀ g, IsGap θ N i g → lo ≤ g ∧ g ≤ hi) ∧ hi = r * lo

/-- Spread from the two basic distances `α`, `β` and, if some points are left, their sum. -/
theorem Nearest.spread {N a b : Nat} (h : Nearest θ N a b) {α β lo hi r : K} (ha : spot θ a = α) (hb : 1 - spot θ b = β)
    (hl : lo = α ∨ lo = β) (h1 : lo ≤ α) (h2 : lo ≤ β)
    (hh : (N < a + b ∧ hi = α + β) ∨ (N = a + b ∧ (hi = α ∨ hi = β) ∧ α ≤ hi ∧ β ≤ hi)) (hr : hi = r * lo) :
    Spread θ N r := by
  have fa := h.first
  have fb := h.last
  have hα : 0 < α := ha ▸ h.apart a fa.1 fa.2
  have hβ : 0 < β := by have := spot_range h.step.1 h.step.2 b; grind
  have ga : IsGap θ N 0 α := ha ▸ h.gap_first (by omega)
  have gb : IsGap θ N (N - 1) β := hb ▸ h.gap_last (by omega) (by omega)
  refine ⟨lo, hi, ?_, ?_, fun i hi' g hg => ?_, hr⟩
  · rcases hl with e | e <;> rw [e]
    · exact ⟨0, by omega, ga⟩
    · exact ⟨N - 1, by omega, gb⟩
  · rcases hh with ⟨h3, e⟩ | ⟨_, e | e, _⟩ <;> rw [e]
    · exact ⟨N - a, by omega, by have := h.gap_joined (i := N - a) (by omega) (by omega); rwa [ha, hb] at this⟩
    · exact ⟨0, by omega, ga⟩
    · exact ⟨N - 1, by omega, gb⟩
  · rcases three_distances h hi' with ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨h5, h6, h4⟩ <;> have e := hg.unique h4
    · rw [ha] at e; grind
    · rw [hb] at e; grind
    · rw [ha, hb] at e
      rcases hh with h7 | h7
      · grind
      · omega

/-- The spread determines its ratio. -/
theorem Spread.unique {N : Nat} {r s : K} (h1 : Spread θ N r) (h2 : Spread θ N s) (hp : ∀ i, i < N → ∀ g, IsGap θ N i g → 0 < g)
    (hc : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) : r = s := by
  obtain ⟨lo, hi, ⟨i, hi1, gi⟩, ⟨j, hj, gj⟩, hall, he⟩ := h1
  obtain ⟨lo', hi', ⟨i', hi1', gi'⟩, ⟨j', hj', gj'⟩, hall', he'⟩ := h2
  have e1 : lo = lo' := by have := (hall _ hi1' _ gi').1; have := (hall' _ hi1 _ gi).1; grind
  have e2 : hi = hi' := by have := (hall _ hj' _ gj').2; have := (hall' _ hj _ gj).2; grind
  have := hp i hi1 lo gi
  rcases hc (r - s) lo (by grind) with h | h <;> grind

/-- All distances of a golden-like rotation: two consecutive terms, and their sum while the next Fibonacci
count is not reached. -/
theorem Golden.distances (h : Golden θ M) {n N : Nat} (hn : n + 2 ≤ M) (h1 : fibN (n + 2) < N) (h2 : N ≤ fibN (n + 3))
    {i : Nat} (hi : i < N) :
    IsGap θ N i (eps θ (n + 1)) ∨ IsGap θ N i (eps θ (n + 2)) ∨ (N < fibN (n + 3) ∧ IsGap θ N i (eps θ n)) := by
  obtain ⟨g1, g2⟩ := h.nearest hn h1 h2
  have e : eps θ n = eps θ (n + 1) + eps θ (n + 2) := by simp only [eps]; grind
  have ef : fibN (n + 3) = fibN (n + 1) + fibN (n + 2) := rfl
  rcases alt_cases (n + 1) with he | he
  · obtain ⟨g, a1, a2⟩ := g2 he
    rcases three_distances g hi with ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨h5, h6, h4⟩
    · rw [a1] at h4; exact Or.inr (Or.inl h4)
    · rw [a2] at h4; exact Or.inl h4
    · rw [a1, a2] at h4; exact Or.inr (Or.inr ⟨by omega, by rw [e, AddCommMonoid.add_comm]; exact h4⟩)
  · obtain ⟨g, a1, a2⟩ := g1 he
    rcases three_distances g hi with ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨h5, h6, h4⟩
    · rw [a1] at h4; exact Or.inl h4
    · rw [a2] at h4; exact Or.inr (Or.inl h4)
    · rw [a1, a2] at h4; exact Or.inr (Or.inr ⟨by omega, by rw [e]; exact h4⟩)

/-- Ratio of largest to smallest distance: `ε(n+1)/ε(n+2)` at a Fibonacci count, `ε(n)/ε(n+2)` before it. -/
theorem Golden.spread (h : Golden θ M) {n N : Nat} (hn : n + 3 ≤ M) (h1 : fibN (n + 2) < N) (h2 : N ≤ fibN (n + 3)) :
    (∀ r, N = fibN (n + 3) → eps θ (n + 1) = r * eps θ (n + 2) → Spread θ N r) ∧
    (∀ r, N < fibN (n + 3) → eps θ n = r * eps θ (n + 2) → Spread θ N r) := by
  obtain ⟨g1, g2⟩ := h.nearest (by omega) h1 h2
  have e : eps θ n = eps θ (n + 1) + eps θ (n + 2) := by simp only [eps]; grind
  have ef : fibN (n + 3) = fibN (n + 1) + fibN (n + 2) := rfl
  have hd := Std.le_of_lt (h.decreasing (n + 1) hn)
  rcases alt_cases (n + 1) with he | he
  · obtain ⟨g, a1, a2⟩ := g2 he
    refine ⟨fun r h3 h4 => g.spread a1 a2 (Or.inl rfl) (Std.le_refl _) hd (Or.inr ⟨by omega, Or.inr rfl, hd, Std.le_refl _⟩) h4,
      fun r h3 h4 => g.spread a1 a2 (Or.inl rfl) (Std.le_refl _) hd (Or.inl ⟨by omega, by rw [e, AddCommMonoid.add_comm]⟩) h4⟩
  · obtain ⟨g, a1, a2⟩ := g1 he
    refine ⟨fun r h3 h4 => g.spread a1 a2 (Or.inr rfl) hd (Std.le_refl _) (Or.inr ⟨by omega, Or.inl rfl, Std.le_refl _, hd⟩) h4,
      fun r h3 h4 => g.spread a1 a2 (Or.inr rfl) hd (Std.le_refl _) (Or.inl ⟨by omega, e⟩) h4⟩

end General

end PackingGyroFab
'''
open(p,'w').write(s)
