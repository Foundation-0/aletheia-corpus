namespace Erdos635Window

def S (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => S f n + f (n + 1)

theorem S_succ (f : Nat → Nat) (n : Nat) : S f (n + 1) = S f n + f (n + 1) := rfl

theorem S_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : S f a ≤ S f b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact Nat.le_refl _
    · have := ih (by omega); rw [S_succ]; omega

theorem S_pair (f g : Nat → Nat) {a b : Nat}
    (hfg : ∀ i, a < i → i ≤ b → f i + g i ≤ 1) (h : a ≤ b) :
    S f b + S g b ≤ S f a + S g a + (b - a) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; omega
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; omega
    · have h1 := ih (fun i hi1 hi2 => hfg i hi1 (by omega)) (by omega)
      have h2 := hfg (b + 1) (by omega) (by omega)
      rw [S_succ, S_succ]; omega

theorem S_lip (f : Nat → Nat) {a b : Nat}
    (hf : ∀ i, a < i → i ≤ b → f i ≤ 1) (h : a ≤ b) :
    S f b ≤ S f a + (b - a) := by
  have := S_pair f (fun _ => 0) (fun i h1 h2 => by have := hf i h1 h2; omega) h
  have hz : ∀ n, S (fun _ => 0) n = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [S_succ, ih]
  rw [hz, hz] at this; omega

theorem S_parity_aux (f : Nat → Nat) (n : Nat) :
    S f (2 * n) = S (fun i => f (2 * i - 1)) n + S (fun i => f (2 * i)) n ∧
    S f (2 * n + 1) = S (fun i => f (2 * i - 1)) (n + 1) + S (fun i => f (2 * i)) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [S]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : S f (2 * (n + 1)) = S f (2 * n + 1) + f (2 * n + 2) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]; rfl
    have e2 : S f (2 * (n + 1) + 1) = S f (2 * n + 1) + f (2 * n + 2) + f (2 * n + 3) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega]; rfl
    have e3 : S (fun i => f (2 * i)) (n + 1) = S (fun i => f (2 * i)) n + f (2 * n + 2) := by
      rw [S_succ]; rfl
    have e4 : S (fun i => f (2 * i - 1)) (n + 1 + 1)
        = S (fun i => f (2 * i - 1)) (n + 1) + f (2 * n + 3) := by
      rw [S_succ]; rfl
    constructor
    · rw [e1, e3, h2]; omega
    · rw [e2, e3, e4, h2]; omega

theorem S_parity (f : Nat → Nat) (N : Nat) :
    S f N = S (fun i => f (2 * i - 1)) ((N + 1) / 2) + S (fun i => f (2 * i)) (N / 2) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, N = 2 * k ∨ N = 2 * k + 1 := ⟨N / 2, by omega⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    exact (S_parity_aux f k).1
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    exact (S_parity_aux f k).2

theorem S_mod3_aux (f : Nat → Nat) (n : Nat) :
    S f (3 * n) = S (fun i => f (3 * i - 2)) n + S (fun i => f (3 * i - 1)) n
        + S (fun i => f (3 * i)) n ∧
    S f (3 * n + 1) = S (fun i => f (3 * i - 2)) (n + 1) + S (fun i => f (3 * i - 1)) n
        + S (fun i => f (3 * i)) n ∧
    S f (3 * n + 2) = S (fun i => f (3 * i - 2)) (n + 1) + S (fun i => f (3 * i - 1)) (n + 1)
        + S (fun i => f (3 * i)) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [S], by simp [S]⟩
  | succ n ih =>
    obtain ⟨_, _, h3⟩ := ih
    have a1 : S f (3 * (n + 1)) = S f (3 * n + 2) + f (3 * n + 3) := by
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]; rfl
    have a2 : S f (3 * (n + 1) + 1) = S f (3 * n + 2) + f (3 * n + 3) + f (3 * n + 4) := by
      rw [show 3 * (n + 1) + 1 = (3 * n + 2) + 1 + 1 by omega]; rfl
    have a3 : S f (3 * (n + 1) + 2)
        = S f (3 * n + 2) + f (3 * n + 3) + f (3 * n + 4) + f (3 * n + 5) := by
      rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 1 + 1 + 1 by omega]; rfl
    have b3 : S (fun i => f (3 * i)) (n + 1) = S (fun i => f (3 * i)) n + f (3 * n + 3) := by
      rw [S_succ]; rfl
    have b1 : S (fun i => f (3 * i - 2)) (n + 1 + 1)
        = S (fun i => f (3 * i - 2)) (n + 1) + f (3 * n + 4) := by
      rw [S_succ]; rfl
    have b2 : S (fun i => f (3 * i - 1)) (n + 1 + 1)
        = S (fun i => f (3 * i - 1)) (n + 1) + f (3 * n + 5) := by
      rw [S_succ]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, b3, h3]; omega
    · rw [a2, b3, b1, h3]; omega
    · rw [a3, b3, b1, b2, h3]; omega

theorem S_mod3 (f : Nat → Nat) (N : Nat) :
    S f N = S (fun i => f (3 * i - 2)) ((N + 2) / 3) + S (fun i => f (3 * i - 1)) ((N + 1) / 3)
        + S (fun i => f (3 * i)) (N / 3) := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 :=
    ⟨N / 3, by omega⟩
  · rw [show (3 * k + 2) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega,
      show 3 * k / 3 = k by omega]
    exact (S_mod3_aux f k).1
  · rw [show (3 * k + 1 + 2) / 3 = k + 1 by omega, show (3 * k + 1 + 1) / 3 = k by omega,
      show (3 * k + 1) / 3 = k by omega]
    exact (S_mod3_aux f k).2.1
  · rw [show (3 * k + 2 + 2) / 3 = k + 1 by omega, show (3 * k + 2 + 1) / 3 = k + 1 by omega,
      show (3 * k + 2) / 3 = k by omega]
    exact (S_mod3_aux f k).2.2


/-- `a < b` conflict: the difference is at least `t` and divides the larger endpoint. -/
def Conflict (t a b : Nat) : Prop := a < b ∧ t ≤ b - a ∧ (b - a) ∣ b

/-- `A ⊆ {1, …, N}` is admissible when no two of its elements conflict. -/
def Admissible (t N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a b, 1 ≤ a → b ≤ N → A a = true → A b = true → ¬ Conflict t a b

def ind (A : Nat → Bool) (k : Nat) : Nat := if A k = true then 1 else 0

/-- `card A N = #(A ∩ {1, …, N})`. -/
def card (A : Nat → Bool) (N : Nat) : Nat := S (ind A) N

/-- `v` is the largest size of an admissible subset of `{1, …, N}`. -/
def IsMaxCard (t N v : Nat) : Prop :=
  (∀ A, Admissible t N A → card A N ≤ v) ∧ ∃ A, Admissible t N A ∧ card A N = v

/-- Closed form: `N` up to `2t - 1`, then `⌈N/2⌉ + t - 1 + max(0, ⌊N/8⌋ - ⌊(t-1)/2⌋)`. -/
def F (t N : Nat) : Nat :=
  if N ≤ 2 * t - 1 then N else (N + 1) / 2 + t - 1 + (N / 8 - (t - 1) / 2)

theorem ind_le (A : Nat → Bool) (k : Nat) : ind A k ≤ 1 := by
  unfold ind; split <;> omega

theorem ind_pair {t N : Nat} {A : Nat → Bool} (hA : Admissible t N A) {a b : Nat}
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) (ht : t ≤ b - a) (hd : (b - a) ∣ b) :
    ind A a + ind A b ≤ 1 := by
  unfold ind
  by_cases h1 : A a = true
  · by_cases h2 : A b = true
    · exact absurd ⟨hab, ht, hd⟩ (hA a b ha hb h1 h2)
    · simp [h1, h2]
  · simp [h1]; split <;> omega

theorem card_le (A : Nat → Bool) (N : Nat) : card A N ≤ N := by
  have := S_lip (ind A) (a := 0) (b := N) (fun i _ _ => ind_le A i) (Nat.zero_le _)
  unfold card; simp [S] at this; omega

/-- Upper bound for `N < 4t`: the doubling pairs `(j, 2j)`, `t ≤ j ≤ ⌊N/2⌋`. -/
theorem upper_low {t N : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (hN : N < 4 * t)
    (hA : Admissible t N A) : card A N ≤ F t N := by
  unfold F
  split
  · exact card_le A N
  · rename_i hN2
    have hx : ∀ i, ind A i ≤ 1 := ind_le A
    have P1 := S_parity (ind A) N
    have P2 := S_parity (ind A) (N / 2)
    have P3 := S_parity (ind A) (t - 1)
    have Pr := S_pair (ind A) (fun i => ind A (2 * i)) (a := t - 1) (b := N / 2)
      (fun i h1 h2 => ind_pair hA (a := i) (b := 2 * i) (by omega) (by omega) (by omega)
        (by omega) ⟨2, by omega⟩) (by omega)
    have L1 := S_lip (fun i => ind A (2 * i - 1)) (a := (N / 2 + 1) / 2) (b := (N + 1) / 2)
      (fun i _ _ => hx _) (by omega)
    have L2 := S_lip (fun i => ind A (2 * i)) (a := N / 2 / 2) (b := t - 1)
      (fun i _ _ => hx _) (by omega)
    have L3 := S_lip (fun i => ind A (2 * i - 1)) (a := 0) (b := t / 2)
      (fun i _ _ => hx _) (by omega)
    have L4 := S_lip (fun i => ind A (2 * i)) (a := 0) (b := (t - 1) / 2)
      (fun i _ _ => hx _) (by omega)
    simp only [S] at L3 L4
    unfold card
    rw [show (t - 1 + 1) / 2 = t / 2 by omega] at P3
    omega


/-- Upper bound for `4t ≤ N < 6t`: a matching made of `(j, 2j)` for `t ≤ j < 2t`,
`(j, 2j)` for odd `j` in `[2t, ⌊N/2⌋]`, and `(3d, 4d)` for odd `d` in `[t, ⌊N/4⌋]`. -/
theorem upper_mid {t N : Nat} {A : Nat → Bool} (ht : 1 ≤ t) (h4 : 4 * t ≤ N) (h6 : N < 6 * t)
    (hA : Admissible t N A) : card A N ≤ F t N := by
  have hx : ∀ i, ind A i ≤ 1 := ind_le A
  have P1 : S (ind A) N = S (fun i => ind A (2 * i - 1)) ((N + 1) / 2)
      + S (fun i => ind A (2 * i)) (N / 2) := S_parity _ _
  have P2 : S (ind A) (2 * t - 1) = S (fun i => ind A (2 * i - 1)) t
      + S (fun i => ind A (2 * i)) (t - 1) := by
    have := S_parity (ind A) (2 * t - 1)
    rw [show (2 * t - 1 + 1) / 2 = t by omega, show (2 * t - 1) / 2 = t - 1 by omega] at this
    exact this
  have Pr1 := S_pair (ind A) (fun i => ind A (2 * i)) (a := t - 1) (b := 2 * t - 1)
    (fun i h1 h2 => ind_pair hA (a := i) (b := 2 * i) (by omega) (by omega) (by omega)
      (by omega) ⟨2, by omega⟩) (by omega)
  have C1 := S_lip (ind A) (a := 0) (b := t - 1) (fun i _ _ => hx _) (by omega)
  have P3 : S (fun i => ind A (2 * i)) (N / 2) = S (fun i => ind A (2 * (2 * i - 1)))
      ((N / 2 + 1) / 2) + S (fun i => ind A (2 * (2 * i))) (N / 2 / 2) := S_parity _ _
  have P4 : S (fun i => ind A (2 * i)) (2 * t - 1) = S (fun i => ind A (2 * (2 * i - 1))) t
      + S (fun i => ind A (2 * (2 * i))) (t - 1) := by
    have := S_parity (fun i => ind A (2 * i)) (2 * t - 1)
    rw [show (2 * t - 1 + 1) / 2 = t by omega, show (2 * t - 1) / 2 = t - 1 by omega] at this
    exact this
  have Pr2 := S_pair (fun i => ind A (2 * i - 1)) (fun i => ind A (2 * (2 * i - 1)))
    (a := t) (b := (N / 2 + 1) / 2)
    (fun i h1 h2 => ind_pair hA (a := 2 * i - 1) (b := 2 * (2 * i - 1)) (by omega) (by omega)
      (by omega) (by omega) ⟨2, by omega⟩) (by omega)
  have P5 : S (fun i => ind A (2 * (2 * i))) (N / 2 / 2)
      = S (fun i => ind A (2 * (2 * (2 * i - 1)))) ((N / 2 / 2 + 1) / 2)
        + S (fun i => ind A (2 * (2 * (2 * i)))) (N / 2 / 2 / 2) := S_parity _ _
  have P6 : S (fun i => ind A (2 * (2 * i))) (t - 1)
      = S (fun i => ind A (2 * (2 * (2 * i - 1)))) (t / 2)
        + S (fun i => ind A (2 * (2 * (2 * i)))) ((t - 1) / 2) := by
    have := S_parity (fun i => ind A (2 * (2 * i))) (t - 1)
    rw [show (t - 1 + 1) / 2 = t / 2 by omega] at this
    exact this
  have L5 := S_lip (fun i => ind A (2 * (2 * (2 * i)))) (a := (t - 1) / 2) (b := N / 2 / 2 / 2)
    (fun i _ _ => hx _) (by omega)
  have Pr3 := S_pair (fun i => ind A (2 * (3 * i - 1) - 1))
    (fun i => ind A (2 * (2 * (2 * i - 1))))
    (a := t / 2) (b := (N / 2 / 2 + 1) / 2)
    (fun i h1 h2 => ind_pair hA (a := 2 * (3 * i - 1) - 1) (b := 2 * (2 * (2 * i - 1)))
      (by omega) (by omega) (by omega) (by omega) ⟨4, by omega⟩) (by omega)
  have P7 : S (fun i => ind A (2 * i - 1)) ((N + 1) / 2)
      = S (fun i => ind A (2 * (3 * i - 2) - 1)) (((N + 1) / 2 + 2) / 3)
        + S (fun i => ind A (2 * (3 * i - 1) - 1)) (((N + 1) / 2 + 1) / 3)
        + S (fun i => ind A (2 * (3 * i) - 1)) ((N + 1) / 2 / 3) := S_mod3 _ _
  have P8 : S (fun i => ind A (2 * i - 1)) ((N / 2 + 1) / 2)
      = S (fun i => ind A (2 * (3 * i - 2) - 1)) (((N / 2 + 1) / 2 + 2) / 3)
        + S (fun i => ind A (2 * (3 * i - 1) - 1)) (((N / 2 + 1) / 2 + 1) / 3)
        + S (fun i => ind A (2 * (3 * i) - 1)) ((N / 2 + 1) / 2 / 3) := S_mod3 _ _
  have L6 := S_lip (fun i => ind A (2 * (3 * i - 2) - 1)) (a := ((N / 2 + 1) / 2 + 2) / 3)
    (b := ((N + 1) / 2 + 2) / 3) (fun i _ _ => hx _) (by omega)
  have L7 := S_lip (fun i => ind A (2 * (3 * i) - 1)) (a := (N / 2 + 1) / 2 / 3)
    (b := (N + 1) / 2 / 3) (fun i _ _ => hx _) (by omega)
  have L8 := S_lip (fun i => ind A (2 * (3 * i - 1) - 1)) (a := (N / 2 / 2 + 1) / 2)
    (b := ((N + 1) / 2 + 1) / 3) (fun i _ _ => hx _) (by omega)
  have L9 := S_lip (fun i => ind A (2 * (3 * i - 1) - 1)) (a := ((N / 2 + 1) / 2 + 1) / 3)
    (b := t / 2) (fun i _ _ => hx _) (by omega)
  simp only [S] at C1
  unfold card F
  rw [if_neg (by omega), show N / 8 = N / 2 / 2 / 2 by omega]
  have r1 : ((N + 1) / 2 + 2) / 3 + ((N + 1) / 2 + 1) / 3 + (N + 1) / 2 / 3 = (N + 1) / 2 := by
    omega
  have r2 : ((N / 2 + 1) / 2 + 2) / 3 + ((N / 2 + 1) / 2 + 1) / 3 + (N / 2 + 1) / 2 / 3
      = (N / 2 + 1) / 2 := by omega
  have r3 : (2 * t - 1) - (t - 1) = t := by omega
  have r4 : t ≤ (N / 2 + 1) / 2 := by omega
  have r5 : t / 2 ≤ (N / 2 / 2 + 1) / 2 := by omega
  have r6 : (t - 1) / 2 ≤ N / 2 / 2 / 2 := by omega
  have r7 : ((N / 2 + 1) / 2 + 2) / 3 ≤ ((N + 1) / 2 + 2) / 3 := by omega
  have r8 : (N / 2 + 1) / 2 / 3 ≤ (N + 1) / 2 / 3 := by omega
  have r9 : (N / 2 / 2 + 1) / 2 ≤ ((N + 1) / 2 + 1) / 3 := by omega
  have r10 : ((N / 2 + 1) / 2 + 1) / 3 ≤ t / 2 := by omega
  generalize S (ind A) N = X0 at *
  generalize ((N + 1) / 2 + 2) / 3 = a1 at *
  generalize ((N + 1) / 2 + 1) / 3 = a2 at *
  generalize (N + 1) / 2 / 3 = a3 at *
  generalize ((N / 2 + 1) / 2 + 2) / 3 = b1 at *
  generalize ((N / 2 + 1) / 2 + 1) / 3 = b2 at *
  generalize (N / 2 + 1) / 2 / 3 = b3 at *
  generalize (N / 2 / 2 + 1) / 2 = Q at *
  generalize N / 2 / 2 / 2 = r at *
  generalize (N / 2 + 1) / 2 = L at *
  generalize N / 2 / 2 = q at *
  generalize (N + 1) / 2 = n1 at *
  generalize N / 2 = m at *
  generalize t / 2 = s at *
  generalize (t - 1) / 2 = u at *
  omega

end Erdos635Window
