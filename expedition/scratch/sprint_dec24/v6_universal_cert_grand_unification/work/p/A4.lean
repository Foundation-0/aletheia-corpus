
/-! ## 4. Metatheorem A: composition under a shared budget

Subsystem `i` keeps the margin `ρ i - L i * c i` when it absorbs the share `c i` of a budget `B`.
The best common margin over all splits is `T = (Σ ρ/L - B) / Σ 1/L`. -/

section Composition
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem inv_pos {a : K} (h : 0 < a) : 0 < 1 / a := pos_of_mul_pos h (by grind)

/-- The transferred margin of `n` subsystems. -/
def transfer (n : Nat) (ρ L : Nat → K) (B : K) : K :=
  (sum n (fun i => ρ i / L i) - B) / sum n fun i => 1 / L i

/-- The split that equalises all margins. -/
def balancedShare (n : Nat) (ρ L : Nat → K) (B : K) (i : Nat) : K := (ρ i - transfer n ρ L B) / L i

theorem conductance_pos {n : Nat} {L : Nat → K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i) :
    0 < sum n fun i => 1 / L i :=
  sum_pos (fun i hi => by have := inv_pos (hL i hi); grind) hn (inv_pos (hL 0 hn))

/-- The price-weighted excess over `T` is exactly zero for every split of the budget. -/
theorem split_identity {n : Nat} {ρ L c : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i)
    (hc : sum n c = B) :
    sum n (fun i => 1 / L i * (ρ i - L i * c i - transfer n ρ L B)) = 0 := by
  have p := conductance_pos hn hL
  have a : sum n (fun i => 1 / L i * (ρ i - L i * c i - transfer n ρ L B)) =
      sum n (fun i => ρ i / L i) + -1 * sum n c + -transfer n ρ L B * sum n (fun i => 1 / L i) := by
    rw [← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
    exact sum_congr fun i hi => by have := hL i hi; grind
  rw [a, hc]
  have : transfer n ρ L B * sum n (fun i => 1 / L i) = sum n (fun i => ρ i / L i) - B := by
    show (sum n (fun i => ρ i / L i) - B) / _ * _ = _; grind
  grind

theorem balanced_total {n : Nat} {ρ L : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i) :
    sum n (balancedShare n ρ L B) = B := by
  have p := conductance_pos hn hL
  have a : sum n (balancedShare n ρ L B) =
      sum n (fun i => ρ i / L i) + -transfer n ρ L B * sum n (fun i => 1 / L i) := by
    rw [← sum_mul, ← sum_add]
    exact sum_congr fun i hi => by have := hL i hi; simp only [balancedShare]; grind
  have : transfer n ρ L B * sum n (fun i => 1 / L i) = sum n (fun i => ρ i / L i) - B := by
    show (sum n (fun i => ρ i / L i) - B) / _ * _ = _; grind
  rw [a]; grind

/-- **Margin transfer.** A common margin `t` can be guaranteed by some nonnegative split of the budget
iff `t ≤ T`. The hypothesis says the budget is large enough for every share to be nonnegative. -/
theorem margin_transfer {n : Nat} {ρ L : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i)
    (hT : ∀ i, i < n → transfer n ρ L B ≤ ρ i) (t : K) :
    (∃ c : Nat → K, (∀ i, i < n → 0 ≤ c i) ∧ sum n c = B ∧ ∀ i, i < n → t ≤ ρ i - L i * c i) ↔
      t ≤ transfer n ρ L B := by
  constructor
  · rintro ⟨c, _, hc, h⟩
    refine Classical.byContradiction fun q => ?_
    have z := split_identity (ρ := ρ) hn hL hc
    have : 0 < sum n (fun i => 1 / L i * (ρ i - L i * c i - transfer n ρ L B)) :=
      sum_pos (fun i hi => mul_nonneg (by have := inv_pos (hL i hi); grind) (by have := h i hi; grind))
        hn (mul_pos (inv_pos (hL 0 hn)) (by have := h 0 hn; grind))
    rw [z] at this; grind
  · intro h
    refine ⟨balancedShare n ρ L B, fun i hi => ?_, balanced_total hn hL, fun i hi => ?_⟩
    · have a := inv_pos (hL i hi)
      have b := mul_nonneg (show 0 ≤ 1 / L i by grind) (show 0 ≤ ρ i - transfer n ρ L B by have := hT i hi; grind)
      simp only [balancedShare]; grind
    · have := hL i hi
      have e : ρ i - L i * balancedShare n ρ L B i = transfer n ρ L B := by
        simp only [balancedShare]; grind
      rw [e]; exact h

/-- The balanced split is the only one that attains `T`. -/
theorem balanced_unique {n : Nat} {ρ L c : Nat → K} {B : K} (hn : 0 < n) (hL : ∀ i, i < n → 0 < L i)
    (hc : sum n c = B) (h : ∀ i, i < n → transfer n ρ L B ≤ ρ i - L i * c i) :
    ∀ i, i < n → c i = balancedShare n ρ L B i := fun i hi => by
  have z := sum_eq_zero (fun i hi => mul_nonneg (show 0 ≤ 1 / L i by have := inv_pos (hL i hi); grind)
    (show 0 ≤ ρ i - L i * c i - transfer n ρ L B by have := h i hi; grind)) (split_identity hn hL hc) i hi
  have := hL i hi
  have : ρ i - L i * c i - transfer n ρ L B = 0 := by grind
  simp only [balancedShare]; grind

/-- Two subsystems: the margin lost to the budget is the parallel sum of the two sensitivities. -/
theorem transfer_two (ρ L : Nat → K) (B : K) (h0 : 0 < L 0) (h1 : 0 < L 1) :
    transfer 2 ρ L B = (L 1 * ρ 0 + L 0 * ρ 1) / (L 0 + L 1) - L 0 * L 1 / (L 0 + L 1) * B := by
  have a : L 0 + L 1 ≠ 0 := by grind
  have b : 1 / L 0 + 1 / L 1 ≠ 0 := by have := inv_pos h0; have := inv_pos h1; grind
  have q : (1 / L 0 + 1 / L 1) * (L 0 * L 1) = L 0 + L 1 := by grind
  simp only [transfer, sum_two]; grind

/-- If the split is chosen against us, each side must survive the whole budget alone. -/
theorem uncoordinated_iff {ρ₁ ρ₂ L₁ L₂ B t : K} (h1 : 0 < L₁) (h2 : 0 < L₂) (hB : 0 ≤ B) :
    (∀ c, 0 ≤ c → c ≤ B → t ≤ ρ₁ - L₁ * c ∧ t ≤ ρ₂ - L₂ * (B - c)) ↔
      t ≤ ρ₁ - L₁ * B ∧ t ≤ ρ₂ - L₂ * B := by
  constructor
  · intro h
    have a := (h B hB (Std.le_refl _)).1
    have b := (h 0 (Std.le_refl _) hB).2
    grind
  · intro h c hc hcB
    have a := mul_nonneg (show 0 ≤ L₁ by grind) (show 0 ≤ B - c by grind)
    have b := mul_nonneg (show 0 ≤ L₂ by grind) hc
    grind

/-- **Composition.** Two certificates and a shared budget give a certificate for every pair of states
and every split. Its reserve is the transferred margin, with the same terms, rescaled. -/
def compose {X Y : Type} (C : UniversalCert K X) (D : UniversalCert K Y) (L₁ L₂ B : K)
    (h1 : 0 < L₁) (h2 : 0 < L₂) : UniversalCert K (X × Y × K) where
  dom s := C.dom s.1 ∧ D.dom s.2.1
  margin s := (L₂ * (C.margin s.1 - L₁ * s.2.2) + L₁ * (D.margin s.2.1 - L₂ * (B - s.2.2))) / (L₁ + L₂)
  reserve := (L₂ * C.reserve + L₁ * D.reserve) / (L₁ + L₂) - L₁ * L₂ / (L₁ + L₂) * B
  terms := C.terms + D.terms
  scale s := (L₁ + L₂) * (C.scale s.1 * D.scale s.2.1)
  price j s := if j < C.terms then L₂ * D.scale s.2.1 * C.price j s.1
    else L₁ * C.scale s.1 * D.price (j - C.terms) s.2.1
  slack j s := if j < C.terms then C.slack j s.1 else D.slack (j - C.terms) s.2.1
  scale_pos s h := mul_pos (by grind) (mul_pos (C.scale_pos _ h.1) (D.scale_pos _ h.2))
  price_nonneg s h j hj := by
    have a := C.scale_pos _ h.1
    have b := D.scale_pos _ h.2
    by_cases k : j < C.terms
    · simp only [k, ite_true]
      exact mul_nonneg (mul_nonneg (by grind) (by grind)) (C.price_nonneg _ h.1 j k)
    · simp only [k, ite_false]
      exact mul_nonneg (mul_nonneg (by grind) (by grind)) (D.price_nonneg _ h.2 _ (by omega))
  slack_nonneg s h j hj := by
    by_cases k : j < C.terms
    · simp only [k, ite_true]; exact C.slack_nonneg _ h.1 j k
    · simp only [k, ite_false]; exact D.slack_nonneg _ h.2 _ (by omega)
  identity s h := by
    have q : L₁ + L₂ ≠ 0 := by grind
    have a := C.identity _ h.1
    have b := D.identity _ h.2
    have e1 : sum C.terms (fun j => (if j < C.terms then L₂ * D.scale s.2.1 * C.price j s.1
          else L₁ * C.scale s.1 * D.price (j - C.terms) s.2.1) *
          (if j < C.terms then C.slack j s.1 else D.slack (j - C.terms) s.2.1)) =
        L₂ * D.scale s.2.1 * sum C.terms fun j => C.price j s.1 * C.slack j s.1 := by
      rw [← sum_mul]; exact sum_congr fun j hj => by simp only [hj, ite_true]; grind
    have e2 : sum D.terms (fun j => (if C.terms + j < C.terms then
          L₂ * D.scale s.2.1 * C.price (C.terms + j) s.1
          else L₁ * C.scale s.1 * D.price (C.terms + j - C.terms) s.2.1) *
          (if C.terms + j < C.terms then C.slack (C.terms + j) s.1
          else D.slack (C.terms + j - C.terms) s.2.1)) =
        L₁ * C.scale s.1 * sum D.terms fun j => D.price j s.2.1 * D.slack j s.2.1 := by
      rw [← sum_mul]; refine sum_congr fun j _ => ?_
      have k : ¬ C.terms + j < C.terms := by omega
      simp only [k, ite_false, Nat.add_sub_cancel_left]; grind
    rw [sum_append, e1, e2, ← a, ← b]; grind

/-- Sharp parts make a sharp whole: composition hides no slack. -/
theorem compose_sharp {X Y : Type} {C : UniversalCert K X} {D : UniversalCert K Y} (hC : C.Sharp)
    (hD : D.Sharp) {L₁ L₂ : K} (B : K) (h1 : 0 < L₁) (h2 : 0 < L₂) :
    (compose C D L₁ L₂ B h1 h2).Sharp := by
  obtain ⟨x, hx, ex⟩ := hC
  obtain ⟨y, hy, ey⟩ := hD
  refine ⟨(x, y, 0), ⟨hx, hy⟩, ?_⟩
  have q : L₁ + L₂ ≠ 0 := by grind
  show (L₂ * (C.margin x - L₁ * 0) + L₁ * (D.margin y - L₂ * (B - 0))) / (L₁ + L₂) =
    (L₂ * C.reserve + L₁ * D.reserve) / (L₁ + L₂) - L₁ * L₂ / (L₁ + L₂) * B
  rw [ex, ey]; grind
end Composition
