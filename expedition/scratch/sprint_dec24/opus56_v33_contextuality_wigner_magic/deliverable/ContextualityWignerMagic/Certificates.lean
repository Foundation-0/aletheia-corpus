import ContextualityWignerMagic.Irrationality
import ContextualityWignerMagic.MagicStates
import ContextualityWignerMagic.PellFamily
import ContextualityWignerMagic.ChshRing

/-!
# A unified certificate checker

One data type covers the four families of finite evidence used in this development. The checker is
a total Boolean function; `check_sound` turns acceptance into the corresponding theorem, and the
rejection theorems show that altered evidence is refused.
-/

namespace ContextualityWignerMagic

/-- Finite evidence. -/
inductive Certificate where
  /-- A dual witness against a parity system. -/
  | parity (m n : Nat) (A : BMat m n) (b y : Bits m)
  /-- A rational two-qubit strategy with reflection `(c, s)` beating the value `bound`. -/
  | strategy (c s bound : Rat)
  /-- A phase-space point at which a matrix has negative Wigner value. -/
  | negativity (rho : M3) (q p : Fin 3)
  /-- Generators and a logical representative with claimed transversal phase `ζ^k`. -/
  | phaseGate (m n : Nat) (G : BMat m n) (l : Bits n) (k : Nat)
  /-- A bracket for the 15-to-1 threshold. -/
  | threshold15 (lo hi : Rat)
  /-- A bracket for the 5-to-1 threshold. -/
  | threshold5 (lo hi : Rat)

/-- The statement certified by each kind of evidence. -/
def Certificate.Claim : Certificate → Prop
  | .parity _ _ A b _ => ¬ Solvable A b
  | .strategy _ _ bound => ∃ r : ChshRep (qvec 4),
      bound * (qvec 4).ip phiPlus phiPlus < (qvec 4).ip phiPlus (r.S phiPlus)
  | .negativity rho _ _ => ¬ Reach rho
  | .phaseGate _ n G l k => ∀ psi : QState n,
      (SupportedOn G (zeros n) psi → transT psi = psi) ∧
      (SupportedOn G l psi → transT psi = scaleZ k psi)
  | .threshold15 lo hi => (∀ p, 0 < p → p ≤ lo → pout15 p < p) ∧
      (∀ p, hi ≤ p → p < 1 / 2 → p < pout15 p)
  | .threshold5 lo hi => (∀ p, 0 < p → p ≤ lo → pout5 p < p) ∧
      (∀ p, hi ≤ p → p < 1 / 2 → p < pout5 p)

/-- Boolean form of the divisibility hypotheses. -/
def divisibleTest {m n : Nat} (G : BMat m n) (l : Bits n) : Bool :=
  decide ((∀ i, wt (G i) % 8 = 0) ∧ (∀ i j, i ≠ j → wt (band (G i) (G j)) % 4 = 0) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → wt (band (band (G i) (G j)) (G k)) % 2 = 0) ∧
    (∀ i, wt (band l (G i)) % 4 = 0) ∧
    (∀ i j, i ≠ j → wt (band (band l (G i)) (G j)) % 2 = 0))

/-- The checker. -/
def Certificate.check : Certificate → Bool
  | .parity _ _ A b y => isZero (vecMul y A) && dot y b
  | .strategy c s bound => decide (c * c + s * s = 1) && decide (bound < 2 * (c + s))
  | .negativity rho q p => decide (wigC q p rho < 0)
  | .phaseGate _ _ G l k => divisibleTest G l && decide (wt l % 8 = k)
  | .threshold15 lo hi => decide (0 < lo ∧ lo < hi ∧ hi < 1 / 2) &&
      decide (sextic ((1 - 2 * lo) ^ 2) < 0) && decide (0 < sextic ((1 - 2 * hi) ^ 2))
  | .threshold5 lo hi => decide (0 < lo ∧ lo < hi ∧ hi < 1 / 2) &&
      decide (3 < 7 * (1 - 2 * lo) ^ 2) && decide (7 * (1 - 2 * hi) ^ 2 < 3)

/-- Soundness: every accepted certificate proves its claim. -/
theorem check_sound (c : Certificate) (h : c.check = true) : c.Claim := by
  cases c with
  | parity m n A b y =>
    simp only [Certificate.check, Bool.and_eq_true] at h
    exact obstruction_sound ⟨(isZero_iff _).mp h.1, h.2⟩
  | strategy c s bound =>
    simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨planarRep c s h.1, ?_⟩
    rw [planar_expectation, phiPlus_norm]
    have := h.2
    grind
  | negativity rho q p =>
    simp only [Certificate.check, decide_eq_true_eq] at h
    rw [← wig_eq] at h
    exact negativity_obstruction q p h
  | phaseGate m n G l k =>
    simp only [Certificate.check, divisibleTest, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hk⟩ := h
    have ht : Triorthogonal G := ⟨h1, h2, h3⟩
    intro psi
    exact ⟨transversal_T_zero ht, fun hp => by rw [transversal_T ht ⟨h4, h5⟩ hp, hk]⟩
  | threshold15 lo hi =>
    simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
    have l2 : lo < 1 / 2 := by grind
    have h0 : 0 < hi := by grind
    exact ⟨fun p a b => contract15_below l2 ((contract15_iff h1 l2).mpr h4) a b,
      fun p a b => expand15_above h0 ((expand15_iff h0 h3).mpr h5) a b⟩
  | threshold5 lo hi =>
    simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
    have l2 : lo < 1 / 2 := by grind
    have h0 : 0 < hi := by grind
    exact ⟨fun p a b => contract5_below l2 ((contract5_iff h1 l2).mpr h4) a b,
      fun p a b => expand5_above h0 ((expand5_iff h0 h3).mpr h5) a b⟩

/-- Completeness for parity systems: every contextual system has an accepted certificate. -/
theorem parity_check_complete {m n : Nat} (A : BMat m n) (b : Bits m) (h : ¬ Solvable A b) :
    ∃ y, (Certificate.parity m n A b y).check = true := by
  obtain ⟨y, hy⟩ := (unsolvable_iff_dual A b).mp h
  exact ⟨y, by simp only [Certificate.check, Bool.and_eq_true]; exact ⟨(isZero_iff _).mpr hy.1, hy.2⟩⟩

/-! ## Accepted certificates -/

/-- The seven certificates of this study. -/
def mainCertificates : List Certificate :=
  [.parity 6 9 pmA pmSign (ones 6), .parity 4 6 ghzA ghzSign (ones 4),
    .strategy (3 / 5) (4 / 5) 2, .negativity strange 0 0, .phaseGate 4 15 rmX (ones 15) 7,
    .threshold15 (141480292656 / 10 ^ 12) (141480292657 / 10 ^ 12),
    .threshold5 (172673 / 10 ^ 6) (172674 / 10 ^ 6)]

theorem main_accepted : ∀ c ∈ mainCertificates, c.check = true := by decide +kernel

/-- All seven claims hold. -/
theorem main_claims : ∀ c ∈ mainCertificates, c.Claim :=
  fun c h => check_sound c (main_accepted c h)

/-! ## Rejection of altered evidence -/

private theorem dot_flip {m : Nat} (y b : Bits m) (r : Fin m) :
    dot y (xadd b (single r)) = (dot y b ^^ y r) := by
  rw [dot_comm, dot_xadd_left, dot_comm b y]
  congr 1; exact xsum_single r y

/-- Flipping any context sign inside the witness support invalidates an accepted parity
certificate. -/
theorem parity_sign_tamper {m n : Nat} {A : BMat m n} {b y : Bits m}
    (h : (Certificate.parity m n A b y).check = true) (r : Fin m) (hr : y r = true) :
    (Certificate.parity m n A (xadd b (single r)) y).check = false := by
  simp only [Certificate.check, Bool.and_eq_true] at h ⊢
  rw [dot_flip, h.2, hr]; simp

/-- Flipping one witness bit invalidates the certificate whenever that context is not an all-zero
row. -/
theorem parity_witness_tamper {m n : Nat} {A : BMat m n} {b y : Bits m}
    (h : (Certificate.parity m n A b y).check = true) (r : Fin m) (hr : A r ≠ zeros n) :
    (Certificate.parity m n A b (xadd y (single r))).check = false := by
  simp only [Certificate.check, Bool.and_eq_true] at h ⊢
  have h1 := (isZero_iff _).mp h.1
  have h2 : vecMul (xadd y (single r)) A = A r := by
    funext j
    have a := dot_xadd_left y (single r) (fun i => A i j)
    have b1 : dot y (fun i => A i j) = false := congrFun h1 j
    have b2 : dot (single r) (fun i => A i j) = A r j := xsum_single r (fun i => A i j)
    rw [b1, b2, Bool.false_xor] at a
    exact a
  rw [h2]
  have : isZero (A r) = false := by
    cases e : isZero (A r)
    · rfl
    · exact absurd ((isZero_iff _).mp e) hr
  rw [this]; rfl

/-- A bracket with reversed endpoints is always rejected. -/
theorem threshold_reversal_tamper {lo hi : Rat}
    (h : (Certificate.threshold15 lo hi).check = true) :
    (Certificate.threshold15 hi lo).check = false := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ¬ (0 < hi ∧ hi < lo ∧ lo < 1 / 2) := by grind
  simp only [Certificate.check, h1, decide_false, Bool.false_and]

/-- Two accepted 15-to-1 brackets always overlap, so a displaced bracket is refused. -/
theorem threshold_displacement_tamper {lo hi lo' hi' : Rat}
    (h : (Certificate.threshold15 lo hi).check = true) (hd : hi' ≤ lo ∨ hi ≤ lo') :
    (Certificate.threshold15 lo' hi').check = false := by
  cases e : (Certificate.threshold15 lo' hi').check
  · rfl
  · exfalso
    have s1 := check_sound _ h
    have s2 := check_sound _ e
    simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h e
    obtain ⟨⟨⟨a1, a2, a3⟩, _⟩, _⟩ := h
    obtain ⟨⟨⟨b1, b2, b3⟩, _⟩, _⟩ := e
    rcases hd with hd | hd
    · have u := s1.1 lo a1 Rat.le_refl
      have v := s2.2 lo hd (by grind)
      grind
    · have u := s2.1 lo' b1 Rat.le_refl
      have v := s1.2 lo' hd (by grind)
      grind

/-- Depolarising the Strange state to `t ≥ 3/4` removes every negativity certificate. -/
theorem negativity_noise_tamper {t : Rat} (h0 : 3 / 4 ≤ t) (h1 : t ≤ 1) (q p : Fin 3) :
    (Certificate.negativity (depol t strange) q p).check = false := by
  have := (strange_threshold t h1).mpr h0 q p
  rw [wig_eq] at this
  simp only [Certificate.check, decide_eq_false_iff_not]
  exact Rat.not_lt.mpr this

/-- Concrete altered certificates, all refused: an unsigned Peres-Mermin square, a non-normalised
reflection, a strategy claiming `3 > √8`, the Strange state at a positive point, the Steane code
as a `T`-gate code, a wrong logical phase, the bracket `(0.141477, 0.141478)`, and a 5-to-1
bracket around the root of `7(1-2p)² = 1`. -/
theorem altered_rejected : ∀ c ∈ ([.parity 6 9 pmA (zeros 6) (ones 6),
    .strategy (3 / 5) (3 / 5) 2, .strategy (3 / 5) (4 / 5) 3, .negativity strange 1 1,
    .phaseGate 3 7 steane (ones 7) 7, .phaseGate 4 15 rmX (ones 15) 1,
    .threshold15 (141477 / 10 ^ 6) (141478 / 10 ^ 6), .threshold5 (311 / 1000) (312 / 1000)]
      : List Certificate), c.check = false := by decide +kernel

end ContextualityWignerMagic
