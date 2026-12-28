import ContextualityWignerMagic.Contextuality

/-!
# The CHSH identity in an arbitrary ring

`S² + T² = 8` for commuting involutions, the failing sign variant, and the impossibility of
operator saturation.
-/

namespace ContextualityWignerMagic

/-! ## The CHSH identity in an arbitrary ring -/

section Ring
open Lean.Grind
variable {R : Type} [Ring R]

/-- `S = A₀(B₀ + B₁) + A₁(B₀ - B₁)`. -/
def chshS (A0 A1 B0 B1 : R) : R := A0 * (B0 + B1) + A1 * (B0 - B1)
/-- `T = A₀(B₀ - B₁) + A₁(B₀ + B₁)`: the complementary operator. -/
def chshT (A0 A1 B0 B1 : R) : R := A0 * (B0 - B1) + A1 * (B0 + B1)
/-- The sign variant `A₀(B₀ - B₁) - A₁(B₀ + B₁)`, which is not complementary. -/
def chshTminus (A0 A1 B0 B1 : R) : R := A0 * (B0 - B1) - A1 * (B0 + B1)

/-- Commuting involutions. -/
structure ChshRing (A0 A1 B0 B1 : R) : Prop where
  a0 : A0 * A0 = 1
  a1 : A1 * A1 = 1
  b0 : B0 * B0 = 1
  b1 : B1 * B1 = 1
  c00 : A0 * B0 = B0 * A0
  c01 : A0 * B1 = B1 * A0
  c10 : A1 * B0 = B0 * A1
  c11 : A1 * B1 = B1 * A1

private theorem exchange {A B A' B' : R} (h : A' * B = B * A') :
    (A * B) * (A' * B') = (A * A') * (B * B') := by
  have h1 : (A * B) * (A' * B') = A * (B * A') * B' := by grind
  have h2 : (A * A') * (B * B') = A * (A' * B) * B' := by grind
  rw [h1, h2, h]

private theorem square_expand {A0 A1 P Q : R}
    (h0P : A0 * P = P * A0) (h0Q : A0 * Q = Q * A0) (h1P : A1 * P = P * A1)
    (h1Q : A1 * Q = Q * A1) (a0 : A0 * A0 = 1) (a1 : A1 * A1 = 1) :
    (A0 * P + A1 * Q) * (A0 * P + A1 * Q)
      = P * P + Q * Q + (A0 * A1) * (P * Q) + (A1 * A0) * (Q * P) := by
  have e1 : (A0 * P + A1 * Q) * (A0 * P + A1 * Q)
      = (A0 * P) * (A0 * P) + (A0 * P) * (A1 * Q) + (A1 * Q) * (A0 * P)
        + (A1 * Q) * (A1 * Q) := by grind
  rw [e1, exchange h0P, exchange h1P, exchange h0Q, exchange h1Q, a0, a1]
  grind

private theorem sum_comm {A B0 B1 : R} (h0 : A * B0 = B0 * A) (h1 : A * B1 = B1 * A) :
    A * (B0 + B1) = (B0 + B1) * A ∧ A * (B0 - B1) = (B0 - B1) * A := by
  constructor
  · have e1 : A * (B0 + B1) = A * B0 + A * B1 := by grind
    rw [e1, h0, h1]; grind
  · have e1 : A * (B0 - B1) = A * B0 - A * B1 := by grind
    rw [e1, h0, h1]; grind

/-- `S² = 4 - [A₀,A₁][B₀,B₁]`. -/
theorem chshS_sq {A0 A1 B0 B1 : R} (h : ChshRing A0 A1 B0 B1) :
    chshS A0 A1 B0 B1 * chshS A0 A1 B0 B1
      = 4 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) := by
  have s0 := sum_comm h.c00 h.c01
  have s1 := sum_comm h.c10 h.c11
  unfold chshS
  rw [square_expand s0.1 s0.2 s1.1 s1.2 h.a0 h.a1]
  have p1 : (B0 + B1) * (B0 + B1) + (B0 - B1) * (B0 - B1)
      = 2 * (B0 * B0) + 2 * (B1 * B1) := by grind
  have p2 : (B0 + B1) * (B0 - B1) = B0 * B0 - B1 * B1 - (B0 * B1 - B1 * B0) := by grind
  have p3 : (B0 - B1) * (B0 + B1) = B0 * B0 - B1 * B1 + (B0 * B1 - B1 * B0) := by grind
  rw [p1, p2, p3, h.b0, h.b1]
  grind

/-- `T² = 4 + [A₀,A₁][B₀,B₁]`. -/
theorem chshT_sq {A0 A1 B0 B1 : R} (h : ChshRing A0 A1 B0 B1) :
    chshT A0 A1 B0 B1 * chshT A0 A1 B0 B1
      = 4 + (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) := by
  have s0 := sum_comm h.c00 h.c01
  have s1 := sum_comm h.c10 h.c11
  unfold chshT
  rw [square_expand s0.2 s0.1 s1.2 s1.1 h.a0 h.a1]
  have p1 : (B0 - B1) * (B0 - B1) + (B0 + B1) * (B0 + B1)
      = 2 * (B0 * B0) + 2 * (B1 * B1) := by grind
  have p2 : (B0 + B1) * (B0 - B1) = B0 * B0 - B1 * B1 - (B0 * B1 - B1 * B0) := by grind
  have p3 : (B0 - B1) * (B0 + B1) = B0 * B0 - B1 * B1 + (B0 * B1 - B1 * B0) := by grind
  rw [p1, p2, p3, h.b0, h.b1]
  grind

/-- The Tsirelson identity `S² + T² = 8` holds in every ring. -/
theorem tsirelson_identity {A0 A1 B0 B1 : R} (h : ChshRing A0 A1 B0 B1) :
    chshS A0 A1 B0 B1 * chshS A0 A1 B0 B1 + chshT A0 A1 B0 B1 * chshT A0 A1 B0 B1 = 8 := by
  rw [chshS_sq h, chshT_sq h]; grind

private theorem neg_mul_neg_self (x : R) : -x * -x = x * x := by grind

/-- The other sign choice squares to `S²`, so it carries no complementary information. -/
theorem chshTminus_sq {A0 A1 B0 B1 : R} (h : ChshRing A0 A1 B0 B1) :
    chshTminus A0 A1 B0 B1 * chshTminus A0 A1 B0 B1
      = chshS A0 A1 B0 B1 * chshS A0 A1 B0 B1 := by
  have h' : ChshRing A0 (-A1) B0 B1 :=
    ⟨h.a0, by rw [neg_mul_neg_self, h.a1], h.b0, h.b1, h.c00, h.c01,
      by have e : -A1 * B0 = -(A1 * B0) := by grind
         rw [e, h.c10]; grind,
      by have e : -A1 * B1 = -(A1 * B1) := by grind
         rw [e, h.c11]; grind⟩
  have e : chshTminus A0 A1 B0 B1 = chshT A0 (-A1) B0 B1 := by
    unfold chshTminus chshT; grind
  rw [e, chshT_sq h', chshS_sq h]; grind

/-- `S² = 8` is equivalent to `T² = 0`. -/
theorem saturation_iff {A0 A1 B0 B1 : R} (h : ChshRing A0 A1 B0 B1) :
    chshS A0 A1 B0 B1 * chshS A0 A1 B0 B1 = 8 ↔
      chshT A0 A1 B0 B1 * chshT A0 A1 B0 B1 = 0 := by
  have := tsirelson_identity h
  constructor <;> intro e
  · rw [e] at this; grind
  · rw [e] at this; grind

/-- Operator saturation is impossible: `S² = 8` forces `8 = 0` in the ring. -/
theorem no_operator_saturation {A0 A1 B0 B1 : R} (h : ChshRing A0 A1 B0 B1)
    (e : chshS A0 A1 B0 B1 * chshS A0 A1 B0 B1 = 8) : (8 : R) = 0 := by
  rw [chshS_sq h] at e
  have e1 : (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) = -4 := by
    have : ∀ x : R, x = 4 - (4 - x) := by intro x; grind
    rw [this ((A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0)), e]; grind
  have anti : A0 * (A0 * A1 - A1 * A0) = -((A0 * A1 - A1 * A0) * A0) := by
    have l : A0 * (A0 * A1 - A1 * A0) = (A0 * A0) * A1 - A0 * A1 * A0 := by grind
    have r : (A0 * A1 - A1 * A0) * A0 = A0 * A1 * A0 - A1 * (A0 * A0) := by grind
    rw [l, r, h.a0]; grind
  have comm : A0 * (B0 * B1 - B1 * B0) = (B0 * B1 - B1 * B0) * A0 := by
    have l : A0 * (B0 * B1 - B1 * B0) = (A0 * B0) * B1 - (A0 * B1) * B0 := by grind
    have m : (B0 * A0) * B1 - (B1 * A0) * B0 = B0 * (A0 * B1) - B1 * (A0 * B0) := by grind
    rw [l, h.c00, h.c01, m, h.c00, h.c01]; grind
  have k1 : A0 * ((A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0))
      = -((A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) * A0) := by
    have l : A0 * ((A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0))
        = (A0 * (A0 * A1 - A1 * A0)) * (B0 * B1 - B1 * B0) := by grind
    have m : -((A0 * A1 - A1 * A0) * A0) * (B0 * B1 - B1 * B0)
        = -((A0 * A1 - A1 * A0) * (A0 * (B0 * B1 - B1 * B0))) := by grind
    rw [l, anti, m, comm]; grind
  rw [e1] at k1
  have k2 : (8 : R) * A0 = 0 := by
    have : (8 : R) * A0 = -(A0 * -4) + -(-4 * A0) := by grind
    rw [this, k1]; grind
  have k3 : (8 : R) * (A0 * A0) = 0 := by
    have : (8 : R) * (A0 * A0) = (8 * A0) * A0 := by grind
    rw [this, k2]; grind
  rw [h.a0] at k3; grind

end Ring

/-! ## Classical strategies -/

/-- All sixteen deterministic strategies have `S = ±2`. -/
theorem chsh_classical (a0 a1 b0 b1 : Bool) :
    chshS (sgn a0) (sgn a1) (sgn b0) (sgn b1) = 2 ∨
    chshS (sgn a0) (sgn a1) (sgn b0) (sgn b1) = -2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

end ContextualityWignerMagic
