import Std

/- Finite product estimate in Section 3 of delay.tex.
   Each pair (a,b) represents reciprocal squared tangent roots
   of the inserted sum and of the ordinary sum with its first root
   removed. Padding with zero accounts for roots at infinity.
   Angular root counts and limiting arguments are on paper. -/
namespace Delay

variable {R : Type} [OfNat R 0] [OfNat R 1] [Mul R] [Sub R] [LE R]

structure OrderLaws (R : Type) [OfNat R 0] [OfNat R 1]
    [Mul R] [Sub R] [LE R] : Prop where
  one : (0:R) ≤ 1
  refl : ∀ x : R, x ≤ x
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  sub : ∀ {a b : R}, a ≤ b → 0 ≤ b-a
  subRight : ∀ {a b : R}, a ≤ b → ∀ c : R, c-b ≤ c-a
  mul : ∀ {a b c d : R}, 0 ≤ a → 0 ≤ c → a ≤ b → c ≤ d → a*c ≤ b*d
  nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a*b

def poly (x : R) (index : R × R → R) : List (R × R) → R
  | [] => 1
  | r::rs => (1-x*index r) * poly x index rs

theorem compare (h : OrderLaws R) (x : R) (hx : 0 ≤ x)
    (roots : List (R × R))
    (ranges : ∀ r ∈ roots, 0 ≤ r.2 ∧ r.2 ≤ r.1 ∧ x*r.1 ≤ 1) :
    0 ≤ poly x Prod.fst roots ∧
    poly x Prod.fst roots ≤ poly x Prod.snd roots := by
  induction roots with
  | nil => exact ⟨h.one, h.refl 1⟩
  | cons r rs ih =>
    obtain ⟨hb,hba,hxa⟩ := ranges r (by simp)
    have hxb : x*r.2 ≤ x*r.1 := h.mul hx hb (h.refl x) hba
    obtain ⟨hl,hr⟩ := ih (fun t ht => ranges t (by simp [ht]))
    exact ⟨h.nonneg (h.sub hxa) hl,
           h.mul (h.sub hxa) hl (h.subRight hxb 1) hr⟩

theorem endpoint (h : OrderLaws R) (x p w : R) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (threshold : w ≤ p-1) (roots : List (R × R))
    (ranges : ∀ r ∈ roots, 0 ≤ r.2 ∧ r.2 ≤ r.1 ∧ x*r.1 ≤ 1) :
    w * poly x Prod.fst roots ≤ (p-1) * poly x Prod.snd roots := by
  obtain ⟨hl, hr⟩ := compare h x hx roots ranges
  exact h.mul hw hl threshold hr

#print axioms compare
#print axioms endpoint
end Delay
