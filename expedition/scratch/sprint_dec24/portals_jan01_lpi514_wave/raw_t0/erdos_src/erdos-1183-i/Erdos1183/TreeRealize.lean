import Erdos1183.TreeProfile

/-! Realization of the two local scales for all large lengths. -/

namespace Erdos1183.Tree.Dyadic.Profile
open Terminal

variable {B m n : ℕ} (F : Profile B)

def lower := max F.stop (max ((4*F.R)*F.R) (((64*F.c)^2)^2))

def Large (n : ℕ) := 0 < n ∧ F.lower ≤ Nat.log 2 n

theorem large_of_pow (h : 2^F.lower ≤ n) : F.Large n :=
  ⟨lt_of_lt_of_le (by positivity) h,Nat.le_log_of_pow_le (by decide) h⟩

theorem positive : 0 < F.U ∧ 0 < F.G ∧ 0 < F.c ∧ 0 < F.X ∧ 0 < F.Y ∧
    0 < F.R ∧ 0 < F.stop := by have := F.chain;omega

variable {F} (h : F.Large n)

namespace Large
include h

theorem enough : 144 ≤ Nat.log 2 n ∧ F.U ≤ Nat.log 2 n ∧ F.G ≤ Nat.log 2 n ∧
    F.c ≤ Nat.log 2 n ∧ F.X ≤ Nat.log 2 n ∧ F.Y ≤ Nat.log 2 n ∧ F.R ≤ Nat.log 2 n ∧
    F.stop ≤ Nat.log 2 n := by
  have h₁ := F.chain
  have h₂ := (le_max_left _ _).trans h.2
  omega

theorem log_pos : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide) h.enough.1

theorem reserve_power : 2*Nat.log 2 n+1 ≤ 2^(units (Nat.log 2 n) F.R) :=
  units_power F.positive.2.2.2.2.2.1
    ((le_max_left _ _).trans ((le_max_right _ _).trans h.2))

theorem scales : Scales n (units (Nat.log 2 n) F.c) (units (Nat.log 2 n) 144)
    (units (Nat.log 2 n) F.Y) (units (Nat.log 2 n) F.G) F.c := by
  obtain ⟨hU,hG,hc,hX,hY,hR,hs⟩ := F.positive
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.enough
  refine ⟨h.1,units_pos _ _,⟨units_many (by decide) ?_,?_⟩,
    units_fit hG (by decide) h₂ F.gain,units_lt hc hG h₃ F.ratio,
    units_fit hY hc h₅ F.reject,hc,(Nat.le_succ _).trans (units_low hc _),?_⟩
  · have := F.outer
    omega
  · exact units_pay (t := 0) (by decide) h₀ (by decide)
  · have hs : ((64*F.c)^2)^2 ≤ Nat.log 2 n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans h.2)
    exact (Nat.le_sqrt'.mpr hs).trans (le_max_right _ _)

theorem scale_le : Rate.scale n ≤ 2^(units (Nat.log 2 n) F.R) := by
  refine le_trans ?_ h.reserve_power
  have := Nat.sqrt_le_self (Nat.log 2 n)
  have := h.log_pos
  unfold Rate.scale
  omega

def params : Params n where
  a := units (Nat.log 2 n) F.c
  u := units (Nat.log 2 n) 144
  p := units (Nat.log 2 n) F.Y
  b := units (Nat.log 2 n) F.G
  c := F.c
  r := units (Nat.log 2 n) F.R
  w := units (Nat.log 2 n) F.X
  W := units (Nat.log 2 n) F.U
  c₁ := F.X
  c₂ := F.U
  c₃ := F.R
  scales := h.scales
  trace := units_lt F.positive.2.2.2.1 F.positive.2.2.1 h.enough.2.2.2.2.1 F.inner
  trace' := units_lt F.positive.1 (by decide) h.enough.2.1 F.outer
  carry := (units_lt F.positive.2.2.2.1 F.positive.2.2.1 h.enough.2.2.2.2.1 F.carry).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  reserve := units_lt F.positive.2.2.2.2.2.1 F.positive.2.2.2.2.1 h.enough.2.2.2.2.2.2.1 F.slack
  positive := by
    have h₁ : (4*F.R)*F.R ≤ Nat.log 2 n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans h.2)
    have h₂ := F.positive.2.2.2.2.2.1
    exact units_many h₂ ((Nat.mul_le_mul_right _ (by omega)).trans h₁)
  small := units_mono F.positive.2.2.2.1 (by have := F.chain;omega) _
  scale := h.scale_le

end Large
end Erdos1183.Tree.Dyadic.Profile

