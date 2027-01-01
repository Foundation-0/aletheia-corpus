import Erdos1183.TerminalBandAll

/-! One family of clocks and numerical plans for all supported dyadic
steps at a fixed active node. The slow budget w counts bits. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

structure Recipe where
  N : ℕ
  Q : ℕ
  b : ℕ
  h : ℕ
  f : ℕ
  p : ℕ
  q : ℕ
  g : ℕ
  t : ℕ
  cap : ℕ
  base : ℕ
  w : ℕ
  gap : ℕ
  lower : ℕ

namespace Recipe

variable (P : Recipe)
def F := 2^P.w
def big := 2*P.p+2
def slack := runSlack P.Q P.g P.t P.big
def extra := runCost P.Q P.g P.t P.big + boundaryCost P.g P.big
def heavy (i : ℕ) := 2^i / (4*P.Q)
def limit (i : ℕ) := 2^i / (2*P.Q)
def floor (i : ℕ) := 2^i / P.F^8
def giant (i : ℕ) := (2*P.cap+1)*2^i
def ratio := (2*P.cap+2)*P.Q
def loss (i : ℕ) := 2*(2^i/P.F^6)
def targets (n A : ℕ) := (n+1)/(2^A*P.F^12)
def mass := 2^((P.g+1)*(P.p+1))
def bands := (range (Nat.log 2 (P.Q*P.N)+1)).filter fun i => P.lower ≤ i

def plan (i : ℕ) : Plan where
  d := 2^i
  Q := P.Q
  b := P.b
  h := P.h
  p := P.big
  t := P.t
  cap := P.cap
  s := fun A => A - P.slack
  r := fun A => A - A/20
  m := fun A => 4*A/5
  z := fun _ => P.slack
  deficit := P.b/128
  bonus := P.b/64
  overlap := P.b/8
  ratio := 2^P.gap
  height := 4*P.F^8
  rare := P.F^24
  event := P.F^28
  margin := P.F^40
  gain := P.F^128
  rank := P.F
  base := P.base
  err := 2^i/P.F^6
  wins := P.targets

structure Valid : Prop where
  node : 0 < P.N
  pos : 0 < P.Q
  active : 0 < P.q
  scaleMin : 8 ≤ P.w
  size : P.extra ≤ P.w
  root : P.base ≤ P.F
  log : Nat.log 2 (P.Q*P.N)+1 ≤ P.F
  lower : P.F^20 ≤ 2^P.lower
  room : P.b ≤ P.cap
  flat : 128*P.f ≤ P.b
  height : P.Q*P.Q ≤ P.h
  need : initialNeed P.Q P.t P.h ≤ 2*P.b
  levels : P.cap+1 ≤ 2^P.g
  depth : P.Q ≤ P.t
  slope : 2*((P.g+1)*(32*P.g)*(20*P.Q*P.g)) ≤ P.t
  free : 64*(P.slack+(P.slack+1)*P.slack+boundaryCost P.g P.big+P.g) ≤ P.b
  gap : 2*P.cap ≤ (P.b/8+1)*2^P.gap
  scale : Scale P.g P.p P.q
  pool : P.q*(2*P.q)*(2*P.q) ≤ 2^P.g
  slots : P.q*(2*P.q)*(2*P.q)*(2*P.q)*2 < 2^P.g

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}

structure Geometry (U : Angle.Frame ι M key) : Prop where
  frame : ((P.F^200:ℕ):ℤ) ≤ M
  slots : Fintype.card ι ≤ P.F
  gain : ∀ l, ((P.F^48:ℕ):ℤ) ≤ (U.data l).Z

theorem positive : 0 < P.F := Nat.pow_pos (by decide)

variable {P} {i : ℕ}

namespace Valid
variable (H : P.Valid)
include H

theorem bits : 256 ≤ P.F := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) H.scaleMin

theorem exp : P.g ≤ P.w :=
  le_trans (by unfold extra runCost; omega) H.size

theorem two : 2^P.g ≤ P.F := Nat.pow_le_pow_right (by decide) H.exp

theorem cap : P.cap ≤ P.F := (Nat.le_succ _).trans (H.levels.trans H.two)

theorem small : 4*P.h ≤ 2*P.b := by
  have hs : 2 ≤ 2^P.Q := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) H.pos
  have hy : 2*(2*P.h) ≤ Terminal.need P.h P.Q := Nat.mul_le_mul_right _ hs
  have := H.need
  unfold initialNeed at this
  omega

theorem comp : P.h ≤ P.cap := by have := H.small; have := H.room; omega

theorem unit : P.Q ≤ P.F :=
  (Nat.le_mul_of_pos_left _ H.pos).trans (H.height.trans (H.comp.trans H.cap))

theorem qlt : P.q < 2^P.g := by
  have hs : 0 < 2*P.q := Nat.mul_pos (by decide) H.active
  have h1 := Nat.le_mul_of_pos_right P.q hs
  have h2 := Nat.le_mul_of_pos_right (P.q*(2*P.q)) hs
  have h3 := Nat.le_mul_of_pos_right (P.q*(2*P.q)*(2*P.q)) hs
  have := H.slots
  omega

theorem q : P.q ≤ P.F := H.qlt.le.trans H.two

theorem mem_bands : i ∈ P.bands ↔ P.lower ≤ i ∧ 2^i ≤ P.Q*P.N := by
  rw [bands,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]
  constructor
  · rintro ⟨hl,hi⟩
    exact ⟨hl,(Nat.pow_le_pow_right (by decide) hi).trans
      (Nat.pow_log_le_self 2 (Nat.mul_pos H.pos H.node).ne')⟩
  · exact fun h => ⟨h.1,Nat.le_log_of_pow_le (by decide) h.2⟩

theorem card : P.bands.card ≤ P.F :=
  (card_filter_le _ _).trans ((card_range _).le.trans H.log)

theorem large (hi : i ∈ P.bands) : P.F^20 ≤ 2^i :=
  H.lower.trans (Nat.pow_le_pow_right (by decide) (H.mem_bands.mp hi).1)

theorem high (hi : i ∈ P.bands) : 2^i ≤ P.Q*P.N := (H.mem_bands.mp hi).2

end Valid
end Recipe
end
end Erdos1183.Terminal.Run
