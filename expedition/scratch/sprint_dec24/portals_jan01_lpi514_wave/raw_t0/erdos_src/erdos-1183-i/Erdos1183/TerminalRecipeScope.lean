import Erdos1183.TerminalRecipe

/-! The per-band clock data and their interface to the selected
plans. High dyadic steps may exceed the active length by a fixed
factor when incoming ideals are the selected family. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i j k : ℕ}

theorem power (P : Recipe) (hj : j ≤ k) : P.F^j ≤ P.F^k :=
  Nat.pow_le_pow_right P.positive hj

theorem mul_power {a b : ℕ} (ha : a ≤ P.F^j) (hb : b ≤ P.F^k) :
    a*b ≤ P.F^(j+k) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem add_power {a b : ℕ} (h : 2 ≤ P.F) (ha : a ≤ P.F^j) (hb : b ≤ P.F^j) :
    a+b ≤ P.F^(j+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add ha hb).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ h)

namespace Valid
variable (H : P.Valid)
include H

theorem step (hi : i ∈ P.bands) : 4*P.Q ≤ 2^i := by
  have hu : 4 ≤ P.F := le_trans (by decide) H.bits
  exact (Nat.mul_le_mul hu H.unit).trans (by
    rw [← sq]
    exact (P.power (by decide : 2 ≤ 20)).trans (H.large hi))

theorem coarse (hi : i ∈ P.bands) : P.heavy i < P.limit i := by
  have hm : 0 < P.heavy i := Nat.div_pos (H.step hi) (Nat.mul_pos (by decide) H.pos)
  have hh : 2 * P.heavy i ≤ P.limit i := by
    refine (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < (2:ℕ)) H.pos)).mpr ?_
    rw [show 2 * P.heavy i * (2*P.Q) = P.heavy i * (4*P.Q) by ring]
    exact Nat.div_mul_le_self _ _
  omega

theorem limit_pos (hi : i ∈ P.bands) : 0 < P.limit i :=
  (Nat.zero_le _).trans_lt (H.coarse hi)

omit H in
theorem below (i : ℕ) : P.Q * P.heavy i < 2^i := by
  have hh : 4*(P.Q * P.heavy i) ≤ 2^i := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have hs : 0 < 2^i := by positivity
  omega

theorem tiny (i : ℕ) : P.heavy i < 2^i :=
  (Nat.le_mul_of_pos_left _ H.pos).trans_lt (below (P := P) i)

theorem ten (hi : i ∈ P.bands) : P.F^8 ≤ 2^i :=
  (P.power (by decide : 8 ≤ 20)).trans (H.large hi)

theorem tiny_pos (hi : i ∈ P.bands) : 0 < P.floor i :=
  Nat.div_pos (H.ten hi) (Nat.pow_pos P.positive)

theorem factor (hi : i ∈ P.bands) : P.giant i+1 ≤ P.ratio*P.N := by
  calc
    _ ≤ P.giant i+2^i := Nat.add_le_add_left (Nat.pow_pos (by decide)) _
    _ = (2*P.cap+2)*2^i := by unfold giant; ring
    _ ≤ (2*P.cap+2)*(P.Q*P.N) := Nat.mul_le_mul_left _ (H.high hi)
    _ = _ := (mul_assoc _ _ _).symm

def cuts : Cuts where
  bands := P.bands
  H := P.heavy
  M := P.limit
  gap := P.gap
  tiny := fun i _ => H.tiny i
  order := fun _ hi => H.coarse hi

def scope (hi : i ∈ P.bands) : Scope where
  N := P.N
  q := P.q
  g := P.g
  h := P.f
  p := P.p
  H := P.heavy i
  M := P.limit i
  L := P.floor i
  T := P.giant i
  K := P.ratio
  node := H.node
  width := H.limit_pos hi
  light := (H.tiny i).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  little := H.tiny_pos hi
  coarse := (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
    (Nat.le_succ _))
  factor := H.factor hi
  scale := H.scale
  pool := H.pool
  slots := H.slots

theorem link (hi : i ∈ P.bands) : Link (P.plan i) (H.scope hi) H.cuts i (2*P.b) :=
  ⟨rfl,rfl,rfl,rfl,le_rfl⟩

theorem suitable {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α] [PartialOrder β]
    [DecidableEq α] {wt : α → ℕ} (hi : i ∈ P.bands) {A : ℕ}
    (hc : Tree.Cap α A) (hq : 2*A+1+Fintype.card β ≤ P.q) (hn : weight wt univ ≤ P.N) :
    Suitable (H.scope hi) wt β ∧ (2*A+1+Fintype.card β)*2 < 2^(H.scope hi).g := by
  have hs : 0 < 2*P.q := Nat.mul_pos (by decide) H.active
  have ht : P.q ≤ P.q*(2*P.q)*(2*P.q)*(2*P.q) :=
    (Nat.le_mul_of_pos_right _ hs).trans ((Nat.le_mul_of_pos_right _ hs).trans
      (Nat.le_mul_of_pos_right _ hs))
  exact ⟨⟨fun t => ((clock_bound hc (β := β)) t).trans hq,
    (Nat.le_add_left _ _).trans hq,hn⟩,(Nat.mul_le_mul_right _ (hq.trans ht)).trans_lt H.slots⟩

end Valid
end
end Erdos1183.Terminal.Run.Recipe
