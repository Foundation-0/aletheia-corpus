module
public import OddTransfer

@[expose] public section

/-! Least positive scale, rational block loss, and all-length consequence.
The concrete family of shifts is NOT built here. -/
namespace FoldEnvelope
open IntervalCut
open FoldScale (s Q)
def cap (t : Nat) : Nat := 2^(1020*s^2*t^2)

theorem leastAbove {N t : Nat} (ht : 0<t) (h : N≤cap t) :
    ∃ u, 0<u ∧ u≤t ∧ N≤cap u ∧ (u=1 ∨ cap (u-1)<N) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t=0
    · exact ⟨1, by decide, by omega, by subst t; exact h, Or.inl rfl⟩
    by_cases he : N≤cap t
    · obtain ⟨u, hu, hu', hn, hx⟩ := ih (by omega) he
      exact ⟨u, hu, by omega, hn, hx⟩
    · exact ⟨t+1, ht, Nat.le_refl _, h, Or.inr (Nat.lt_of_not_ge he)⟩

theorem chooseScale {N : Nat} (hn : 0<N) :
    ∃ t, 0<t ∧ N≤cap t ∧ (t=1 ∨ cap (t-1)<N) := by
  have aux : N≤1020*s^2*N^2 := calc
    _ ≤ N^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hn
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have h : N≤cap N :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) aux)
  obtain ⟨u,hu,_,hc,hx⟩ := leastAbove hn h
  exact ⟨u,hu,hc,hx⟩

theorem blockMargin {k : Nat} (hm : 10000*58063^k ≤ 58064^k) :
    (5000*6250^k)*58063^k ≤ 3629^k*100000^k := by
  calc
    _ = 6250^k * (5000*58063^k) := by ac_rfl
    _ ≤ 6250^k * (10000*58063^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ 6250^k*58064^k := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [← Nat.mul_pow, ← Nat.mul_pow]

theorem hitRate {S U k m : Nat} (hm : 10000*58063^k ≤ 58064^k)
    (hit : S*(3629^k)^m ≤ U*(5000*6250^k)^m) :
    S*58063^(k*m) ≤ U*100000^(k*m) := by
  have hb := Nat.pow_le_pow_left (blockMargin hm) m
  rw [Nat.mul_pow (5000*6250^k), Nat.mul_pow (3629^k)] at hb
  rw [Nat.pow_mul, Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right (c:=(3629^k)^m) _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    _ = S*(3629^k)^m*(58063^k)^m := by ac_rfl
    _ ≤ U*(5000*6250^k)^m*(58063^k)^m := Nat.mul_le_mul_right _ hit
    _ = U*((5000*6250^k)^m*(58063^k)^m) := Nat.mul_assoc _ _ _
    _ ≤ U*((3629^k)^m*(100000^k)^m) := Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

/-- The pending argument, explicitly scoped at the pre-amplification hit rate.
J is a uniform integer key-budget factor, not the reciprocal angular tolerance. -/
def Family (J : Nat) : Prop :=
  ∀ t N : Nat, 0<t → 0<N → N≤Q t^(s*51*t) →
  ∃ (S : Nat) (F : Nat → Nat → Nat) (H : Nat → Nat → Int) (w : Int),
    0<S ∧ 0<w ∧
    (∀ i<N, S*(3629^s)^(51*t) ≤
       total (fun j => F j i) S * (5000*6250^s)^(51*t)) ∧
    (∀ j<S, IsIndicator (F j)) ∧ (∀ j<S, Supported N (F j)) ∧
    (∀ j<S, FoldAll.Pays N (F j) (H j) w) ∧
    (∀ j<S, ∀ i<N, F j i=1 →
      0≤H j i ∧ H j i<((J*(51*t)*Q t^2:Nat):Int)*w)

theorem everyLength {J : Nat} (hJ : 0<J) (family : Family J)
    (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤cap t ∧ (t=1 ∨ cap (t-1)<N) ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J*t*2^(80*s*t)*total G N := by
  obtain ⟨t,ht,hcap,hprev⟩ := chooseScale hn
  obtain ⟨S,F,H,w,hS,hw,hits,hf,hs,hp,hr⟩ :=
    family t N ht hn (Nat.le_trans hcap (FoldScale.capacity t))
  have pos : 0<J*(51*t)*Q t^2 :=
    Nat.mul_pos (Nat.mul_pos hJ (Nat.mul_pos (by decide) ht))
      (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨G,hg⟩ := OddTransfer.acceptedEndpoint hn ht hS hcap F H w hw
    (fun i hi => hitRate FoldScale.millionMargin (hits i hi)) hf hs hp pos hr
  exact ⟨t,G,ht,hcap,hprev,hg⟩

end FoldEnvelope
#print axioms FoldEnvelope.leastAbove
#print axioms FoldEnvelope.chooseScale
#print axioms FoldEnvelope.blockMargin
#print axioms FoldEnvelope.hitRate
#print axioms FoldEnvelope.everyLength
