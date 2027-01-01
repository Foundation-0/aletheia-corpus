import Erdos1183.SlotCenter

/-! With a parameter z the fine width is floor(P/(qz)), and the main
quadratic width is exactly z² times as large. This makes the auxiliary
quadratic reading a refinement of the main quadratic reading. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {a M L w R z : ℕ} [NeZero R] {banned : Finset ℕ}

def fineWidth (P q z : ℕ) := P/(q*z)
def roughWidth (P q z : ℕ) := fineWidth P q z * z^2

theorem radix_min {q : ℕ} (h : ∀ j, q ≤ p j) : q^m ≤ radix p := by
  simpa [radix] using prod_le_prod (s := (univ : Finset (Fin m))) (f := fun _ => q)
    (g := p) (fun i _ => h i)

structure Precision (P q z B C : ℕ) : Prop where
  pos : 0 < B
  wide : C = B*z^2
  fine_bound : B*(q*z) ≤ P
  enough : P ≤ 2*B*(q*z)
  below : q*C ≤ P*z
  above : P*z ≤ 2*q*C

theorem precision {P q : ℕ} (h : q*z ≤ P) (hq : 0 < q) (hz : 0 < z) :
    Precision P q z (fineWidth P q z) (roughWidth P q z) := by
  let B := fineWidth P q z
  have hb : 0 < B := Nat.div_pos h (by positivity)
  have h1 : B*(q*z) ≤ P := Nat.div_mul_le_self _ _
  have h2 : P ≤ 2*B*(q*z) := by
    have hu : P < (B+1)*(q*z) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (Nat.lt_succ_self (P/(q*z)))
    exact hu.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hb,rfl,h1,h2,?_,?_⟩
  · change q*(B*z^2) ≤ _
    exact le_trans (le_of_eq (show q*(B*z^2) = B*(q*z)*z by ring)) (Nat.mul_le_mul_right _ h1)
  · change _ ≤ 2*q*(B*z^2)
    exact (Nat.mul_le_mul_right z h2).trans_eq (by ring)

theorem phase_clear {b : Choice p} {u t S T D B : ℕ}
    (H : Good b R L w S T D u t) (hu : 2*M ≤ u)
    (ht : 2*M*B ≤ t) (hm : 2*(2*M*B) < radix p) :
    Nonresonant (radix p) (phaseNum b) M B := by
  have : NeZero (radix p) := ⟨by omega⟩
  intro c v hc hv he
  have hc' : c.natAbs ≤ 2*M := by
    rw [← Int.natCast_natAbs] at hc
    exact_mod_cast hc
  have hv' : v.natAbs ≤ 2*M*B := by
    rw [← Int.natCast_natAbs] at hv
    exact_mod_cast hv
  by_contra h
  have hh := H.small c h (hc'.trans hu)
  have eq : ((↑(phaseNum b*c) : ZMod (radix p))).valMinAbs = v := by
    rw [ZMod.valMinAbs_spec,Int.cast_mul,he.symm]
    exact ⟨rfl,by rw [Set.mem_Ioc]; omega⟩
  rw [eq] at hh
  exact hh.not_ge (hv'.trans ht)

variable {P q B C : ℕ}

theorem Precision.envelope (H : Precision P q z B C)
    (hm : 12*M^4 < z) (hq : z^2 ≤ q) :
    2*(2*M*B) < P ∧ 2*M*C < P ∧
      6*M^4*B + 2*M^4*C < P ∧ 12*q*M^4*B < P := by
  have hz : 0 < z := by omega
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hb := H.pos
  have hs : 12*q*M^4*B < P := by
    apply lt_of_lt_of_le _ H.fine_bound
    calc
      _ = 12*M^4*(B*q) := by ring
      _ < z*(B*q) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = _ := by ring
  have hbc : C ≤ B*q := H.wide.le.trans (Nat.mul_le_mul_left B hq)
  have hqb : B ≤ B*q := Nat.le_mul_of_pos_right _ hq'
  have h4 : M ≤ M^4 := Nat.le_self_pow (by decide) M
  have hh := Nat.mul_le_mul h4 hqb
  have hc := Nat.mul_le_mul h4 hbc
  have hc4 := Nat.mul_le_mul_left (M^4) hbc
  have hb4 := Nat.mul_le_mul_left (M^4) hqb
  exact ⟨by linarith only [hh,hs,Nat.zero_le (M*B)],
    by linarith only [hc,hs,Nat.zero_le (M*C)],
    by linarith only [hc4,hb4,hs,Nat.zero_le (M^4*(B*q))],hs⟩


theorem Precision.area (H : Precision P q z B C)
    (hL : 2*m*L^2 ≤ z) : m*L^2*P ≤ q*C := by
  have h' := (Nat.mul_le_mul_left P hL).trans H.above
  linarith only [h']

theorem Precision.threshold (H : Precision P q z B C)
    (ha : 0 < a) (hm : 2*M ≤ z) (hq : a^100 ≤ q) :
    2*M*B ≤ P/a^80 := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hqa : a^80 ≤ q := (Nat.pow_le_pow_right ha (by decide : 80 ≤ 100)).trans hq
  calc
    _ ≤ (z*B)*q := Nat.mul_le_mul (Nat.mul_le_mul_right B hm) hqa
    _ = B*(q*z) := by ring
    _ ≤ P := H.fine_bound

theorem Precision.cg (H : Precision P q z B C) (hz : 0 < z) : 0 < C := by
  have := H.pos
  rw [H.wide]
  positivity

end
end Erdos1183.Slot
