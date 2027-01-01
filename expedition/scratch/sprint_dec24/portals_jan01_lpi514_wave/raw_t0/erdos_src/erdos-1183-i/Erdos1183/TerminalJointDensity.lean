import Erdos1183.TerminalJointWins

/-! If the geometric exceptional set is large, at least one
designated pair of temporal positions and one leading slot occur
for a positive fraction of all geometrically possible starts. -/

namespace Erdos1183.Terminal.Giant

open Finset Angle
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {S : Finset ℕ} {primary p q : RunRow}
variable {n X C δ w c A H k Z d t b l r F : ℕ}

structure Budget (U : Angle.Frame ι M key) (A H C k Z : ℕ) : Prop where
  pos : 0 < Z
  nonzero : 0 < k
  reserve : 2*C*((A+1)*(A+1)*Fintype.card ι) ≤ k
  error : k*(16+112*H) ≤ Z
  gain : ∀ i, (Z:ℤ) ≤ (U.data i).Z

theorem count_fraction (hp : 0 < Z) (hs : n+1 ≤ C*t)
    (hd : 2*C*b ≤ k) (he : k*F ≤ Z) (hc : t*Z ≤ b*(l*Z+F*n)) :
    n+1 ≤ k*l := by
  have hh : 2*((n+1)*Z) ≤ k*l*Z + Z*n := calc
    _ ≤ 2*((C*t)*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = 2*C*(t*Z) := by ring
    _ ≤ 2*C*(b*(l*Z+F*n)) := Nat.mul_le_mul_left _ hc
    _ = 2*C*b*(l*Z+F*n) := by ring
    _ ≤ k*(l*Z+F*n) := Nat.mul_le_mul_right _ hd
    _ = k*l*Z + k*F*n := by ring
    _ ≤ k*l*Z + Z*n := Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm Z n] at hh
  exact Nat.le_of_mul_le_mul_right (by rw [Nat.add_mul,Nat.one_mul]; omega) hp

namespace Budget

variable (B : Budget U A H C k Z)
include B

theorem size (hp : p.gaps ≤ A) (hq : q.gaps ≤ A) :
    2*C*((p.gaps+1)*(q.gaps+1)*Fintype.card ι) ≤ k :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.succ_le_succ hp) (Nat.succ_le_succ hq)))).trans B.reserve

theorem sparse (hp : p.gaps ≤ A) (hq : q.gaps ≤ A) (hd : d ≤ H*n)
    (hw : w+δ+δ+2*c ≤ (p.sites 0 ∪ q.sites 0).card)
    (hl : n+1 ≤ C*(Angle.sparse key p q n δ δ w).card) :
    ∃ t l i, ((t,l),i) ∈ nominees U p q c d ∧
      n+1 ≤ k*(long U p q d n t l i).card := by
  by_contra! hn
  have hh : ∀ z ∈ nominees U p q c d,
      (long U p q d n z.1.1 z.1.2 z.2).card ≤ n/k := by
    rintro ⟨⟨t,l⟩,i⟩ hz
    apply (Nat.le_div_iff_mul_le B.nonzero).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt_succ (hn t l i hz)
  have hcc : (Angle.sparse key p q n δ δ w).card*Z ≤
      (p.gaps+1)*(q.gaps+1)*Fintype.card ι*((n/k)*Z+(16+112*H)*n) := by
    have h' := sparse_count (Int.natCast_nonneg d) hw (Int.natCast_nonneg H)
      (by exact_mod_cast hd) B.gain (Int.natCast_nonneg Z) hh
    exact_mod_cast h'
  have := (count_fraction B.pos hl (B.size hp hq) B.error hcc).trans
    (Nat.mul_div_le n k)
  omega

theorem nominate (hp : p.gaps ≤ A) (hq : q.gaps ≤ A) (hd : d ≤ H*n)
    (hw : w+δ+δ+2*c ≤ (p.sites 0 ∪ q.sites 0).card)
    (hwins : JointWins S key primary p q n X C δ w) :
    (success S n [primary,p,q]).card ≤ X ∨
      ∃ t l i, ((t,l),i) ∈ nominees U p q c d ∧
        n+1 ≤ k*(long U p q d n t l i).card :=
  hwins.imp_right (B.sparse hp hq hd hw)

theorem overlap (hp : primary.gaps ≤ A) (hq : p.gaps ≤ A)
    (hu : (primary.gaps:ℤ) ≤ M) (hv : (p.gaps:ℤ) ≤ M)
    (hm : primary.gaps*primary.step < (c+1)*p.step)
    (hw : w+2+c ≤ (primary.gaps+1-δ)+(p.gaps+1-δ)) (hd : primary.step ≤ H*n)
    (hwins : OverlapWins S key primary p n X C δ w) :
    (success S n [primary,p]).card ≤ X := by
  apply hwins.resolve_right
  intro h
  let D := thin key primary p n (primary.gaps+1-δ) (p.gaps+1-δ) w
  have hcc : D.card*Z ≤
      (primary.gaps+1)*(p.gaps+1)*Fintype.card ι*(0*Z+(16+112*H)*n) := by
    rw [zero_mul,zero_add]
    have h' := thin_count hu hv hm hw (Int.natCast_nonneg H)
      (by exact_mod_cast hd) B.gain
    exact_mod_cast h'
  have := count_fraction B.pos h (B.size hp hq) B.error hcc
  omega

end Budget
end
end Erdos1183.Terminal.Giant
