import Erdos1183.TerminalRecipeFit

/-! Payments before the branch between a local angular event and
a projected crossing. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i j : ℕ}
variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}

theorem Geometry.power (G : P.Geometry U) (hj : j ≤ 200) :
    ((P.F^j:ℕ):ℤ) ≤ M :=
  (show ((P.F^j:ℕ):ℤ) ≤ ((P.F^200:ℕ):ℤ) by exact_mod_cast P.power hj).trans G.frame

namespace Valid
variable (H : P.Valid)
include H

theorem succ_cap : P.cap+1 ≤ P.F := H.levels.trans H.two

theorem twice : 2 ≤ P.F := le_trans (by decide) H.bits

theorem coef : 2*P.cap+2 ≤ P.F^2 := by
  rw [show 2*P.cap+2 = 2*(P.cap+1) by ring,sq]
  exact Nat.mul_le_mul H.twice H.succ_cap

theorem giant (i : ℕ) : P.giant i ≤ P.F^2*2^i :=
  Nat.mul_le_mul_right _ ((Nat.le_succ _).trans H.coef)

theorem potential (hi : i ∈ P.bands) : (H.scope hi).E ≤ P.F^3*2^i := by
  refine (Nat.mul_le_mul H.q (H.giant i)).trans ?_
  exact le_of_eq (by ring)

theorem perturb (hi : i ∈ P.bands) : (H.scope hi).E ≤ P.F^4*P.N := by
  refine (H.potential hi).trans ((Nat.mul_le_mul_left _ ((H.high hi).trans
    (Nat.mul_le_mul_right _ H.unit))).trans ?_)
  exact le_of_eq (by ring)

theorem budget (G : P.Geometry U) :
    Budget U P.cap (4*P.F^8) (P.F^24) (P.F^28) (P.F^40) := by
  have ht : 16+112*(4*P.F^8) ≤ P.F^11 := by
    have hv : 16 ≤ P.F^10 := (show 16 ≤ P.F from le_trans (by decide) H.bits).trans
      (Nat.le_self_pow (by decide) _)
    have hk : 112 ≤ P.F := le_trans (by decide) H.bits
    have hs : 4 ≤ P.F := le_trans (by decide) H.bits
    apply add_power H.twice hv
    exact (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hs)).trans (le_of_eq (by ring))
  refine ⟨Nat.pow_pos P.positive,Nat.pow_pos P.positive,?_,?_,?_⟩
  · refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ H.twice) (Nat.mul_le_mul
      (Nat.mul_le_mul H.succ_cap H.succ_cap) G.slots)).trans ?_
    exact le_of_eq (by ring)
  · exact (mul_power le_rfl ht).trans (P.power (by decide : 28+11 ≤ 40))
  · intro l
    exact (show ((P.F^40:ℕ):ℤ) ≤ ((P.F^48:ℕ):ℤ) by
      exact_mod_cast P.power (by decide : 40 ≤ 48)).trans (G.gain _)


omit H in
theorem angularRoom (G : P.Geometry U) : (P.F:ℤ) ≤ M := by
  simpa only [pow_one] using G.power (by decide : 1 ≤ 200)

theorem rate (G : P.Geometry U) (hi : i ∈ P.bands) :
    Rates U (H.scope hi) (2^i) (P.F^128) := by
  have h₁ : 128 * P.F^128 ≤ P.F^129 := by
    rw [pow_succ' P.F 128]
    exact Nat.mul_le_mul_right _ ((show 128 ≤ 256 by decide).trans H.bits)
  have h₂ : 2*(H.scope hi).E ≤ P.F^4*2^i := by
    exact (Nat.mul_le_mul H.twice (H.potential hi)).trans (le_of_eq (by ring))
  refine ⟨Nat.pow_pos P.positive,?_,?_,H.active,?_⟩
  · exact (show 128*((P.F^128:ℕ):ℤ) ≤ ((P.F^129:ℕ):ℤ) by exact_mod_cast h₁).trans
      (G.power (by decide))
  · exact (show (P.q:ℤ) ≤ (P.F:ℤ) by exact_mod_cast H.q).trans (angularRoom G)
  · have hm : 1 ≤ M := by
      have he := angularRoom G
      have := P.positive
      omega
    have hs : ((P.F^4:ℕ):ℤ) ≤ 3*M^2 := (G.power (by decide)).trans (by nlinarith)
    exact (show 2*((H.scope hi).E:ℤ) ≤ ((P.F^4:ℕ):ℤ) * ((2^i:ℕ):ℤ)
      by exact_mod_cast h₂).trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))

theorem size_bound (G : P.Geometry U) {x : ℕ} (hx : x ≤ P.F^6*P.N) :
    ((P.N+x:ℕ):ℤ) ≤ M*P.N := by
  have h : P.N+x ≤ P.F^7*P.N := by
    have hq : P.N ≤ P.F^6*P.N := Nat.le_mul_of_pos_left _ (Nat.pow_pos P.positive)
    refine (Nat.add_le_add hq hx).trans ?_
    rw [← two_mul,pow_succ' P.F 6,mul_assoc P.F]
    exact Nat.mul_le_mul_right _ H.twice
  exact (show ((P.N+x:ℕ):ℤ) ≤ ((P.F^7:ℕ):ℤ)*P.N by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_right (G.power (by decide)) (Nat.cast_nonneg _))

theorem span (G : P.Geometry U) (hi : i ∈ P.bands) :
    ((P.N+P.q*((H.scope hi).E+(H.scope hi).E):ℕ):ℤ) ≤ M*P.N := by
  apply H.size_bound G
  rw [← two_mul]
  exact (Nat.mul_le_mul H.q (Nat.mul_le_mul H.twice (H.perturb hi))).trans
    (le_of_eq (by ring))

theorem good (G : P.Geometry U) (hi : i ∈ P.bands) :
    (P.plan i).Good (H.scope hi) U :=
  ⟨H.pos,by change P.f ≤ P.b; have := H.flat; omega,
    by change P.p ≤ P.big; unfold big; omega,below i,H.tiny_charge i,
    fun _ he => H.allowed he, fun _ _ he hf => H.compare he hf,
    fun _ he => he.2.2.le.trans (H.reach hi),
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (H.reach hi),
    (show (P.cap:ℤ) ≤ (P.F:ℤ) by exact_mod_cast H.cap).trans (angularRoom G),
    H.budget G,H.rate G hi,fun _ => H.fit hi⟩

end Valid
end
end Erdos1183.Terminal.Run.Recipe
