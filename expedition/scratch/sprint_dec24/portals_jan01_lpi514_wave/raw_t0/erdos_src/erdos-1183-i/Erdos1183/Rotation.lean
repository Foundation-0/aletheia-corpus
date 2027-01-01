import Erdos1183.SmallPhase
import Erdos1183.Narrow

/-! Simultaneous choice of primes, rotations and Fourier weights with explicit
room for all bad events. All sizes and constants are finite input data. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def volume (p : Fin m → ℕ) : ℕ := ∏ i, (p i-1)

theorem volume_pos (hp : ∀ i, (p i).Prime) : 0 < volume p := by
  apply prod_pos
  intro i _
  have := (hp i).two_le
  omega

theorem drawings_prob (hp : ∀ i, (p i).Prime) (s : Finset (Choice p)) :
    (drawings hp).P (s : Set (Choice p)) = (s.card : ℝ) / volume p := by
  have hm : ∀ x, (drawings hp).mass x = (volume p : ℝ)⁻¹ := by
    intro x
    simp only [drawings,Law.product,draw,Law.uniform,Fintype.card_fin,volume,
      Nat.cast_prod,prod_inv_distrib]
  rw [Law.P,Law.E]
  simp only [hm,Law.ind,Law.cut,Set.mem_setOf_eq,Finset.mem_coe,← mul_sum]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp [div_eq_inv_mul]

def expense (m L w X Y D u t : ℕ) : ℕ :=
    ((2*u+1)*(2*t+1)*2^m + (2*L+1)^m*(2*X))
    + ((2*w+1)^m*(2*Y) + (2*w+1)^m*(2*D))

structure Good (b : Choice p) (R : ℕ) [NeZero R] (L w X Y D u t : ℕ) : Prop where
  mixed : Mixed L R (coefficient R p b)
  small : ∀ c : ℤ, c ≠ 0 → c.natAbs ≤ u →
    t < (((phaseNum b*c : ℤ) : ZMod (radix p)).valMinAbs).natAbs
  gap : ∀ g : ℤ, g ≠ 0 → Short b L g → X < g.natAbs
  wide : ∀ g : ℤ, g ≠ 0 → Short b w g → Y < g.natAbs
  drift : ∀ g : ℤ, ¬ (radix p : ℤ) ∣ g → Short b w g →
    D < (((phaseNum b*g : ℤ) : ZMod (radix p)).valMinAbs).natAbs

variable {L w X Y D u t R : ℕ} [NeZero R]

theorem choose_rotation (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hL : 0 < L) (hu : ∀ i, u < p i)
    (hs : spectralCost L p R ≤ R * (3*(L:ℝ))^m)
    (hlarge : 4*R^2*3^m ≤ L^m)
    (hb : 2*expense m L w X Y D u t ≤ volume p) :
    ∃ b : Choice p, Good b R L w X Y D u t := by
  let S := (univ.filter (SmallFailure (p := p) u t) ∪ univ.filter (Danger false L X)) ∪
    (univ.filter (Danger (p := p) false w Y) ∪ univ.filter (Danger true w D))
  have hc : S.card ≤ expense m L w X Y D u t :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (small_failure_count hp hi hu t)
        (danger_count hp hi false L X)))
      ((card_union_le _ _).trans (Nat.add_le_add (danger_count hp hi false w Y)
        (danger_count hp hi true w D))))
  have hP : (drawings hp).P (S : Set (Choice p)) ≤ 1/2 := by
    rw [drawings_prob,div_le_div_iff₀ (by exact_mod_cast volume_pos hp) (by norm_num),
      one_mul,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left 2 hc).trans hb
  obtain ⟨b,he,hm⟩ := choose_mixed hL hp hs (by exact_mod_cast hlarge) hP
  simp only [S,mem_coe,mem_union,mem_filter,mem_univ,true_and,not_or] at he
  refine ⟨b,hm,?_,fun _ => gap_of_avoid he.1.2,fun _ => gap_of_avoid he.2.1,
    fun _ => drift_of_avoid hp hi he.2.2⟩
  intro c hn hc
  exact lt_of_not_ge fun ht => he.1.1 ⟨c,hn,hc,ht⟩

end
end Erdos1183.Slot
