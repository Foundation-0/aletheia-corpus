import Erdos1183.CleanJointSample
import Erdos1183.CleanJointPath

/-!
A successful earlier path times its final gate has exactly the
advertised nominal rate. The estimate on its absence will retain
the original reserved factor at its own site.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

variable [DecidableEq ι]

namespace Combined
variable (h : Combined P S H K A B D U i J g)
    (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U) (hx : x ∈ H)
include h

theorem large : 16 ≤ J := le_trans (by decide : 16 ≤ 100) (P.large.trans h.young.le)

theorem valid_price :
    finalRate (budget J) J ∈ Set.Icc (0:ℝ) (Zrate J) := by
  have hs := (P.ready _ h.young).scale J le_rfl (2^J)
    (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨(final_pos hs.large.1 hs.pos).le,(final_le h.large hs.pos.le 0).trans ?_⟩
  exact (div_le_one (Zrate_pos J)).mp hs.first.2

include hd hx

theorem earlier_iff (f : ι → Bool) : f ∈ outside P J x read ↔
    a ∈ p.hit x J ∧ f ∈ passes (path p J (group J-1) x) :=
  exact_ticket hd (h.legal hx) h.low h.bound (Nat.sub_le _ _)

theorem earlier_reads :
    Reads (κ := fun _ : ι => Bool) (path p J (group J-1) x) (other P J p b read x) := by
  intro f f' he
  have hh : (f ∈ outside P J x read) = (f' ∈ outside P J x read) := by
    rw [h.earlier_iff hd hx,h.earlier_iff hd hx]
    exact congrArg (fun t : Prop => a ∈ p.hit x J ∧ t) (reads_passes _ f f' he)
  simp only [other,ind,cut,hh]

include hv

theorem amount [Fintype ι] :
    (b (p.trial J (group J) x)).1 * b.law.P (outside P J x read) * p.cost x J =
      finalRate (budget J) J * ind (p.hit x J) a := by
  by_cases ha : a ∈ p.hit x J
  · have he : outside P J x read = passes (path p J (group J-1) x) := by
      ext f
      exact (h.earlier_iff hd hx f).trans (and_iff_right ha)
    rw [he,ind_of_mem ha,mul_one,b.passes_price,
      hd.rate _ h.low h.bound _ le_rfl _ (h.legal hx),mul_assoc,
      exact_price hd hv (h.legal hx) h.low h.bound (Nat.sub_le _ _) h.large,
      gate_positive _ _ _ _ (group_pos J),mul_comm]
    have hp := group_pos J
    have ht := density_transition (R := budget J) h.large
      (show group J-1 < group J by omega)
    rwa [Nat.sub_add_cancel hp,density_final] at ht
  have he : outside P J x read = ∅ :=
    Set.eq_empty_of_forall_notMem fun f hf => ha ((h.earlier_iff hd hx f).mp hf).1
  rw [he,empty_mass,mul_zero,zero_mul,ind_of_notMem ha,mul_zero]

theorem factor [Fintype ι] (hp : 0 < p.cost x J) :
    b.law.E (other P J p b read x) =
      1 - finalRate (budget J) J / p.cost x J * ind (p.hit x J) a := by
  let q := (b (p.trial J (group J) x)).1
  have he : q * b.law.P (outside P J x read) =
      finalRate (budget J) J / p.cost x J * ind (p.hit x J) a := by
    rw [div_mul_eq_mul_div,eq_div_iff hp.ne']
    exact h.amount hd hv hx
  have ht : other P J p b read x =
      fun f => 1 + -q * ind (outside P J x read) f := by
    funext f
    rw [other,sub_eq_add_neg,neg_mul]
  rw [ht,E_add,E_const,E_mul,neg_mul,sub_eq_add_neg,← he]
  rfl

end Combined

end
end Erdos1183.World.Scan
