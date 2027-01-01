import Erdos1183.Exceptional

/-! The short-order part of the Fourier expansion has at most L² terms. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


theorem low_bound (L : ℕ) :
    ((univ : Finset (ZMod R)).filter (fun z => ¬ High L z)).card ≤ L^2 := by
  let S := (univ : Finset (ZMod R)).filter fun z => ¬ High L z
  have ex : ∀ z ∈ S, ∃ h : ℕ, 0 < h ∧ h < L ∧ (h : ZMod R)*z = 0 := by
    intro z hz
    have h := (mem_filter.mp hz).2
    unfold High at h
    push Not at h
    exact h
  have ex' : ∀ z : S, ∃ h : ℕ, 0 < h ∧ h < L ∧ (h : ZMod R)*z.val = 0 :=
    fun z => ex _ z.property
  choose h hh using ex'
  have hd : ∀ z : S, R ∣ h z * z.val.val := by
    intro z
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
    exact (hh z).2.2
  have hr : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  let g (z : S) := (h z, h z * z.val.val / R)
  have mem : ∀ z, g z ∈ range L ×ˢ range L := by
    intro z
    apply mem_product.mpr
    refine ⟨mem_range.mpr (hh z).2.1,mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr ?_)⟩
    have ht := Nat.mul_lt_mul_of_pos_left z.val.val_lt (hh z).1
    exact ht.trans (Nat.mul_lt_mul_of_pos_right (hh z).2.1 hr)
  have hi : Function.Injective g := by
    intro x y e
    have h1 : h x = h y := congrArg Prod.fst e
    have h2 : h x * x.val.val / R = h y * y.val.val / R := congrArg Prod.snd e
    have h3 : h x * x.val.val = h y * y.val.val := by
      calc
        _ = _ := (Nat.div_mul_cancel (hd x)).symm
        _ = _ := by rw [h2,Nat.div_mul_cancel (hd y)]
    rw [← h1] at h3
    exact Subtype.ext (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (hh x).1 h3))
  have hc := card_le_card_of_injOn g (s := univ) (t := range L ×ˢ range L)
    (fun z _ => mem z) hi.injOn
  simpa only [card_univ,Fintype.card_coe,card_product,card_range,sq] using hc

end
end Erdos1183.Slot
