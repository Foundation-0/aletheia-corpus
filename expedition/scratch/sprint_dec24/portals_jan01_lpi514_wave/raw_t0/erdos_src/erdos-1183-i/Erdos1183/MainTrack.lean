import Erdos1183.MainLabel

/-! Additive bound for all main labels along any retained collection
of common-midpoint pairs. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {b : Choice p} {M q L B C : ℤ}
    {α : Type*} [LinearOrder α] {s r t : Finset α} {h x y : α → ℤ}

theorem sq_sub_dvd_four {a b : ℤ} (h : (2:ℤ) ∣ a-b) : (4:ℤ) ∣ a^2-b^2 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*(b+k),?_⟩
  rw [show a = b+2*k by omega]
  ring

theorem Tame.line (H : Tame b M q L B C) (hh : Lengths s h M)
    (hc : Carrier s h x y M)
    (he : ∀ i ∈ s, main b L B C (x i) = main b L B C (y i)) :
    OnLine s h (diff x y) := by
  refine phase_line (f := linDelta (radix p) (phaseNum b) x y) hh hc.slope ?_
    (fun i _ => linDelta_cast _ _ _ _ i) H.clear
  exact fun i hi => delta_bound H.bpos (same_phase (he i hi))

theorem Tame.paired (H : Tame b M q L B C) (hh : Lengths s h M)
    (hc : Carrier s h x y M) (hr : FlatOn s r h) (ht : FlatOn r t h)
    (he : ∀ i ∈ s, main b L B C (x i) = main b L B C (y i)) :
    Track t (fun i => main b L B C (x i)) (8*m+20) := by
  have hg := H.line hh hc he
  let v := fun i => smallVector b (x i) (y i)
  have hv : ∀ j, OnLine s h (fun i => v i j) := by
    intro j
    apply projected_line hh (fun i hi => smallVector_bound H.lpos (he i hi) j)
      (H.short.trans_le (H.lower j)) hg (amp b j)
    exact fun i _ => linDelta_cast (p j) (amp b j) x y i
  have hst : t ⊆ s := ht.1.trans hr.1
  have hco : Track t (fun i j => modBin (p j) L (amp b j*x i)) (∑ _j : Fin m, 8) := by
    apply track_pi (fun j i => modBin (p j) L (amp b j*x i)) (fun _ => 8)
    intro j
    exact (linear_track hh hc hr hg H.lpos (H.narrow j) (H.short.trans_le (H.lower j))
      (H.odd j) (fun i hi => congrFun (congrArg Prod.fst (he i hi)) j)).restrict ht.1
  have hph : Track t (fun i => modBin (radix p) B (phaseNum b*x i)) 8 :=
    (linear_track hh hc hr hg H.bpos H.bsmall H.fine H.odd_radix
      (fun i hi => same_phase (he i hi))).restrict ht.1
  have hq : Track t (fun i => modBin (radix p) C (phaseNum b*x i^2)) 12 := by
    apply quadratic_track (Q := fun i => sqValue p (v i)) hh hc hr ht hg H.cpos H.csmall
      H.rough (H.odd_radix.pow_left 2) (fun i hi => same_rough (he i hi))
    · exact fun i _ => (smallVector_rep H.prime b (x i) (y i)).phase H.prime
    · exact fun i hi => ⟨sq_nn _ _,H.smallValue (he i (hst hi))⟩
    · intro i hi j hj
      unfold sqValue
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro a _
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (sq_sub_dvd_four (hr.even (hv a) (ht.1 hi) (ht.1 hj))) _
    · apply Bend.sum univ (fun j i => (cofactor p j : ℤ)*v i j^2)
      intro j _
      exact (((hv j).restrict hst).square
        (hh.restrict hst).ordered.monotoneOn).scale (Int.natCast_nonneg _)
  have hh' := hco.pair (hph.pair hq)
  simpa only [main,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm m (8:ℕ)] using hh'

end
end Erdos1183.Slot
