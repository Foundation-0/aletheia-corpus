module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainMetric

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations
namespace Chain
open ShiftLat
variable {L : Type*} [Lattice L] [ShiftLat L]

private theorem integrableOn_low (F H : Chain L) :
    IntegrableOn (fun β => val (ShiftLat.shift β F.pt) - val (H.pt ⊓ ShiftLat.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (ell F H) (Ioi (-0)) := by rw [neg_zero]; exact integrableOn_ell F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : ShiftLat.shift β (ShiftLat.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shift_zero]
  dsimp only
  rw [ell, ← rel_shift β, back, ValLat.rel, inf_comm]

theorem dist_sq_sub_dist_sq (F H H' : Chain L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftLat.shift β F.pt) - val (H'.pt ⊓ ShiftLat.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : Chain L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftLat.shift β F.pt)) (Ioi 0) :=
    fun H => integrableOn_ell H F
  have e₁ : EqOn (fun β => (val (ShiftLat.shift β F.pt) - val (H'.pt ⊓ ShiftLat.shift β F.pt)) -
      (val (ShiftLat.shift β F.pt) - val (H.pt ⊓ ShiftLat.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLat.shift β F.pt) - val (H'.pt ⊓ ShiftLat.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ ShiftLat.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftLat.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLat.shift β F.pt) - val (H'.pt ⊓ ShiftLat.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrableOn_low F H').sub (integrableOn_low F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrableOn_low F H') (integrableOn_low F H), integral_sub (high H') (high H), sub_div,
    half_dist_sq, half_dist_sq]
  ring

end Chain
end AbcFoundations
