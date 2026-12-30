module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.Fil.Opp
open HCone
variable {L : Type*} [RkLat L] {n n' m m' x z : Fil L} (h : Opp n n')
include h

theorem nrm_eq : nrm n' = nrm n := (opp_nrm h).1
theorem par (hz : Keeps n n' z) : Par n n' z := h.keeps_iff_par.1 hz
theorem keeps_of_le (hz : 0 ≤ ip z n + ip z n') : Keeps n n' z := (h.keeps_iff z).2 (le_antisymm (h.ip_add_ip_nonpos z) hz)
theorem inner_eq_neg_inner (hz : Keeps n n' z) : ip z n' = -ip z n := eq_neg_of_add_eq_zero_right (h.par hz)
theorem inner_box_smul_of_keeps (hx : Keeps n n' x) (hz : Keeps n n' z) (t : ℝ≥0) :
    ip z (x ⊞₂ t • n) = ip z x + t * ip z n := by
  rw [(h.smul t).inner_box_of_keeps (h.smul_keeps hx t) (h.smul_keeps hz t), coneInner_smul_right]
theorem box (hm : Opp m m') (h₁ : Keeps n n' m) (h₂ : Keeps n n' m') : Opp (m ⊞₂ n) (m' ⊞₂ n') :=
  (opp_box h hm (h.par h₁) (h.par h₂)).1
theorem box_keeps (hm : Opp m m') (h₁ : Keeps n n' m) (h₂ : Keeps n n' m') (hz : Keeps n n' z)
    (hz' : Keeps m m' z) : Keeps (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).keeps_iff_par.2 ((opp_box h hm (h.par h₁) (h.par h₂)).2 z (h.par hz) (hm.par hz'))

end AbcFoundations.Fil.Opp
