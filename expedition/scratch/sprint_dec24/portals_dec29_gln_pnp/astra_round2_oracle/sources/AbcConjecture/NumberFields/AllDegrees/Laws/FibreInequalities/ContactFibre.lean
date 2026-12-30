import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactStatement
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals
import AbcConjecture.Foundations.Places.Real.Limits.SlimSequences

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace ContactFibre

variable (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k)

theorem bAt_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.bAt ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl ℓ).bar_bot, Closed.bSub_bot n.pt.2]

theorem bAt_top (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.pl ℓ).vol n = 0) :
    A.B.bAt ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed.bSub_top (ι := Unit) n.pt.2
  rw [Closed.pow_unit] at top
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl ℓ).bar_top, top]
  exact mul_eq_zero_of_right _ hn

theorem b_eq_sum (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IsIntegerLabel y R) {n : A.X ℓ} (hn : (A.pl ℓ).vol n = 0) :
    (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.bAt ℓ (y.step i) n := by
  rw [(A.pl ℓ).b_eq_integral y ((mesh_iff_intLab.2 hy).finite_range one_pos) n hn]
  simp only [← A.B.bar_unit]
  exact hy.integral_step (fun S => A.B.bAt ℓ S n) (bAt_bot A ℓ n) (bAt_top A ℓ hn)

theorem castMatrix_ev_eq_evRow (u : ℤ) (e : ℕ) : intCastMatrix₂ A.F (Contact.ev u e) = evRow ((u : A.F), 1) e := by
  ext r i
  simp [evRow]

theorem sum_idx (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.RR : ℤ)) E.RR, f (E.idx i) =
    ∑ e ∈ Finset.range (2 * E.RR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.RR - i).toNat) (fun e => E.RR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.idx, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_rho : ∑ e ∈ Finset.range (2 * E.RR), E.rho (e + 1) = E.RR + ∑ v, (E.z v).mean := by
  have large := E.length_Gamma_large 0
  have zero : FiniteLengthSystem.lg (E.Gam 0) = 0 := by rw [PP.Sub.eq_of_isEmpty (E.Gam 0) ⊥, FiniteLengthSystem.length_bot₂]
  rw [zero_add (2 * E.RR)] at large
  refine (Finset.sum_range_sub (fun e => FiniteLengthSystem.lg (E.Gam e)) _).trans ?_
  rw [zero, large, A.mass, Finset.sum_add_distrib]
  simp [Data.RR, add_comm]

theorem conInt_labelWordSubbundle_zero (z : A.M.F) (R : ℕ) : (E.labelWordSubbundle 0).conInt 1 z R = 0 := by
  have e : E.labelWordSubbundle 0 = Subbundle₂.const ⊥ := Subbundle₂.ext (funext fun e' => (E.hFam_zero e').trans (Subbundle₂.const_bot e').symm)
  rw [e, Subbundle₂.conInt, Subbundle₂.const_jet _ (by simp), Subbundle₂.const_rk, directSumSub_bot, bot_inf_eq, FiniteLengthSystem.length_bot₂, FiniteLengthSystem.length_bot₂,
    mul_zero, sub_zero]

theorem conInt_labelWordSubbundle_top {z : A.M.F} {R : ℕ} (hz : IsIntegerLabel z R) {e : ℕ} (he : 2 * E.RR < e) :
    (E.labelWordSubbundle e).conInt 1 z R = z.mean := by
  have top : E.labelWordSubbundle e = Subbundle₂.const ⊤ := Subbundle₂.ext (funext fun e' => (E.hFam_top he e').trans (Subbundle₂.const_top e').symm)
  rw [top, Subbundle₂.conInt, Subbundle₂.const_jet _ (by simp), Subbundle₂.const_rk, directSumSub_top, top_inf_eq, filtrationLattice, length_directSumSub,
    Fin.sum_univ_eq_sum_range fun i => FiniteLengthSystem.lg (z.step (R - i)), ← hz.mean_eq, FiniteLengthSystem.mass, add_sub_cancel_right]

theorem conInt_eq_sum {z : A.M.F} {R : ℕ} (hz : IsIntegerLabel z R) : (E.h A.mass).conInt 1 z R =
    ∑ e ∈ Finset.range (2 * E.RR), (E.labelWordSubbundle (e + 1)).conInt 1 z R - E.RR * z.mean := by
  have ae : (fun a : ℝ => (E.labelWordSubbundle (E.idx a)).conInt 1 z R - if a < 0 then z.mean else 0) =ᵐ[volume]
      fun a => (E.labelWordSubbundle (E.idx a)).conInt 1 z R - if a ≤ 0 then z.mean else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.RR : ℤ)) E.RR, (if (i : ℝ) ≤ 0 then z.mean else 0) = E.RR * z.mean := by
    have : (Finset.Ioc (-(E.RR : ℤ)) E.RR).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.RR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_of_mesh one_pos (r := E.RR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_idx A E fun e => (E.labelWordSubbundle e).conInt 1 z R]
  · simp only [div_one, one_mul, Data.idx, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.RR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [conInt_labelWordSubbundle_top A E hz (by rw [Data.idx]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.RR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.idx a = 0 by rw [Data.idx]; omega, conInt_labelWordSubbundle_zero,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end ContactFibre

open ContactFibre in
theorem contactFibre (h : ContactStep) : ContactFibre := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.intLab_fib hoff.1
  rw [E.hnCurve_fiber_of_off hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.RR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [b_eq_sum A ℓ lab ((A.pl ℓ).nu_ray_laws _ 0).2.1]
  simp only [E.fib_step hoff, ← castMatrix_ev_eq_evRow]
  rw [sum_idx A E fun e => A.B.bAt ℓ ((E.Gam e).map (intCastMatrix₂ A.F (Contact.ev u e))) _, conInt_eq_sum A E hz, tauZero]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_rho A E]
  ring

end AbcNumberFields.DegreeFree.Laws.CurveB
