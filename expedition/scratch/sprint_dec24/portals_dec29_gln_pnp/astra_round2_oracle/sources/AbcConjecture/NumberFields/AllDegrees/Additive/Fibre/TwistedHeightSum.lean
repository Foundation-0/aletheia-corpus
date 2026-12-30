import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations HCone AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TwistedHeightSum

theorem bAt_bot (A : Host) (q : Nat.Primes) (n : A.X q) : A.B.bAt q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl q).bar_bot, Closed.bSub_bot n.pt.2]

theorem bAt_top (A : Host) (q : Nat.Primes) {n : A.X q} (hn : (A.pl q).vol n = 0) :
    A.B.bAt q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed.bSub_top (ι := Unit) n.pt.2
  rw [Closed.pow_unit] at top
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl q).bar_top, top]
  exact mul_eq_zero_of_right _ hn

theorem twistedDegree_bot (A : Host) (q : Nat.Primes) (n : A.X q) : twistedDegree A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [twistedDegree, bAt_bot A q n, mul_zero, add_zero]
  exact A.deg_bot

theorem twistedDegree_top (A : Host) (q : Nat.Primes) {n : A.X q} (hn : (A.pl q).vol n = 0) :
    twistedDegree A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [twistedDegree, bAt_top A q hn, mul_zero, add_zero]
  exact A.deg_top

theorem dPhi_eq_integral (A : Host) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.pl q).vol n = 0)
    (hy : A.Fin' y) : A.TwistedHeight q n y = -∫ a, twistedDegree A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.bAt q (y.step a) n :=
    (Fil.integrable_comp_step hy.1 (fun S => A.B.bAt q S n) (bAt_bot A q n) (bAt_top A q hn)).const_mul _
  have hbint : (A.pl q).b y n = ∫ a, A.B.bAt q (y.step a) n := by
    simp only [(A.pl q).b_eq_integral y hy.1 n hn, ArithOver.bAt, A.B.bar_unit]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_deg hy
  simp only [Host.TwistedHeight, Host.D, twistedDegree, hbint]
  rw [integral_add hd hb, integral_const_mul]
  simp only [Host.deg]
  ring

theorem sum_Ioc_eq_sum_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end TwistedHeightSum

open TwistedHeightSum in
theorem twistedHeightSum : TwistedHeightSum := by
  intro A q n y R hn hy hR
  rw [dPhi_eq_integral A q hn hy,
    hR.integral_step (twistedDegree A q n) (twistedDegree_bot A q n) (twistedDegree_top A q hn),
    sum_Ioc_eq_sum_range R fun a => twistedDegree A q n (y.step a)]

end AbcNumberFields.DegreeFree.Layer.Bounded
