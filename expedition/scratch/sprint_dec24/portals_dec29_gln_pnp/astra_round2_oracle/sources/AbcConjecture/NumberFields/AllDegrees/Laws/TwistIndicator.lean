import AbcConjecture.NumberFields.AllDegrees.Laws.TwistStatement

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcNumberFields.DegreeFree.Layer

namespace TwistIndicator

theorem D_smul_ind (A : Host) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • Fil.ind T) = -(x * A.deg T) := by
  have h := A.D_smul x 0 (Fil.ind T)
  rw [Fil.addConst_zero, A.D_ind] at h
  rw [h, mul_neg]

theorem b_ind (A : Host) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.pl q).vol n = 0) :
    (A.pl q).b (Fil.ind T) n = A.B.bAt q T n := by
  rw [(A.pl q).b_eq_integral _ (HNExistence.finite_ind T) n h0]
  have htop : (A.pl q).T.bSub ((A.pl q).bar ⊤) n.pt.1 = 0 := by
    have h := (A.pl q).T.bSub_top (ι := Unit) n.pt.2
    rw [PP.Sub.pow_unit] at h
    rw [(A.pl q).bar_top, h, show (A.pl q).T.toNormSys.vol n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.pl q).T.bSub ((A.pl q).bar ⊥) n.pt.1 = 0 := by
    rw [(A.pl q).bar_bot]
    exact (A.pl q).T.bSub_bot n.pt.2
  have e : (fun β => (A.pl q).T.bSub ((A.pl q).bar ((Fil.ind T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.pl q).T.bSub ((A.pl q).bar T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Fil.ind_step_of_nonpos T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Fil.ind_step_of_mem T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Fil.ind_step_of_one_lt T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [ArithOver.bAt, A.B.bar_unit]

end TwistIndicator

theorem twistIndicator : TwistIndicator := by
  intro A q n T x h0
  have hb := (A.pl q).b_smul x 0 (Fil.ind T) n
  rw [Fil.addConst_zero] at hb
  rw [Host.TwistedHeight, Host.Phi, TwistIndicator.D_smul_ind, hb, TwistIndicator.b_ind A q n T h0]
  ring

end AbcNumberFields.DegreeFree.Laws
