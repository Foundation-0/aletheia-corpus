import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistIndicator

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations HCone AbcNumberFields.DegreeFree.Layer

namespace TwistLipschitz

theorem b_zero (A : Host) (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).b_smul 0 0 (0 : A.M.F) n
  rwa [Fil.addConst_zero, HCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem phi_sub (A : Host) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.Phi q n T - A.Phi q n' T| ≤ Real.log q * dist n n' := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := Closed.PureBar.abs_bSub_sub_le_dist (T := (A.pl q).T) (A.B.bar_pure q T).1 n n'
  rw [Host.Phi, Host.Phi, show A.deg T + Real.log q * A.B.bAt q T n - (A.deg T + Real.log q * A.B.bAt q T n') =
      Real.log q * (A.B.bAt q T n - A.B.bAt q T n') by ring, abs_mul, abs_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_left h hlog

theorem abs_twistedHeight_sub_le (A : Host) (q : Nat.Primes) (n n' : A.X q) (hn : (A.pl q).vol n = 0)
    (hn' : (A.pl q).vol n' = 0) (y : A.M.F) :
    |A.TwistedHeight q n y - A.TwistedHeight q n' y| ≤ Real.log q * (nrm y.ctr * dist n n') := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.pl q).nu_ray_laws y 0).2.2.2.2 n n' hn hn'
  rw [b_zero, b_zero, sub_zero, sub_zero, Fil.centering_zero] at h
  rw [Host.TwistedHeight, Host.TwistedHeight, show A.D y - Real.log q * (A.pl q).b y n - (A.D y - Real.log q * (A.pl q).b y n') =
      -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by ring, abs_neg, abs_mul, abs_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_left h hlog

theorem bAt_sub (A : Host) (q : Nat.Primes) (n : A.X q) (hn : (A.pl q).vol n = 0) (S T : A.M.Sub Unit) :
    |A.B.bAt q S n - A.B.bAt q T n| ≤ √(ValLat.d1 S T) * dist n Chain.o := by
  have h := ((A.pl q).nu_ray_laws (Fil.ind S) (Fil.ind T)).2.2.2.2 n Chain.o hn (A.pl q).vol_o
  rw [(A.pl q).b_o, (A.pl q).b_o, sub_zero, sub_zero, TwistIndicator.b_ind A q n S hn,
    TwistIndicator.b_ind A q n T hn] at h
  have hc : dist (Fil.ind S).ctr (Fil.ind T).ctr ≤ √(ValLat.d1 S T) := by
    refine (Fil.dist_centered_le₂ (A.pl q).mass_one _ _).trans_eq ?_
    rw [← Fil.dist_ind_sq, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end TwistLipschitz

theorem twistLipschitz : TwistLipschitz := fun A q n n' hn hn' =>
  ⟨TwistLipschitz.phi_sub A q n n', TwistLipschitz.abs_twistedHeight_sub_le A q n n' hn hn', TwistLipschitz.bAt_sub A q n hn⟩

end AbcNumberFields.DegreeFree.Laws
