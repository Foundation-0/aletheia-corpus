import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.Foundations.Places.Words
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainSums.Chain
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcNumberFields.E.Scale (wtN app)
open AbcNumberFields.E (IVar Off mvF)
open AbcFoundations HCone

private theorem center_boxSum_eq {L : Type*} [RkLat L] (u v : Fil L) : u.ctr ⊞₂ v.ctr = (u ⊞₂ v).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

private theorem norm_estimate {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (k0 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have hks : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs k0
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have w0 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg k0 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have hke : k * e ≤ k := mul_le_of_le_one_right k0 e1
  have he2 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hδv : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem upperBoundOf : UpperBoundOf := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJ hδ hdist hb hX hY
  show (k : ℝ) * A.Phi q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * ip (Fil.ind T).ctr x.ctr + (k : ℝ) ^ 2 / 2 + δ * (2 * nrm x.ctr + k))
  have hX' : -A.TwistedHeight q Λ (x ⊞₂ (k : ℝ≥0) • Fil.ind T) ≤ X := hX
  have hY' : A.TwistedHeight q Λ x ≤ Y := hY
  have hdist' : Real.log q * dist p Λ ≤ J * (nrm x.ctr + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * nrm x.ctr ^ 2 - δ * J * nrm x.ctr ≤ Real.log q * (A.pl q).b x p := by
    rw [← coneInner_self]; exact hb
  have hI : A.Fin' ((k : ℝ≥0) • Fil.ind T) := (Host.Fin'.ind hT).smul _
  have hIR : HarderNarasimhan.IsIntegerLabel ((k : ℝ≥0) • Fil.ind T) R :=
    ((Heights.ChainSums.intLab_ind T).smul k).mono (by simpa using hk)
  have hind : A.TwistedHeight q p ((k : ℝ≥0) • Fil.ind T) = -((k : ℝ) * A.Phi q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have hbox : A.TwistedHeight q p (x ⊞₂ (k : ℝ≥0) • Fil.ind T) ≤
      A.TwistedHeight q p x + A.TwistedHeight q p ((k : ℝ≥0) • Fil.ind T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • Fil.ind T) R hp hR hx hI hxR hIR
  have hlip : |A.TwistedHeight q p (x ⊞₂ (k : ℝ≥0) • Fil.ind T) - A.TwistedHeight q Λ (x ⊞₂ (k : ℝ≥0) • Fil.ind T)| ≤
      Real.log q * (nrm (x ⊞₂ (k : ℝ≥0) • Fil.ind T).ctr * dist p Λ) :=
    (hB.lip q p Λ hp hΛ).2.1 _
  have hlip' := (abs_le.1 hlip).1
  have hxp : A.TwistedHeight q p x = A.TwistedHeight q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold Host.TwistedHeight; ring
  have e1 : nrm (Fil.ind T).ctr ≤ 1 := by
    have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
    have within := (Heights.ChainSums.intLab_ind (M := A.M) T).within.nrm_le (Nat.cast_nonneg _) hm.le
    exact (Fil.norm_centered_le hm _).trans (by simpa using within)
  have hV : (x ⊞₂ (k : ℝ≥0) • Fil.ind T).ctr = x.ctr ⊞₂ (k : ℝ≥0) • (Fil.ind T).ctr := by
    rw [← center_boxSum_eq, Fil.centering_smul]
  have hv2 : nrm (x ⊞₂ (k : ℝ≥0) • Fil.ind T).ctr ^ 2 =
      nrm x.ctr ^ 2 + (k : ℝ) ^ 2 * nrm (Fil.ind T).ctr ^ 2 + 2 * ((k : ℝ) * ip (Fil.ind T).ctr x.ctr) := by
    rw [hV, nrm_box_sq, nrm_smul, coneInner_smul_right, coneInner_comm x.ctr, NNReal.coe_natCast, mul_pow]
  have hcs : ip (Fil.ind T).ctr x.ctr ≤ nrm x.ctr * nrm (Fil.ind T).ctr :=
    (le_abs_self _).trans ((abs_coneInner_le _ _).trans_eq (mul_comm _ _))
  set a := nrm x.ctr
  set v := nrm (x ⊞₂ (k : ℝ≥0) • Fil.ind T).ctr
  set e := nrm (Fil.ind T).ctr
  set s := ip (Fil.ind T).ctr x.ctr
  have a0 : 0 ≤ a := nrm_nonneg _
  have v0 : 0 ≤ v := nrm_nonneg _
  have e0 : 0 ≤ e := nrm_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := norm_estimate a0 v0 e0 e1 k0 hδ hv2 (by rw [mul_comm]; exact hcs)
  have keyJ := mul_le_mul_of_nonneg_left key hJ
  have hdv := mul_le_mul_of_nonneg_left hdist' v0
  have hxle : A.TwistedHeight q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVle : -A.TwistedHeight q p (x ⊞₂ (k : ℝ≥0) • Fil.ind T) ≤ X + v * (J * (a + δ)) := by linarith
  have hPhi : (k : ℝ) * A.Phi q p T ≤
      A.TwistedHeight q p x - A.TwistedHeight q p (x ⊞₂ (k : ℝ≥0) • Fil.ind T) + C * R * Real.log (2 * R) := by linarith
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
