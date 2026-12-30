import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E (Off mvF)

namespace AnchorSlope

theorem mul_log_two_mul_le_two_mul_sq {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left hlog hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end AnchorSlope

theorem anchorSlopeOf : AnchorSlopeOf := by
  intro lattice mergeBound A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).vol (R.pt q m) = 0 := ((A.pl q).nu_ray_laws _ 0).2.1
  have tw := K.S.laws.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := tw.box q (R.pt q m) y z K.S.Rm hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := AnchorSlope.mul_log_two_mul_le_two_mul_sq K.S.laws.nonneg K.S.one_le
    have hmg := hK.mg
    simp only [Window.mg] at hmg
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hren⟩ := hg
    have hZ : mvF g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => JetTheory.Renaming.varMove_eq_of_disjoint hren hdisj.symm (R.depY x.1 x.2)
    have hkeep : Off (mvF g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hZ]
      have h0 : Off (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [Off, JetTheory.pr]
      exact h0.trans hK.prob.1.le
    have hd := hfix g hkeep
    have e1 := (tw.inv q g (g⁻¹ • R.pt q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (tw.lip q (g⁻¹ • R.pt q m) (R.pt q m) ((A.vol_smul q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.pt q m) (R.pt q m) = dist (g • R.pt q m) (R.pt q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hlogq : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ nrm y.ctr := dist_nonneg
    have her : 0 ≤ K.er 60 := (hK.geomScale_pos 60).le
    have hm3 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.mul_pow_le (i := 0) (j := 13) (by norm_num)
      have hL := hK.pow_mul_L
      have hLp := hK.L_pos
      have h3L : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.zs.1]
    have hstep : Real.log ((q : ℕ) : ℝ) * (nrm y.ctr * dist (g⁻¹ • R.pt q m) (R.pt q m)) ≤
        K.er 60 * K.J * nrm y.ctr := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (nrm y.ctr * dist (g • R.pt q m) (R.pt q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (nrm y.ctr * (m * (3 * K.er 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hlogq
        _ = K.er 60 * nrm y.ctr * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.er 60 * nrm y.ctr * K.J := mul_le_mul_of_nonneg_left hm3 (mul_nonneg her hn)
        _ = K.er 60 * K.J * nrm y.ctr := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := mergeBound K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.D_nonneg hy.1
    simp only [Host.TwistedHeight]
    linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
