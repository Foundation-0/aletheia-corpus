/- Reading edition
Defines evaluation of analytic germs and the analytic Eisenstein components along a path
in the upper half-plane, proving Ramanujan derivative identities, nonvanishing
discriminant and the j-invariant ratio formula in the fraction field.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.M.ModularMatrixAnalyticFamilies
import P.AdditionalResults.G.GermAndAnalyticArcFoundations
import P.AdditionalResults.R.RamanujanIdentitiesAndArcInputs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.B

open Filter Topology MvPolynomial
open ModularFiniteness.Z (EntrywiseAnalyticAt OpenUnitInterval)

noncomputable section

theorem derivation_aeval_sum3 {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def evalAlgHom3 (s : OpenUnitInterval) : EntrywiseAnalyticAt →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : OpenUnitInterval => ℂ) s).comp EntrywiseAnalyticAt.val

theorem evalAt_apply4 (s : OpenUnitInterval) (f : EntrywiseAnalyticAt) : evalAlgHom3 s f = (f : OpenUnitInterval → ℂ) s := rfl

theorem ext_of_evalAt {f g : EntrywiseAnalyticAt} (h : ∀ s, evalAlgHom3 s f = evalAlgHom3 s g) : f = g := Subtype.ext (funext h)

theorem algebraMap_fractionRing_ne_zero_of_eval_ne_zero [IsDomain EntrywiseAnalyticAt] {f : EntrywiseAnalyticAt} (s : OpenUnitInterval) (hs : evalAlgHom3 s f ≠ 0) : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt))).1 h, map_zero])

def tauScaled (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : EntrywiseAnalyticAt := ⟨_, (ModularFiniteness.Z.arc_closure_holds _ z.2 hz).1⟩
def eisensteinE2Comp (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : EntrywiseAnalyticAt := ⟨_, (ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.1⟩
def eisensteinE4Comp (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : EntrywiseAnalyticAt := ⟨_, (ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.2.1⟩
def eisensteinE6Comp (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : EntrywiseAnalyticAt := ⟨_, (ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.2.2.1⟩
def identityPath : EntrywiseAnalyticAt := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem evalAt_tauScaled (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (s : OpenUnitInterval) :
    evalAlgHom3 s (tauScaled z hz) = twoPiIDivTwelveMul z s := rfl

theorem ramanujan_derivative_identities [IsDomain EntrywiseAnalyticAt] (D_one_pos : Derivation ℂ (FractionRing EntrywiseAnalyticAt) (FractionRing EntrywiseAnalyticAt))
    (hD0 : ∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = ModularFiniteness.Z.intervalDeriv f ∧
      D_one_pos (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f) = algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) g)
    (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) :
    D_one_pos (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE2Comp z hz)) = D_one_pos (algebraMap EntrywiseAnalyticAt _ (tauScaled z hz)) *
             (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE2Comp z hz) ^ 2 - algebraMap EntrywiseAnalyticAt _ (eisensteinE4Comp z hz)) ∧
      D_one_pos (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE4Comp z hz)) = D_one_pos (algebraMap EntrywiseAnalyticAt _ (tauScaled z hz)) *
        (4 * (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE2Comp z hz) * algebraMap EntrywiseAnalyticAt _ (eisensteinE4Comp z hz) -
          algebraMap EntrywiseAnalyticAt _ (eisensteinE6Comp z hz))) ∧
      D_one_pos (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE6Comp z hz)) = D_one_pos (algebraMap EntrywiseAnalyticAt _ (tauScaled z hz)) *
        (6 * (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE2Comp z hz) * algebraMap EntrywiseAnalyticAt _ (eisensteinE6Comp z hz) -
          algebraMap EntrywiseAnalyticAt _ (eisensteinE4Comp z hz) ^ 2)) := by
  have h5 := (ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (tauScaled z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (eisensteinE2Comp z hz)
  obtain ⟨gq, hgq, hq⟩ := hD0 (eisensteinE4Comp z hz)
  obtain ⟨gr, hgr, hr⟩ := hD0 (eisensteinE6Comp z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (eisensteinE2Comp z hz ^ 2 - eisensteinE4Comp z hz) := ext_of_evalAt fun s => by
      simp only [map_mul, map_sub, map_pow, evalAt_apply4]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : gq = gt * (4 * (eisensteinE2Comp z hz * eisensteinE4Comp z hz - eisensteinE6Comp z hz)) := ext_of_evalAt fun s => by
      simp only [map_mul, map_sub, map_ofNat, evalAt_apply4]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : gr = gt * (6 * (eisensteinE2Comp z hz * eisensteinE6Comp z hz - eisensteinE4Comp z hz ^ 2)) := ext_of_evalAt fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, evalAt_apply4]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem discriminant_ne_zero5 [IsDomain EntrywiseAnalyticAt] (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (s0 : OpenUnitInterval) :
    algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE4Comp z hz) ^ 3 - algebraMap EntrywiseAnalyticAt _ (eisensteinE6Comp z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine algebraMap_fractionRing_ne_zero_of_eval_ne_zero s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem jInvariantFormula [IsDomain EntrywiseAnalyticAt] (z : EntrywiseAnalyticAt) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (s0 : OpenUnitInterval) (jValue : EntrywiseAnalyticAt)
    (hzAux3 : ∀ s, (jValue : OpenUnitInterval → ℂ) s = ModularFiniteness.jComplex ((z : OpenUnitInterval → ℂ) s)) :
    1728 * algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE4Comp z hz) ^ 3 /
      (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (eisensteinE4Comp z hz) ^ 3 - algebraMap EntrywiseAnalyticAt _ (eisensteinE6Comp z hz) ^ 2) =
        algebraMap EntrywiseAnalyticAt _ jValue := by
  have hxj : 1728 * eisensteinE4Comp z hz ^ 3 = jValue * (eisensteinE4Comp z hz ^ 3 - eisensteinE6Comp z hz ^ 2) := ext_of_evalAt fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, evalAt_apply4, hzAux3]
    have h4 := ((ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((ModularFiniteness.Z.arc_closure_holds _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [ModularFiniteness.jInvariantFromQR] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (discriminant_ne_zero5 z hz s0)]
  have := congrArg (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end EffectiveModularRelations.B
