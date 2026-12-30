import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement
import AbcConjecture.NumberFields.AllDegrees.Slope.FibreRepresentative

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace CurveLabelLip

variable {p : ℕ} [Fact p.Prime]

theorem residuePoint_injective {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => ptK (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem dist_hS_le {W : JetTheory.ResData p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (JetTheory.Kb p)) :
    dist (hS p (fun v => ptK (N v : ZMod p)) u s) (hS p (fun v => ptK (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := residuePoint_injective hN
  refine (JetTheory.hInf_lip p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem nrm_eq [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}
    (hR : IsFrameRule ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) {w w' : Matrix σ A (Witt p)} (a : σ × Fin n → ℝ≥0) (hZ : Unif (fun ω α => Z α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : nrm (ξ Z w a) = nrm (ξ Z w' a) := by
  have h := hR.gram Z w a a hZ hw
  have h' := hR.gram Z w' a a hZ hw'
  rw [ConeCalculus.cone_inner_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ConeCalculus.nrm_nonneg _) (ConeCalculus.nrm_nonneg _) two_ne_zero).1 h

end CurveLabelLip

open CurveLabelLip in
theorem curveLabelLip : CurveLabelLip := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZ hw hinj hI hN hs
  set z : Witt p → W.M.F := fun t => ξ Z (shearRows top bot t w) a
  set X := nrm (ξ Z w a)
  have hX : 0 ≤ X := ConeCalculus.nrm_nonneg _
  have hzs : nrm (z s) = X :=
    nrm_eq hR Z a hZ (Layer.FibreRep.isFrame_shearRows hinj s hw) hw
  have hex := hE Z w a top bot k N s hZ hw hinj hI hN hs
  have hd := dist_hS_le hN u (fun v => z (N v : Witt p)) (residuePoint s)
  have hip := product_sub_product_le (z s) (hS p (fun v => ptK (N v : ZMod p)) (fun v => z (N v : Witt p)) (residuePoint s))
    (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s))
  rw [coneInner_comm (z s), coneInner_comm (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : Witt p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : Witt p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : Witt p))) - planeMass κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold planeMass at hex ⊢
  linarith

end AbcNumberFields.DegreeFree.Continued.Curve
