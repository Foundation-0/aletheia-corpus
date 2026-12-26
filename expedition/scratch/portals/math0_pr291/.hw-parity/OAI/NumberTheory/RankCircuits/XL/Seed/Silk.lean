/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Cubic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet
open North Gal
open scoped Matrix ComplexConjugate

private def plume : ℤ_[trio] →+* ℂ :=
  (beam trio).symm.toRingEquiv.toRingHom.comp (algebraMap ..)

@[no_expose] def gem : ℂ := plume jaw

lemma gem_sq : gem^2 = -2 := by rw [gem,← map_pow,jaw_sq,map_neg,map_ofNat]

lemma gem_bar : conj gem = -gem := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (conj gem)^2 = gem^2 by
    rw [← map_pow,gem_sq,map_neg,map_ofNat]) with h|h
  · have e : (Complex.normSq gem : ℂ) = -2 := by
      rw [← Complex.mul_conj,h,← pow_two,gem_sq]
    have : Complex.normSq gem = -2 := Complex.ofReal_injective (by simpa using e)
    linarith [Complex.normSq_nonneg gem]
  exact h

/-- The coefficient embedding preserves the kernel, trace and determinant. -/
@[no_expose] def silk : G →* Mat ℂ := plume.mapMatrix.toMonoidHom.comp satin

private lemma silk_eq (g) : silk g = plume.mapMatrix (satin g) := rfl

lemma silk_det (g) : (silk g).det = ω g.val.det := by
  rw [silk_eq,← RingHom.map_det,satin_det,map_intCast,ω_apply]

def θ (g) := (silk g).trace

private lemma read_satin (g) : θ g = plume (satin g).trace := by
  rw [θ,silk_eq,map_mat_trace]

lemma satin_agrees (g) : beam trio (θ g) = algebraMap _ _ (satin g).trace := by
  rw [read_satin]
  exact (beam trio).apply_symm_apply _

lemma silk_inj : Function.Injective silk := by
  have inj : Function.Injective plume :=
    (beam trio).symm.injective.comp (show Function.Injective (algebraMap ℤ_[trio] (QL trio)) from by
      rw [IsScalarTower.algebraMap_eq _ ℚ_[trio] _]
      exact (algebraMap ℚ_[trio] (QL trio)).injective.comp Subtype.val_injective)
  intro x y e
  rw [silk_eq,silk_eq] at e
  exact satin_inj (Matrix.ext (fun i j ↦ inj (congrArg (fun a : Mat ℂ ↦ a i j) e)))

lemma θ_one : θ 1 = 2 := by simp [θ]
lemma θ_z (g) : θ (z*g) = -θ g := by
  rw [read_satin,map_mul,satin_z,neg_one_mul,Matrix.trace_neg,map_neg,read_satin]
lemma θ_u : θ u = -1 := by simp [read_satin,satin_u,Matrix.trace_fin_two]
lemma θ_t : θ t = -gem := by simp [read_satin,satin_t,Matrix.trace_fin_two,gem]
lemma θ_t2 : θ (t^2) = 0 := by simp [read_satin,satin_t2,Matrix.trace_fin_two]
lemma θ_j : θ j = 0 := by simp [read_satin,satin_j,Matrix.trace_fin_two]

lemma θ_class (h g) : θ (h * g * h⁻¹) = θ g := by
  rw [θ,map_mul,Matrix.trace_mul_comm,← map_mul,inv_mul_cancel_left]
  rfl
