import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace PCurvatureTheory.Monodromy.Slice
open Function Filter Topology
variable {G s : Type} [Fintype G] [Fintype s] {D : Set ℂ}

def twist {A : Type} [Monoid A] (u : G → Aˣ) (M : G → G → A) (i j : G) : A := (u i).val * M i j * (u j)⁻¹.val

def cob {A : Type} [Ring A] (M : G → G → A) (x : G → A) (i j : G) : A := x i * M i j - M i j * x j

def entry {R r : Type} (M : G → G → Matrix r r R) (q : G × G × r × r) : R := M q.1 q.2.1 q.2.2.1 q.2.2.2

theorem exists_dense' {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] (hD : Dense D) (φ : s → A →ₗ[ℂ] ℂ) (i j : s → G)
    (M : G → G → A) (h : Surjective fun x q => φ q (cob M x (i q) (j q))) :
    ∃ u, (∀ q, φ q (twist u M (i q) (j q)) ∈ D) ∧ Surjective fun x q => φ q (cob (twist u M) x (i q) (j q)) := by
  classical
  have := FiniteDimensional.complete ℂ A
  let c (u : G → A) i j := u i * M i j * Ring.inverse (u j)
  have d i j : HasStrictFDerivAt (c · i j) _ 1 := ((hasStrictFDerivAt_apply (𝕜 := ℂ) i (1 : G → A)).mul_const' (M i j)).mul'
    ((hasStrictFDerivAt_ringInverse (1 : Aˣ)).comp (1 : G → A) (hasStrictFDerivAt_apply j (1 : G → A)))
  have onto := (hasStrictFDerivAt_pi.2 fun q => (φ q).toContinuousLinearMap.hasStrictFDerivAt.comp 1 (d (i q) (j q))).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 (by convert h using 1; ext; simp [cob, neg_add_eq_sub]))
  choose y hy using fun p => h ((1 : Matrix s s ℂ) p)
  let Δ (u : G → A) : Matrix s s ℂ := .of fun p q => φ q (cob (c u) (y p) (i q) (j q))
  have cont : ContinuousAt Δ 1 := continuousAt_pi.2 fun p => continuousAt_pi.2 fun q =>
    (φ q).continuous_of_finiteDimensional.continuousAt.comp (((d _ _).continuousAt.const_mul _).sub ((d _ _).continuousAt.mul_const _))
  have one : Δ 1 = 1 := by ext p q; simp [Δ, c, ← hy]
  have near : ∀ᶠ u in 𝓝 (1 : G → A), IsUnit u ∧ (Δ u).det ≠ 0 :=
    Eventually.and (Units.nhds (1 : (G → A)ˣ)) ((continuous_id.matrix_det.continuousAt.comp cont).eventually_ne (by simp [one]))
  obtain ⟨_, mem, u, ⟨unit, det⟩, rfl⟩ := (dense_pi .univ fun (_ : s) _ => hD).inter_nhds_nonempty (onto ▸ image_mem_map near)
  choose g hg using Pi.isUnit_iff.1 unit
  use g
  rw [show twist g M = c u by ext; simp [twist, c, ← hg]]
  refine ⟨fun q => mem q trivial, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Δ u).isUnit_iff_isUnit_det.2 det.isUnit) v
  exact ⟨∑ p, w p • y p, funext fun q => by simp [Matrix.vecMul, dotProduct, Δ, cob, Finset.sum_mul, Finset.mul_sum, mul_sub]⟩

open scoped Matrix.Norms.Operator in
theorem exists_dense {r : Type} [Fintype r] [DecidableEq r] (hD : Dense D) (e : s → G × G × r × r) (M : G → G → Matrix r r ℂ)
    (h : Surjective fun x q => entry (cob M x) (e q)) :
    ∃ u, (∀ q, entry (twist u M) (e q) ∈ D) ∧ Surjective fun x q => entry (cob (twist u M) x) (e q) :=
  exists_dense' hD (fun q => Matrix.entryLinearMap ℂ ℂ (e q).2.2.1 (e q).2.2.2) (fun q => (e q).1) (fun q => (e q).2.1) M h

end PCurvatureTheory.Monodromy.Slice
