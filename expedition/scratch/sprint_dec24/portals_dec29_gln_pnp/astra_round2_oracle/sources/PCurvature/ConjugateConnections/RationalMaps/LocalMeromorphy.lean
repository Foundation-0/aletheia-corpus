import PCurvature.KatzTheorems.Defs
import PCurvature.KatzTheorems.Meromorphy
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed

noncomputable section
namespace PCurvatureTheory.Conjugate.Rational
open Polynomial Filter Topology

section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {a a' R : ℂ → 𝔸}

def Fuchsian (a : ℂ → 𝔸) : Prop :=
  ∃ G b : ℂ → 𝔸, MeromorphicAt G 0 ∧ MeromorphicAt (fun t => Ring.inverse (G t)) 0 ∧ ContinuousAt b 0 ∧
    ∀ᶠ t in 𝓝[≠] 0, IsUnit (G t) ∧ HasDerivAt G (a t * G t - t⁻¹ • (G t * b t)) t

theorem Fuchsian.congr (h : Fuchsian a) (e : ∀ t ≠ 0, a t = a' t) : Fuchsian a' := by
  obtain ⟨G, b, hG, hI, hb, h⟩ := h
  refine ⟨G, b, hG, hI, hb, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with t h ht using e t ht ▸ h

theorem Fuchsian.meromorphicAt [CompleteSpace 𝔸] (h : Fuchsian a) (h' : Fuchsian a')
    (hR : ∀ᶠ t in 𝓝[≠] 0, HasDerivAt R (a' t * R t - R t * a t) t) : MeromorphicAt R 0 := by
  obtain ⟨G, b, -, hG, hb, h⟩ := h
  obtain ⟨G', b', hG', -, hb', h'⟩ := h'
  obtain ⟨N, hN⟩ := exists_nat_gt (‖b' 0‖ + ‖b 0‖)
  let Z (t) := Ring.inverse (G' t) * R t * G t
  have : MeromorphicAt Z 0 := by
    refine Fuchs.meromorphicAt_of_deriv_le (N := N) ?_
    filter_upwards [h, h', hR, self_mem_nhdsWithin, nhdsWithin_le_nhds ((hb'.norm.add hb.norm).eventually_lt continuousAt_const hN)]
      with t ⟨_, hG⟩ ⟨⟨g, hg⟩, hG'⟩ hR (ht : t ≠ 0) (hb : ‖b' t‖ + ‖b t‖ < N)
    have : HasDerivAt Z (t⁻¹ • (b' t * Z t - Z t * b t)) t := by
      refine ((((hasFDerivAt_ringInverse (𝕜 := ℂ) g).comp_hasDerivAt_of_eq t hG' hg).mul hR).mul hG).congr_deriv ?_
      simp [Z, ← hg, mul_sub, sub_mul, add_mul, mul_assoc]
      module
    refine ⟨this.differentiableAt, ?_⟩
    grw [this.deriv, smul_inv_smul₀ ht, norm_sub_le, norm_mul_le (b' t), norm_mul_le (Z t), ← hb]
    exact le_of_eq (by ring)
  refine ((hG'.smul this).smul hG).congr ?_
  filter_upwards [h, h'] with t h h'
  simp [Z, mul_assoc, Ring.mul_inverse_cancel_left _ _ h'.1, Ring.mul_inverse_cancel _ h.1]

end

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℂ[X]} {A : Matrix ι ι ℂ[X]}

omit [DecidableEq ι] in
theorem hasDerivAt_entries {Z : ℂ → Matrix ι ι ℂ} {Z' : Matrix ι ι ℂ} {t : ℂ} : HasDerivAt Z Z' t ↔ ∀ i j, HasDerivAt (Z · i j) (Z' i j) t :=
  hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

omit [DecidableEq ι] in
theorem hasDerivAt_eval (M : Matrix ι ι ℂ[X]) (t : ℂ) : HasDerivAt (fun t => M.map (eval t)) ((M.map derivative).map (eval t)) t :=
  hasDerivAt_entries.2 fun i j => (M i j).hasDerivAt t

omit [DecidableEq ι] in
theorem eval_mul_matrix (M N : Matrix ι ι ℂ[X]) (t : ℂ) : (M * N).map (eval t) = M.map (eval t) * N.map (eval t) :=
  Matrix.map_mul (f := evalRingHom t)

omit [Fintype ι] [DecidableEq ι] in
theorem eval_smul_matrix (f : ℂ[X]) (M : Matrix ι ι ℂ[X]) (t : ℂ) : (f • M).map (eval t) = f.eval t • M.map (eval t) := by ext; simp

theorem cofinite_eval_ne (hq : q ≠ 0) : ∀ᶠ z in cofinite, q.eval z ≠ 0 := (finite_setOfPred_isRoot hq).eventually_cofinite_notMem

def rate (q : ℂ[X]) (A : Matrix ι ι ℂ[X]) (z : ℂ) : Matrix ι ι ℂ := (q.eval z)⁻¹ • A.map (eval z)

theorem fuchsian (hq : q ≠ 0) (h : Regular q A) : Fuchsian fun t => t⁻¹ • rate q A t := by
  obtain ⟨G, B, u, hG, hu, e⟩ := h
  have hm (M : Matrix ι ι ℂ[X]) : MeromorphicAt (fun t => M.map (eval t)) 0 :=
    (Differentiable.analyticAt (fun t => (hasDerivAt_eval M t).differentiableAt) 0).meromorphicAt
  have hd (t) : G.det.eval t = (G.map (eval t)).det := (evalRingHom t).map_det G
  have ne {f : ℂ[X]} (hf : f ≠ 0) := (cofinite_eval_ne hf).filter_mono (nhdsNE_le_cofinite (0 : ℂ))
  refine ⟨_, rate u B, hm G, ((G.det.differentiable.analyticAt 0).meromorphicAt.inv.smul (hm G.adjugate)).congr (.of_forall fun t => ?_),
    (u.differentiableAt.continuousAt.inv₀ (by rwa [← coeff_zero_eq_eval_zero])).smul (hasDerivAt_eval B 0).continuousAt, ?_⟩
  · have : G.adjugate.map (eval t) = (G.map (eval t)).adjugate := (evalRingHom t).map_adjugate G
    simp [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, hd, this]
  filter_upwards [ne hG, ne hq, ne (f := u) (by rintro rfl; simp at hu), self_mem_nhdsWithin] with t hG hq hu (ht : t ≠ 0)
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 (hd t ▸ hG.isUnit), (hasDerivAt_eval G t).congr_deriv ?_⟩
  have := congrArg (·.map (eval t)) e
  simp only [eval_smul_matrix, Matrix.map_add _ fun _ _ => eval_add, eval_mul_matrix, eval_mul, eval_X] at this
  simp only [rate, smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := (match_scalars <;> field)) (t * q.eval t * u.eval t)⁻¹ • this

theorem fuchsian_taylor (hq : q ≠ 0) {s : ℂ} (h : Regular (taylor s q) (A.map fun a => X * taylor s a)) :
    Fuchsian fun t => rate q A (t + s) :=
  (fuchsian (by simpa) h).congr fun t ht => by ext; simp [rate, taylor_eval]; field_simp

theorem eval_reflect {d : ℕ} (h : q.natDegree ≤ d) {t : ℂ} (ht : t ≠ 0) : (reflect d q).eval t = t ^ d * q.eval t⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero ht)
  have := eval₂_reflect_mul_pow (.id ℂ) t⁻¹ d q h
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at this
  rw [← this]; field

theorem fuchsian_reflect (hq : q ≠ 0) {d : ℕ} (hd : q.natDegree < d) (hA : ∀ i j, (A i j).natDegree < d)
    (h : Regular (reflect d q) (A.map fun a => -reflect d (X * a))) : Fuchsian fun t => -(t ^ 2)⁻¹ • rate q A t⁻¹ :=
  (fuchsian (by simpa) h).congr fun t ht => by
    ext i j
    have : (X * A i j).natDegree ≤ d := natDegree_mul_le.trans (by simpa [add_comm 1] using hA i j)
    simp only [rate, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eval_neg, eval_reflect hd.le ht, eval_reflect this ht, eval_mul, eval_X]
    field_simp

end PCurvatureTheory.Conjugate.Rational
