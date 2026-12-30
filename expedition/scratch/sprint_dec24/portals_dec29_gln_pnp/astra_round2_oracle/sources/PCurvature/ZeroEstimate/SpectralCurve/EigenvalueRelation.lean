import PCurvature.ZeroEstimate.SpectralCurve.DerivativeCount
import PCurvature.ZeroEstimate.SpectralCurve.Curvature
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace PCurvatureTheory.Zero.Spectral
open Polynomial Finset Matrix
variable {κ K ι : Type*} [Field κ] [Field K] [Algebra κ K] [Fintype ι] [DecidableEq ι] {n : ℕ}
attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable def tensor (H : Fin n → Matrix ι ι K[X]) (a b : Fin n → ι) : MvPolynomial (Fin n) K := ∏ i, aeval (MvPolynomial.X i) (H i (a i) (b i))

theorem tensor_update (q : K[X]) (A : Matrix ι ι K[X]) (H : Fin n → Matrix ι ι K[X]) (l : Fin n) (a b : Fin n → ι) :
    tensor (Function.update H l (nabla q A (H l))) a b = aeval (MvPolynomial.X l) q * MvPolynomial.pderiv l (tensor H a b) +
      ∑ c, tensor H a (Function.update b l c) * aeval (MvPolynomial.X l) (A c (b l)) := by
  let r : MvPolynomial (Fin n) K := ∏ i ∈ univ.erase l, aeval (MvPolynomial.X i) (H i (a i) (b i))
  have split (h c) : tensor (Function.update H l h) a (Function.update b l c) = aeval (MvPolynomial.X l) (h (a l) c) * r := by
    rw [tensor, ← mul_prod_erase _ _ (mem_univ l)]
    exact congrArg₂ _ (by simp) (prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi])
  have const : MvPolynomial.pderiv l r = 0 :=
    prod_induction _ (MvPolynomial.pderiv l · = 0) (by simp +contextual) (by simp) fun i hi => by simp [ne_of_mem_erase hi]
  have left := (split · (b l))
  have right := split (H l)
  have both := split (H l) (b l)
  simp only [Function.update_eq_self] at left right both
  simp [left, right, both, const, nabla, Matrix.mul_apply, add_mul, sum_mul, mul_right_comm _ r]
  ring

theorem derivatives (q : κ[X]) (A G : Matrix ι ι K[X]) :
    Derivatives (MvPolynomial (Fin n) κ) fun β : Fin n → ℕ => tensor fun i => (nabla (q.map (algebraMap κ K)) A)^[β i] G := by
  refine fun l => ⟨.mk' (fun t a b => aeval (MvPolynomial.X l) (q.map (algebraMap κ K)) * MvPolynomial.pderiv l (t a b) +
    ∑ c, t a (Function.update b l c) * aeval (MvPolynomial.X l) (A c (b l))) fun s t => ?_,
    fun f => ⟨aeval (MvPolynomial.X l) q * MvPolynomial.pderiv l f, fun t => ?_⟩, fun β => ?_⟩ <;> funext a b
  · simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
    ring
  · have := aeval_algebraMap_apply (MvPolynomial (Fin n) K) (MvPolynomial.X l : MvPolynomial (Fin n) κ) q
    simp only [MvPolynomial.algebraMap_def, MvPolynomial.map_X] at this
    simp only [AddMonoidHom.mk'_apply, Pi.add_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_def, map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_map, aeval_map_algebraMap,
      this, mul_assoc, ← mul_sum]
    ring
  · refine (tensor_update _ A _ l a b).symm.trans (congrArg (tensor · a b) (funext fun i => ?_))
    by_cases hi : i = l
    · simp only [hi, Function.update_self, Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply']
    · simp [hi]

variable {q : κ[X]} {A G ψ : Matrix ι ι K[X]}

theorem dependent (h : Equation q A G n) {p : ℕ} (hψ : ∀ k, G * ψ ^ k ∈ lower q A G (p * k + 1)) :
    ¬LinearIndependent (MvPolynomial (Fin n) κ) fun γ : Fin n → ℕ => tensor fun i => G * ψ ^ γ i := by
  obtain ⟨m, D, hD, h⟩ := h
  cases n with
  | zero =>
    refine (hD (funext fun β => MvPolynomial.map_injective _ (algebraMap κ K).injective ?_)).elim
    simpa [Subsingleton.elim β default] using h (·.elim0) (·.elim0)
  | succ n =>
    refine (derivatives q A G).dependent hD ?_ p fun γ => ?_
    · funext a b
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact h a b
    choose c hc using fun i => exists_sum (hψ (γ i))
    have : tensor (fun i => G * ψ ^ γ i) = ∑ β : ∀ i, Fin (p * γ i + 1), (∏ i, aeval (MvPolynomial.X i) (c i (β i)) : MvPolynomial (Fin (n + 1)) κ) •
        tensor fun i => (nabla (q.map (algebraMap κ K)) A)^[β i] G := by
      funext a b
      simp only [Finset.sum_apply, Pi.smul_apply, tensor, ← hc, Matrix.sum_apply, map_sum, Fintype.prod_sum, Matrix.smul_apply]
      refine sum_congr rfl fun β _ => ?_
      rw [Algebra.smul_def, map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← aeval_algebraMap_apply]
      simp
    exact this ▸ sum_mem fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(β ·), fun l => (β l).is_le, rfl⟩)

theorem exists_relation (h : ¬LinearIndependent (MvPolynomial (Fin n) κ) fun γ : Fin n → ℕ => tensor fun i => G * ψ ^ γ i) :
    ∃ Q : MvPolynomial (Fin n) κ, Q ≠ 0 ∧ ∀ t (ξ : Fin n → K), Q.eval t ≠ 0 →
      (∀ l, ¬G.det.IsRoot (algebraMap κ K (t l)) ∧ (ψ.charpoly.map (evalRingHom (algebraMap κ K (t l)))).IsRoot (ξ l)) → ¬AlgebraicIndependent κ ξ := by
  obtain ⟨s, Q, rel, α, hα, hQ⟩ := not_linearIndependent_iff.1 h
  refine ⟨Q α, hQ, fun t ξ ht hξ ind => ht ?_⟩
  have form (l) : ∃ (a : ι) (v : ι → K) (c : K), c ≠ 0 ∧ ∀ k, ∑ b, ((G * ψ ^ k) a b).eval (algebraMap κ K (t l)) * v b = ξ l ^ k * c := by
    let e := (evalRingHom (algebraMap κ K (t l))).mapMatrix (m := ι)
    obtain ⟨hG, root⟩ := hξ l
    rw [← charpoly_map, IsRoot, eval_charpoly] at root
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 root
    replace hv : ξ l • v = e ψ *ᵥ v := by simpa [sub_mulVec, sub_eq_zero, e] using hv
    rw [IsRoot, ← coe_evalRingHom, RingHom.map_det, ← exists_mulVec_eq_zero_iff] at hG
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (show e G *ᵥ v ≠ 0 from fun h => hG ⟨v, v0, h⟩)
    have (k : ℕ) : e (G * ψ ^ k) *ᵥ v = ξ l ^ k • e G *ᵥ v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, map_mul, ← mulVec_mulVec, ← hv, mulVec_smul, ih, pow_succ', mul_smul]
    exact ⟨a, v, _, ha, fun k => congrFun (this k) a⟩
  choose a v c c0 form using form
  let φ : ((Fin n → ι) → (Fin n → ι) → MvPolynomial (Fin n) K) →+ K :=
    .mk' (fun T => ∑ b, (T a b).aeval (algebraMap κ K ∘ t) * ∏ l, v l (b l)) (by simp [add_mul, sum_add_distrib])
  have value (γ : Fin n → ℕ) : φ (Q γ • tensor fun i => G * ψ ^ γ i) = algebraMap κ K ((Q γ).eval t) * (∏ l, ξ l ^ γ l) * ∏ l, c l := by
    simp only [mul_assoc, ← prod_mul_distrib, ← form, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_mul, tensor, map_prod, prod_mul_distrib, mul_assoc]
    simp only [← aeval_algHom_apply]
    simp [MvPolynomial.eval₂_comp]
  replace rel := congrArg φ rel
  simp only [map_sum, map_zero, value, ← sum_mul] at rel
  have := ind.eq_zero_of_aeval_eq_zero (∑ γ ∈ s, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) ((Q γ).eval t))
    (by simpa [MvPolynomial.aeval_monomial, prod_eq_zero_iff, c0] using rel)
  simpa [MvPolynomial.coeff_sum, hα] using congrArg (fun f : MvPolynomial (Fin n) κ => f.coeff (Finsupp.equivFunOnFinite.symm α)) this

end PCurvatureTheory.Zero.Spectral
