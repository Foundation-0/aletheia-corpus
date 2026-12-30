import PCurvature.TraceFormula.FrobeniusPowers.TensorProduct
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley

namespace PCurvatureTheory.Trace.Weights

open Matrix

variable {R K J ι : Type*} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

section Tensor

variable {A B U V : J → Matrix ι ι R}

theorem tensor_inverse (h : ∀ j, U j * V j = 1) : tensor U * tensor V = 1 := by
  simpa [tensor_mul, h] using tensor_diagonal fun (_ : J) (_ : ι) => (1 : R)

theorem tensorSum_conj (h : ∀ j, U j * V j = 1) (A : J → Matrix ι ι R) :
    tensorSum (fun j => U j * A j * V j) = tensor U * tensorSum A * tensor V := by
  simp only [tensorSum_eq, Finset.mul_sum, Finset.sum_mul, tensor_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (funext fun k => ?_)
  by_cases e : k = j <;> simp [e, h]

theorem commute_tensor (h : ∀ j, Commute (A j) (B j)) : Commute (tensor A) (tensor B) := by
  simp only [commute_iff_eq, tensor_mul, (h _).eq]

theorem commute_slots {j k : J} (h : j ≠ k) (M N : Matrix ι ι R) :
    Commute (tensor (Function.update (fun _ => 1) j M)) (tensor (Function.update (fun _ => 1) k N)) :=
  commute_tensor fun i => by by_cases e : i = j <;> simp [e, h]

theorem tensorSum_bracket (A B : J → Matrix ι ι R) :
    tensorSum A * tensorSum B - tensorSum B * tensorSum A = tensorSum (A * B) - tensorSum (B * A) := by
  simp only [tensorSum_eq]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single j fun k h => sub_eq_zero.2 (commute_slots h.symm _ _), tensor_mul, tensor_mul]
  congr 2 <;> funext k <;> by_cases e : k = j <;> simp [e]

@[simps] def sumMap : (J → Matrix ι ι R) →ₗ[R] Matrix (J → ι) (J → ι) R where
  toFun := tensorSum
  map_add' A B := by ext; simp [tensorSum_eq, Matrix.sum_apply, tensor_update, add_mul, Finset.sum_add_distrib]
  map_smul' a A := by ext; simp [tensorSum_eq, Matrix.sum_apply, tensor_update, Finset.mul_sum, mul_assoc]

theorem nilpotent_tensor (j : J) (h : IsNilpotent (A j)) : IsNilpotent (tensor A) := by
  have pow (n : ℕ) : tensor A ^ n = tensor fun j => A j ^ n := by
    induction n with
    | zero => simpa using (tensor_diagonal fun (_ : J) (_ : ι) => (1 : R)).symm
    | succ n ih => simp only [pow_succ, ih, tensor_mul]
  obtain ⟨n, h⟩ := h
  exact ⟨n, (pow n).trans (ext fun a b => Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]))⟩

theorem nilpotent_tensorSum (h : ∀ j, IsNilpotent (A j)) : IsNilpotent (tensorSum A) := by
  rw [tensorSum_eq]
  refine Commute.isNilpotent_sum (fun j _ => nilpotent_tensor j (by simpa using h j)) fun j k _ _ => ?_
  obtain rfl | e := eq_or_ne j k
  exacts [rfl, commute_slots e _ _]

theorem nilpotent_tensor_sub (comm : ∀ j, Commute (A j) (B j)) (h : ∀ j, IsNilpotent (A j - B j)) :
    IsNilpotent (tensor A - tensor B) := by
  let T (s : Finset J) := tensor (s.piecewise A B)
  have hT (s t) : Commute (T s) (T t) := commute_tensor fun j => by
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht, comm j, (comm j).symm]
  suffices ∀ s, IsNilpotent (T s - T ∅) by simpa [T] using this .univ
  refine Finset.induction (by simp) fun j s hj ih => ?_
  rw [← sub_add_sub_cancel _ (T s)]
  refine Commute.isNilpotent_add (.sub_left (.sub_right (hT _ _) (hT _ _)) (.sub_right (hT _ _) (hT _ _))) ?_ ih
  convert nilpotent_tensor (A := Function.update (s.piecewise A B) j (A j - B j)) j (by simpa using h j)
  have : T s = tensor (Function.update (s.piecewise A B) j (B j)) := congrArg tensor (by simp [hj])
  rw [this]
  ext
  simp only [T, Finset.piecewise_insert, Matrix.sub_apply, tensor_update]
  ring

end Tensor

structure Jordan (M : Matrix ι ι K) where
  (U V T : Matrix ι ι K)
  d : ι → K
  inv : U * V = 1
  eq : U * T * V = M
  comm : Commute T (diagonal d)
  nil : IsNilpotent (T - diagonal d)

theorem nonempty_jordan [IsAlgClosed K] (M : Matrix ι ι K) : Nonempty (Jordan M) := by
  obtain ⟨n, -, s, hs, nil, ss, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLin' M)
  have span : ⊤ ≤ Submodule.span K {v | ∃ μ : K, s v = μ • v} :=
    ss.iSup_eigenspace_eq_top ▸ iSup_le fun μ v hv => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.1 hv⟩
  let a := Pi.basisFun K ι
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis ι K (ι → K), ∀ i, ∃ μ : K, s (b i) = μ • b i :=
    ⟨(Module.Basis.ofSpan span).reindex ((Module.Basis.ofSpan span).indexEquiv a), fun i =>
      Module.Basis.ofSpan_subset span ⟨_, (Module.Basis.reindex_apply ..).symm⟩⟩
  choose d hd using hb
  let F := LinearMap.toMatrixAlgEquiv b
  have diag : F s = diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [F, LinearMap.toMatrixAlgEquiv_apply, hd, h]
  refine ⟨a.toMatrix b, b.toMatrix a, F (toLin' M), d, a.toMatrix_mul_toMatrix_flip b,
    (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix a b a b _).trans (by simp [a]),
    diag ▸ (Algebra.commute_of_mem_adjoin_self hs).map F, ?_⟩
  simpa [e, diag] using nil.map F

namespace Jordan

variable {M : Matrix ι ι K} (p : Jordan M) (f : K → K)

def fn : Matrix ι ι K := p.U * diagonal (fun i => f (p.d i)) * p.V

theorem inv' : p.V * p.U = 1 := mul_eq_one_comm.1 p.inv

theorem mul_U : M * p.U = p.U * p.T := by simpa [mul_assoc, p.inv'] using congrArg (· * p.U) p.eq.symm

theorem trace_fn : (p.fn f).trace = ∑ i, f (p.d i) := by
  rw [fn, trace_mul_cycle, p.inv', one_mul, trace_diagonal]

theorem trace_mul_fn : (M * p.fn f).trace = ∑ i, p.d i * f (p.d i) := by
  have comm : Commute p.T (diagonal fun i => f (p.d i)) := ext fun i j => by
    have := congrFun₂ p.comm.eq i j
    simp only [mul_diagonal, diagonal_mul, mul_comm (p.T i j), mul_eq_mul_right_iff] at this ⊢
    exact this.imp_left (congrArg f)
  have := (isNilpotent_trace_of_isNilpotent ((comm.sub_left (commute_diagonal _ _)).isNilpotent_mul_right p.nil)).eq_zero
  rw [fn, ← mul_assoc, ← mul_assoc, p.mul_U, mul_assoc p.U, trace_mul_cycle, p.inv', one_mul]
  simpa [sub_mul, sub_eq_zero] using this

theorem nilpotent (h : ∀ i, p.d i = 0) : IsNilpotent M := by
  obtain ⟨n, hn⟩ := p.nil
  have := Units.conj_pow ⟨p.U, p.V, p.inv, p.inv'⟩ p.T n
  rw [funext h, diagonal_zero, sub_zero] at hn
  exact ⟨n, by simpa [hn, p.eq] using this⟩

open Polynomial in
theorem det_eq (h : M.det ≠ 0) : M.det = ∏ i, p.d i := by
  have e : M.det = p.T.det := (congrArg det p.eq.symm).trans (det_conj_of_mul_eq_one p.inv p.inv')
  let F := (C : K →+* K[X]).mapMatrix (m := ι)
  have unit : IsUnit (F p.T + (X : K[X]) • F (p.T - diagonal p.d)) :=
    ((p.nil.map F).smul _).isUnit_add_left_of_commute (((isUnit_iff_isUnit_det _).2 (e ▸ h).isUnit).map F)
      ((((Commute.refl _).sub_left p.comm.symm).map F).smul_left _)
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 ((isUnit_iff_isUnit_det _).1 unit)
  have const (t : K) : (p.T + t • (p.T - diagonal p.d)).det = r := by
    rw [← eval_C (a := r) (x := t), hr, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext
    simp [F, -map_sub, mul_comm t]
  simpa [e] using (const 0).trans (const (-1)).symm

theorem eigen {c : ι → K} {χ : K} (h : c ᵥ* M = χ • c) : c ᵥ* p.fn f = f χ • c := by
  have hT : c ᵥ* p.U ᵥ* p.T = χ • (c ᵥ* p.U) := by rw [vecMul_vecMul, ← p.mul_U, ← vecMul_vecMul, h, smul_vecMul]
  suffices c ᵥ* p.U ᵥ* diagonal (fun i => f (p.d i)) = f χ • (c ᵥ* p.U) by
    rw [fn, ← vecMul_vecMul, ← vecMul_vecMul, this, smul_vecMul, vecMul_vecMul, p.inv, vecMul_one]
  have pow (n : ℕ) : ∀ v, v ᵥ* p.T = χ • v → ∀ i, (v ᵥ* (p.T - diagonal p.d) ^ n) i = v i * (χ - p.d i) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v hv i
      rw [pow_succ', ← vecMul_vecMul, ih _ (by
        rw [vecMul_vecMul, ((Commute.refl _).sub_left p.comm.symm).eq, ← vecMul_vecMul, hv, smul_vecMul])]
      simp only [vecMul_sub, hv, Pi.sub_apply, vecMul_diagonal, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨n, hn⟩ := p.nil
  ext i
  have := (pow n _ hT i).symm
  rw [hn, vecMul_zero] at this
  rw [vecMul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain e | e := mul_eq_zero.1 this
  · simp [e]
  · rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero e)]

end Jordan

variable {M : J → Matrix ι ι K} (p : ∀ j, Jordan (M j)) {c : (J → ι) → K} {χ : K} (f : K → K)

theorem tensorSum_fn : tensorSum (fun j => (p j).fn f) =
    tensor (fun j => (p j).U) * diagonal (fun a => ∑ j, f ((p j).d (a j))) * tensor fun j => (p j).V := by
  simp only [Jordan.fn, tensorSum_conj fun j => (p j).inv, tensorSum_diagonal]

theorem eigen_of_sum (hf : ∀ d : J → K, f (∑ j, d j) = ∑ j, f (d j)) (h : c ᵥ* tensorSum M = χ • c) :
    c ᵥ* tensorSum (fun j => (p j).fn f) = f χ • c := by
  simp only [tensorSum_fn, ← hf]
  refine Jordan.eigen ⟨_, _, tensorSum fun j => (p j).T, fun a => ∑ j, (p j).d (a j), tensor_inverse fun j => (p j).inv, ?_, ?_, ?_⟩ f h
  · simp only [← tensorSum_conj fun j => (p j).inv, Jordan.eq]
  · rw [← tensorSum_diagonal fun j => (p j).d, commute_iff_eq, ← sub_eq_zero, tensorSum_bracket, sub_eq_zero]
    exact congrArg _ (funext fun j => (p j).comm)
  · rw [← tensorSum_diagonal fun j => (p j).d, ← sumMap_apply, ← sumMap_apply, ← map_sub]
    exact nilpotent_tensorSum fun j => (p j).nil

theorem eigen_of_prod (hf : ∀ a : J → ι, f (∏ j, (p j).d (a j)) = ∑ j, f ((p j).d (a j))) (h : c ᵥ* tensor M = χ • c) :
    c ᵥ* tensorSum (fun j => (p j).fn f) = f χ • c := by
  simp only [tensorSum_fn, ← hf]
  refine Jordan.eigen ⟨_, _, tensor fun j => (p j).T, fun a => ∏ j, (p j).d (a j), tensor_inverse fun j => (p j).inv, ?_, ?_, ?_⟩ f h
  · simp only [tensor_mul, Jordan.eq]
  · exact tensor_diagonal (fun j => (p j).d) ▸ commute_tensor fun j => (p j).comm
  · exact tensor_diagonal (fun j => (p j).d) ▸ nilpotent_tensor_sub (fun j => (p j).comm) fun j => (p j).nil

end PCurvatureTheory.Trace.Weights
