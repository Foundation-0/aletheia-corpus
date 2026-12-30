import PCurvature.Basic.FundamentalMatrix
import PCurvature.TraceFormula.Defs

noncomputable section

namespace PCurvatureTheory.Trace

open Polynomial Matrix Finset
open scoped PowerSeries

section Ring

variable {R R' J ι κ μ : Type*} [CommRing R] [CommRing R'] [Fintype J]

theorem tensor_map {F : Type*} [FunLike F R R'] [MonoidHomClass F R R'] (f : F) (M : J → Matrix ι κ R) :
    (tensor M).map f = tensor fun j => (M j).map f := by
  ext; simp [tensor]

theorem tensor_diagonal [DecidableEq ι] (d : J → ι → R) : tensor (fun j => diagonal (d j)) = diagonal fun a => ∏ j, d j (a j) := by
  ext a b; simp [tensor, diagonal_apply, Finset.prod_ite_zero, funext_iff]

variable [DecidableEq J]

theorem tensor_mul [Fintype κ] (M : J → Matrix ι κ R) (N : J → Matrix κ μ R) : tensor M * tensor N = tensor fun j => M j * N j := by
  ext; simp [tensor, mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem trace_tensor [Fintype ι] (M : J → Matrix ι ι R) : (tensor M).trace = ∏ j, (M j).trace := by
  simp [tensor, trace, Fintype.prod_sum]

variable [DecidableEq ι]

def tensorSum (A : J → Matrix ι ι R) : Matrix (J → ι) (J → ι) R :=
  .of fun a b => ∑ j, if ∀ i ∈ univ.erase j, a i = b i then A j (a j) (b j) else 0

theorem tensorSum_map (f : R → R') (hf : ∀ a b, f (a + b) = f a + f b) (A : J → Matrix ι ι R) :
    (tensorSum A).map f = tensorSum fun j => (A j).map f := by
  change (tensorSum A).map (AddMonoidHom.mk' f hf) = tensorSum fun j => (A j).map (AddMonoidHom.mk' f hf)
  generalize AddMonoidHom.mk' f hf = g
  ext; simp [tensorSum, apply_ite g]

omit [DecidableEq ι] in
theorem tensor_update (M : J → Matrix ι κ R) (j : J) (N : Matrix ι κ R) (a b) :
    tensor (Function.update M j N) a b = N (a j) (b j) * ∏ i ∈ univ.erase j, M i (a i) (b i) := by
  rw [tensor, of_apply, ← mul_prod_erase _ _ (mem_univ j), Function.update_self]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])

theorem tensorSum_eq (A : J → Matrix ι ι R) : tensorSum A = ∑ j, tensor (Function.update (fun _ => 1) j (A j)) := by
  ext; simp [tensorSum, Matrix.sum_apply, tensor_update, Matrix.one_apply, prod_ite_zero]

theorem tensorSum_diagonal (d : J → ι → R) : tensorSum (fun j => diagonal (d j)) = diagonal fun a => ∑ j, d j (a j) := by
  ext a b
  rcases eq_or_ne a b with rfl | h
  · simp [tensorSum]
  · rw [diagonal_apply_ne _ h]
    refine sum_eq_zero fun j _ => ite_eq_right_iff.2 fun hj => diagonal_apply_ne _ fun e => h (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    exacts [e, hj i (by simpa)]

theorem Powers.leibniz_prod {J : Type*} [DecidableEq J] {D : R → R} (hD : ∀ a b, D (a * b) = a * D b + b * D a) (s : Finset J) (f : J → R) :
    D (∏ j ∈ s, f j) = ∑ j ∈ s, D (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction with
  | empty => simpa using hD 1 1
  | insert a s ha ih =>
    rw [prod_insert ha, hD, ih, sum_insert ha, erase_insert ha, add_comm, mul_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    rw [erase_insert_of_ne (by rintro rfl; exact ha hj), prod_insert (by simp [ha]), mul_left_comm]

variable [Fintype ι]

theorem tensor_leibniz (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) {M A B : J → Matrix ι ι R}
    (h : ∀ j, (M j).map D = A j * M j + M j * B j) : (tensor M).map D = tensorSum A * tensor M + tensor M * tensorSum B := by
  have l (j) : (fun i => Function.update (fun _ => 1) j (A j) i * M i) = Function.update M j (A j * M j) := by
    funext i; rcases eq_or_ne i j with rfl | h <;> simp [*]
  have r (j) : (fun i => M i * Function.update (fun _ => (1 : Matrix ι ι R)) j (B j) i) = Function.update M j (M j * B j) := by
    funext i; rcases eq_or_ne i j with rfl | h <;> simp [*]
  simp only [tensorSum_eq, Finset.sum_mul, Finset.mul_sum, tensor_mul, l, r, ← sum_add_distrib]
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, tensor_update, ← add_mul]
  exact (Powers.leibniz_prod hD _ _).trans (sum_congr rfl fun j _ => congrArg (· * _) (congrFun₂ (h j) _ _))

omit [Fintype ι] in
@[simp] theorem tensorSum_zero : tensorSum (fun _ : J => (0 : Matrix ι ι R)) = 0 := by ext; simp [tensorSum]

theorem det_tensor_ne_zero [IsDomain R] {M : J → Matrix ι ι R} (h : ∀ j, (M j).det ≠ 0) : (tensor M).det ≠ 0 := by
  refine left_ne_zero_of_mul (b := (tensor fun j => (M j).adjugate).det) ?_
  simp [← det_mul, tensor_mul, mul_adjugate, smul_one_eq_diagonal, tensor_diagonal, prod_eq_zero_iff, h]

def tensorSys [Nonempty J] (S : J → Sys R ι) : Sys R (J → ι) := ⟨(S (Classical.arbitrary J)).q, tensorSum fun j => (S j).A, (S _).unit⟩

variable [Algebra ℚ R]

theorem fund_tensorSys [Nonempty J] {S : J → Sys R ι} {q : R[X]} (hq : ∀ j, (S j).q = q) :
    (tensorSys S).fund = tensor fun j => (S j).fund := by
  refine (Sys.Solves.eq_fund ?_ ?_).symm
  · have := tensor_leibniz (fun f => (q : R⟦X⟧) * PowerSeries.derivative f) (fun a b => by simp; ring) (M := fun j => (S j).fund)
      (A := fun j => (S j).A.map fun a : R[X] => (a : R⟦X⟧)) (B := fun _ => 0) fun j => by
        rw [mul_zero, add_zero, ← hq j]; exact (S j).solves_fund
    rw [tensorSum_zero, mul_zero, add_zero, ← tensorSum_map _ (by simp), ← hq (Classical.arbitrary J)] at this
    exact this
  · simpa [tensor_map, Sys.constantCoeff_fund] using tensor_diagonal (J := J) fun _ (_ : ι) => (1 : R)

theorem puiseux_tensorSum [IsDomain R] {u : R[X]} {B : J → Matrix ι ι R[X]} (h : ∀ j, Puiseux u (B j)) : Puiseux u (tensorSum B) := by
  choose H e hH h using h
  refine ⟨tensor H, fun a => ∑ j, e j (a j), det_tensor_ne_zero hH, ?_⟩
  have := tensor_leibniz (fun f => (u : R⟦X⟧) * (PowerSeries.X * PowerSeries.derivative f)) (fun a b => by simp; ring) (M := H)
    (A := fun j => (B j).map fun a : R[X] => (a : R⟦X⟧)) (B := fun j => diagonal fun i => -(u : R⟦X⟧) * algebraMap ℚ _ (e j i)) fun j => by
      rw [← h j]; ext a b : 1; simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul]; ring
  rw [tensorSum_map _ (by simp), eq_sub_of_add_eq this.symm, tensorSum_diagonal]
  ext a b : 1
  simp only [map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul, ← Finset.mul_sum, map_sum]; ring

theorem Powers.puiseux_reflect [IsDomain R] (S : Sys R ι) {N : ℕ} (hN : S.deg ≤ N) :
    Puiseux (reflect N S.q) (S.A.map fun a => -reflect N (X * a)) ↔ Puiseux (reflect S.deg S.q) (S.A.map fun a => -reflect S.deg (X * a)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have r {p : R[X]} (hp : p.natDegree ≤ S.deg) : reflect (k + S.deg) p = X ^ k * reflect S.deg p := by
    simpa using reflect_mul 1 p (F := k) (by simp) hp
  have : (S.A.map fun a => -reflect (k + S.deg) (X * a)).map (fun a : R[X] => (a : R⟦X⟧)) =
      (PowerSeries.X ^ k : R⟦X⟧) • (S.A.map fun a => -reflect S.deg (X * a)).map fun a : R[X] => (a : R⟦X⟧) := by
    ext i j : 1
    have := S.natDegree_A_lt i j
    simp [r (p := X * S.A i j) (natDegree_mul_le.trans (by rw [natDegree_X]; omega))]
  simp only [Puiseux, this, r S.natDegree_q_lt.le, Polynomial.coe_mul, Polynomial.coe_pow, coe_X, mul_smul, Matrix.smul_mul]
  refine exists₂_congr fun H e => and_congr_right fun _ => ⟨fun h => Matrix.ext fun i j => ?_, congrArg _⟩
  exact mul_left_cancel₀ (pow_ne_zero k PowerSeries.X_ne_zero) (congrFun₂ h i j)

theorem tame_tensorSys [IsDomain R] [Nonempty J] {S : J → Sys R ι} {q : R[X]} (hq : ∀ j, (S j).q = q) (h : ∀ j, (S j).Tame) :
    (tensorSys S).Tame := by
  have e : (tensorSys S).q = q := hq _
  have eA : (tensorSys S).A = tensorSum fun j => (S j).A := rfl
  refine ⟨(h _).1, fun s => ?_, ?_⟩
  · rw [e, eA, tensorSum_map _ (by simp [mul_add])]
    exact puiseux_tensorSum fun j => hq j ▸ (h j).2.1 s
  · rw [← Powers.puiseux_reflect _ (le_max_left _ (univ.sup fun j => (S j).deg)), e, eA, tensorSum_map _ (by simp [mul_add, add_comm])]
    exact puiseux_tensorSum fun j => hq j ▸
      (Powers.puiseux_reflect _ (le_max_of_le_right (le_sup (f := fun j => (S j).deg) (mem_univ j)))).2 (h j).2.2

end Ring

namespace Powers

variable {K J ι : Type*} [Field K] [CharZero K] [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

def generic (q : K[X]) (A : Matrix ι ι K[X]) : Matrix ι ι K[X]⟦X⟧ := .of fun i j => .mk fun n => C (n.factorial : K)⁻¹ * higher q A n i j

def flow (q : K[X]) (f : K[X]⟦X⟧) : K[X]⟦X⟧ :=
  (1 + PowerSeries.C (derivative q) * PowerSeries.X) * PowerSeries.derivative f - PowerSeries.C q * .mk fun n => derivative (PowerSeries.coeff n f)

omit [CharZero K] in
theorem flow_mul (q : K[X]) (f g : K[X]⟦X⟧) : flow q (f * g) = f * flow q g + g * flow q f := by
  have : (PowerSeries.mk fun n => derivative (PowerSeries.coeff n (f * g))) =
      (PowerSeries.mk fun n => derivative (PowerSeries.coeff n f)) * g + f * .mk fun n => derivative (PowerSeries.coeff n g) := by
    ext n : 1; simp [PowerSeries.coeff_mul, sum_add_distrib]
  simp only [flow, this, Derivation.leibniz, smul_eq_mul]; ring

omit [CharZero K] in
theorem coeff_flow (q : K[X]) (f : K[X]⟦X⟧) (n : ℕ) : PowerSeries.coeff n (flow q f) =
    (n + 1) * PowerSeries.coeff (n + 1) f + n * derivative q * PowerSeries.coeff n f - q * derivative (PowerSeries.coeff n f) := by
  rcases n with _ | n <;>
    simp only [flow, add_mul, one_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul] <;> push_cast <;> ring

theorem flow_generic (q : K[X]) (A : Matrix ι ι K[X]) : (generic q A).map (flow q) = generic q A * A.map (PowerSeries.C (R := K[X])) := by
  ext i j n : 2
  have : (C (n.factorial : K)⁻¹ : K[X]) = (n + 1) * C ((n + 1).factorial : K)⁻¹ := by
    rw [show (n + 1 : K[X]) = C (n + 1 : K) by simp, ← C_mul, Nat.factorial_succ]
    push_cast; rw [mul_inv, mul_inv_cancel_left₀ n.cast_add_one_ne_zero]
  simp only [map_apply, coeff_flow, mul_apply, map_sum, PowerSeries.coeff_mul_C, generic, of_apply, PowerSeries.coeff_mk, higher, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, derivative_C_mul, mul_assoc, ← Finset.mul_sum]
  rw [this]; ring

theorem generic_tensorSum (q : K[X]) (A : J → Matrix ι ι K[X]) : generic q (tensorSum A) = tensor fun j => generic q (A j) := by
  have h := tensor_leibniz (flow q) (flow_mul q) (M := fun j => generic q (A j)) (A := fun _ => 0) fun j => by
    rw [zero_mul, zero_add]; exact flow_generic q (A j)
  rw [tensorSum_zero, zero_mul, zero_add, ← tensorSum_map _ (map_add _)] at h
  ext a b n : 2
  induction n generalizing b with
  | zero => simp [tensor, generic, higher, Matrix.one_apply, prod_ite_zero, funext_iff]
  | succ n ih =>
    have h₁ := congrArg (PowerSeries.coeff n) (congrFun₂ h a b)
    have h₂ := congrArg (PowerSeries.coeff n) (congrFun₂ (flow_generic q (tensorSum A)) a b)
    simp only [map_apply, coeff_flow, mul_apply, map_sum, PowerSeries.coeff_mul_C, ih] at h₁ h₂
    exact mul_left_cancel₀ n.cast_add_one_ne_zero (by linear_combination h₂ - h₁)

end Powers

open Powers in
theorem solvable_tensorSys {K J ι : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype ι]
    [DecidableEq ι] {S : J → Sys K ι} {q : K[X]} (hq : ∀ j, (S j).q = q) (h : ∀ j, Solvable (S j)) : Solvable (tensorSys S) := by
  intro ε hε
  let P (f : K[X]⟦X⟧) := ∃ C ≥ 0, ∀ n k, ‖(PowerSeries.coeff n f).coeff k‖ ≤ C * Real.exp (ε * n)
  have pos (n : ℕ) : 0 < ‖(n.factorial : K)‖ := by simp [n.factorial_ne_zero]
  have (a b : J → ι) : P (generic q (tensorSum fun j => (S j).A) a b) := by
    rw [generic_tensorSum]
    refine prod_induction _ P ?_ ⟨1, zero_le_one, fun n k => ?_⟩ fun j _ => ?_
    · rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
      refine ⟨C * D, by positivity, fun n k => ?_⟩
      simp only [PowerSeries.coeff_mul, finsetSum_coeff, coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun y _ => ?_
      grw [norm_mul, hf, hg, ← mem_antidiagonal.1 hx]
      push_cast; rw [mul_add, Real.exp_add]; linarith
    · rw [PowerSeries.coeff_one]
      split_ifs with hn
      · rw [coeff_one]; split_ifs <;> simp [hn]
      · simp [Real.exp_nonneg]
    · obtain ⟨C, hC⟩ := h j ε hε
      refine ⟨|C|, abs_nonneg _, fun n k => ?_⟩
      simp only [generic, of_apply, PowerSeries.coeff_mk, coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀' (pos n), ← hq j]
      grw [hC, ← le_abs_self]
  choose C _ hC using this
  obtain ⟨D, hD⟩ := Finite.exists_le (Function.uncurry C)
  refine ⟨D, fun n a b k => ?_⟩
  have := (hC a b n k).trans (mul_le_mul_of_nonneg_right (hD (a, b)) (Real.exp_nonneg _))
  simpa only [tensorSys, hq, generic, of_apply, PowerSeries.coeff_mk, coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀' (pos n)] using this

end PCurvatureTheory.Trace
