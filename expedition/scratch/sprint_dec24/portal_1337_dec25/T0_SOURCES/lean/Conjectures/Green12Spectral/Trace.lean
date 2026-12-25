import Conjectures.Green12Spectral.Eig
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Cyclic expansion of the trace of a matrix power
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
set_option linter.unusedSectionVars false

/-- Open chain product `M i q₀ · M q₀ q₁ ⋯ M q_{n-1} j`. -/
def chain (M : Ω → Ω → ℝ) : (n : ℕ) → Ω → (Fin n → Ω) → Ω → ℝ
  | 0, i, _, j => M i j
  | n + 1, i, q, j => M i (q 0) * chain M n (q 0) (fun m => q m.succ) j

theorem sum_pi_succ {n : ℕ} (F : Ω → (Fin n → Ω) → ℝ) :
    ∑ q : Fin (n + 1) → Ω, F (q 0) (fun m => q m.succ) = ∑ a, ∑ q : Fin n → Ω, F a q := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Ω)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

theorem sum_chain (M : Ω → Ω → ℝ) (n : ℕ) (i j : Ω) :
    ∑ q : Fin n → Ω, chain M n i q j = ((Matrix.of M) ^ (n + 1)) i j := by
  induction n generalizing i with
  | zero => simp [chain, Matrix.of_apply]
  | succ n ih =>
    have := sum_pi_succ (n := n) (fun a q => M i a * chain M n a q j)
    simp only [chain]
    rw [this, pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum, ih]
    simp [Matrix.of_apply]

/-- The next vertex along a chain with prescribed endpoint. -/
def nxt {m : ℕ} (u : Fin (m + 1) → Ω) (j : Ω) (l : Fin (m + 1)) : Ω :=
  if h : (l : ℕ) < m then u ⟨l + 1, by omega⟩ else j

theorem nxt_cons {m : ℕ} (i : Ω) (q : Fin (m + 1) → Ω) (j : Ω) (l : Fin (m + 1)) :
    nxt (Fin.cons i q : Fin (m + 2) → Ω) j l.succ = nxt q j l := by
  unfold nxt
  by_cases h : (l : ℕ) < m
  · have h' : ((l.succ : Fin (m + 2)) : ℕ) < m + 1 := by simp; omega
    simp only [h, h', ↓reduceDIte]
    exact Fin.cons_succ (α := fun _ => Ω) i q ⟨l + 1, by omega⟩
  · have h' : ¬ (((l.succ : Fin (m + 2)) : ℕ) < m + 1) := by simp; omega
    simp only [h, h', ↓reduceDIte]

theorem nxt_cons_zero {m : ℕ} (i : Ω) (q : Fin (m + 1) → Ω) (j : Ω) :
    nxt (Fin.cons i q : Fin (m + 2) → Ω) j 0 = q 0 := by
  unfold nxt
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
  exact Fin.cons_succ (α := fun _ => Ω) i q 0

theorem chain_eq_prod (M : Ω → Ω → ℝ) (m : ℕ) (i : Ω) (q : Fin m → Ω) (j : Ω) :
    chain M m i q j = ∏ l : Fin (m + 1), M ((Fin.cons i q : Fin (m + 1) → Ω) l)
      (nxt (Fin.cons i q : Fin (m + 1) → Ω) j l) := by
  induction m generalizing i with
  | zero => simp [chain, nxt]
  | succ m ih =>
    rw [chain, ih]
    conv_rhs => rw [Fin.prod_univ_succ]
    have e : (Fin.cons (q 0) (fun m' => q m'.succ) : Fin (m + 1) → Ω) = q :=
      Fin.cons_self_tail q
    rw [e]
    congr 1
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [Fin.cons_succ, nxt_cons]

theorem nxt_wrap {m : ℕ} (p : Fin (m + 1) → Ω) (l : Fin (m + 1)) :
    nxt p (p 0) l = p (l + 1) := by
  unfold nxt
  by_cases h : (l : ℕ) < m
  · simp only [h, ↓reduceDIte]
    congr 1
    ext
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simpa using h)]
  · simp only [h, ↓reduceDIte]
    have : l = Fin.last m := Fin.ext (by simp; omega)
    subst this
    simp

/-- The cyclic expansion of the trace of a matrix power. -/
theorem cyc_sum_eq_trace (M : Ω → Ω → ℝ) (m : ℕ) :
    ∑ p : Fin (m + 1) → Ω, ∏ l : Fin (m + 1), M (p l) (p (l + 1)) =
      ∑ a, ((Matrix.of M) ^ (m + 1)) a a := by
  have h1 : ∀ p : Fin (m + 1) → Ω, ∏ l : Fin (m + 1), M (p l) (p (l + 1)) =
      chain M m (p 0) (fun l => p l.succ) (p 0) := by
    intro p
    rw [chain_eq_prod]
    have e : (Fin.cons (p 0) (fun l => p l.succ) : Fin (m + 1) → Ω) = p := Fin.cons_self_tail p
    rw [e]
    exact Finset.prod_congr rfl (fun l _ => by rw [nxt_wrap])
  simp_rw [h1]
  rw [sum_pi_succ (n := m) (fun a q => chain M m a q a)]
  exact Finset.sum_congr rfl (fun a _ => sum_chain M m a a)

/-- Trace of a power of a symmetric matrix from its eigenvalues. -/
theorem cyc_sum_eig (M : Ω → Ω → ℝ) (hM : ∀ a b, M a b = M b a) (lam : Ω → ℝ) (w : Ω → Ω → ℝ)
    (horth : ∀ j k, ∑ a, w j a * w k a = if j = k then 1 else 0)
    (heig : ∀ j a, ∑ b, M a b * w j b = lam j * w j a) (m : ℕ) :
    ∑ p : Fin (m + 1) → Ω, ∏ l : Fin (m + 1), M (p l) (p (l + 1)) = ∑ j, lam j ^ (m + 1) := by
  rw [cyc_sum_eq_trace]
  simp_rw [eig_pow M lam w horth heig hM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : ∑ a, lam j ^ (m + 1) * w j a * w j a = lam j ^ (m + 1) * ∑ a, w j a * w j a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [this, horth j j]
  simp

end Green12Spectral
