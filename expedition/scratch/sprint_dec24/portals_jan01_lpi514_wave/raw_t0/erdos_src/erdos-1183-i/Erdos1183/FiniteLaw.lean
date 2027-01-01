import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Elementary probability on finite spaces. All events are literal subsets.
    Conditioning will only occur with a proved positive denominator. -/
namespace Erdos1183

open Finset
open scoped Classical
noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

namespace Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

def E (f : Ω → ℝ) : ℝ := ∑ ω, μ.mass ω * f ω
def cut (A : Set Ω) (f : Ω → ℝ) (ω : Ω) : ℝ := if ω ∈ A then f ω else 0
def ind (A : Set Ω) : Ω → ℝ := cut A (fun _ => 1)
def P (A : Set Ω) : ℝ := μ.E (ind A)

omit [Fintype Ω] in
@[simp] theorem ind_of_mem {ω : Ω} {A : Set Ω} (h : ω ∈ A) : ind A ω = 1 :=
  ite_eq_left h
omit [Fintype Ω] in
@[simp] theorem ind_of_notMem {ω : Ω} {A : Set Ω} (h : ω ∉ A) : ind A ω = 0 :=
  ite_eq_right h
omit [Fintype Ω] in
theorem ind_nn (A : Set Ω) (ω : Ω) : 0 ≤ ind A ω := by
  unfold ind cut
  split <;> simp

omit [Fintype Ω] in
theorem ind_le (A : Set Ω) (ω : Ω) : ind A ω ≤ 1 := by
  unfold ind cut
  split <;> simp

theorem E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : μ.E f ≤ μ.E g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem E_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : μ.E f = μ.E g :=
  congrArg μ.E (funext h)

theorem E_nn {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.E f :=
  sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)

@[simp] theorem E_const (a : ℝ) : μ.E (fun _ => a) = a := by
  rw [E, ← sum_mul, μ.total, one_mul]

theorem E_add (f g : Ω → ℝ) : μ.E (fun ω => f ω + g ω) = μ.E f + μ.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_mul (a : ℝ) (f : Ω → ℝ) : μ.E (fun ω => a * f ω) = a * μ.E f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem E_sum {α : Type*} (s : Finset α) (f : α → Ω → ℝ) :
    μ.E (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem P_nn (A : Set Ω) : 0 ≤ μ.P A := μ.E_nn (ind_nn A)
theorem P_le (A : Set Ω) : μ.P A ≤ 1 :=
  (μ.E_mono (ind_le A)).trans_eq (μ.E_const 1)

@[simp] theorem P_univ : μ.P Set.univ = 1 := by
  exact (μ.E_congr (f := ind Set.univ) (g := fun _ => 1)
    (fun x => ind_of_mem (Set.mem_univ x))).trans (μ.E_const 1)

theorem P_mono {A B : Set Ω} (h : A ⊆ B) : μ.P A ≤ μ.P B := by
  apply μ.E_mono
  intro x
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx,ind_of_mem (h hx)]
  · rw [ind_of_notMem hx]
    exact ind_nn B x

theorem P_split (A B : Set Ω) : μ.P (A \ B) + μ.P (A ∩ B) = μ.P A := by
  rw [P,P,P,← E_add]
  apply μ.E_congr
  intro x
  by_cases h : x ∈ B <;> simp [ind,cut,h]

theorem E_cut (A : Set Ω) (f : Ω → ℝ) :
    μ.E (cut A f) = μ.E (fun x => ind A x * f x) := by
  apply μ.E_congr
  intro x
  by_cases h : x ∈ A <;> simp [ind,cut,h]

theorem cut_mono {A B : Set Ω} (h : A ⊆ B) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    μ.E (cut A f) ≤ μ.E (cut B f) := by
  apply μ.E_mono
  intro x
  by_cases ha : x ∈ A
  · simp [cut,ha,h ha]
  · by_cases hb : x ∈ B <;> simp [cut,ha,hb,hf]

def cond {A : Set Ω} (h : 0 < μ.P A) : Law Ω where
  mass x := μ.mass x * ind A x / μ.P A
  nonneg x := div_nonneg (mul_nonneg (μ.nonneg x) (ind_nn A x)) h.le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self h.ne'

theorem E_cond {A : Set Ω} (h : 0 < μ.P A) (f : Ω → ℝ) :
    (μ.cond h).E f = μ.E (cut A f) / μ.P A := by
  rw [μ.E_cut,E,E,div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by dsimp [cond]; ring

theorem cond_support {A : Set Ω} (h : 0 < μ.P A) {x : Ω}
    (hx : 0 < (μ.cond h).mass x) : x ∈ A := by
  by_contra hn
  simp [cond, ind_of_notMem hn] at hx

theorem witness {A : Set Ω} (h : 0 < μ.P A) : A.Nonempty := by
  by_contra hn
  have hz : μ.E (ind A) = μ.E (fun _ => 0) :=
    μ.E_congr fun x => ind_of_notMem (fun hx => hn ⟨x,hx⟩)
  rw [P,hz,E_const] at h
  exact (lt_irrefl _ h)

end Law
end
end Erdos1183
