import Erdos1183.WorldMaskTotal
import Erdos1183.WorldScanned

/-! Aggregate late gate losses over many distinct sites in one
comparison, with a single old hit selected at each charged site. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
variable {e p : ℕ}
namespace Scan
variable {ι Y Ξ : Type*} {H I : Finset ℕ} {g u x y : ℕ}
    {v : ι} {a : Y} {p : Pins ι Y} {r : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {w : ℕ → Bool}

def late (i U : ℕ) := Ioc (i+live i) (U-1)
def premium (i U : ℕ) : ℝ := ∑ u ∈ late i U, 2 * density (budget u) u (group i)

theorem late_mem (hu : u ∈ late i U) : i ≤ u ∧ u < U := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  omega

theorem premium_nn (i U : ℕ) : 0 ≤ premium i U :=
  sum_nonneg (fun _ _ => mul_nonneg (by norm_num) (all_density_nn (Nat.cast_nonneg _) _ _))

variable (h : Span P i g A B D) (hs : H ⊆ S)
    (hu : Set.InjOn (P.refined i) ↑H) (ht : ∀ u ∈ I, i ≤ u ∧ u < U)
include h hs hu

theorem select (z : P.Model S A B D U U R μ c) :
    Selected z.display.source.law H (fun _ => late i U) (hits R P i)
      (fun _ u => 2 * density (budget u) u (group i)) := by
  intro J hj sel ht
  apply outer z.display (hj.trans hs) (hu.mono (coe_subset.mpr hj)) sel (fun _ => group i)
  intro x hx
  obtain ⟨hl,he⟩ := late_mem (ht x hx)
  exact ⟨h.early.trans hl,he,(show 16 ≤ P.B by have := P.large; omega).trans
    (h.high.le.trans hl),group_mono (Nat.zero_lt_of_lt h.high) hl⟩

theorem paid (z : P.Model S A B D U U R μ c) :
    z.display.source.law.E (multiplier R P i H (late i U)) ≤ Real.exp (H.card * premium i U) := by
  have he := (select h hs hu z).average (w := fun _ _ => 1) (fun _ _ _ _ => zero_le_one)
    (fun _ _ _ _ => mul_nonneg (by norm_num) (all_density_nn (Nat.cast_nonneg _) _ _))
  have hv : oldBill H (fun _ => late i U) (hits R P i) (fun _ _ => 1) =
      multiplier R P i H (late i U) := by
    funext a
    simp only [oldBill,multiplier,one_mul]
  rw [hv] at he
  simpa only [one_mul,sum_const,nsmul_eq_mul,premium] using he

theorem cover (z : P.Model S A B D U U R μ c) :
    μ.P (event P i g U H (late i U) w R) ≤
      Real.exp ((c + premium i U)*H.card) * (1/2:ℝ)^H.card := by
  refine (weighted h hs hu (fun _ => late_mem) z).trans ?_
  rw [add_mul,Real.exp_add,mul_assoc]
  rw [mul_comm (Real.exp (premium i U * _)),mul_comm (premium i U)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (paid h hs hu z) (by positivity)) (Real.exp_pos _).le

omit h hs hu in
theorem small (hw : P.FeesAt i) (hl : Scale J i m (budget i))
    (ht : U ≤ i^2+1) : m * premium i U ≤ budget i := by
  have hp : 16 ≤ (i:ℝ) := by exact_mod_cast hl.large.sixteen
  have hh := hl.late_total (late i U) (fun u => (budget u:ℝ)) (fun _ => group i)
    (fun _ hh => (mem_Ioc.mp hh).1) (fun _ hh => by have := (late_mem hh).2; omega)
    (fun _ _ => le_rfl) (fun _ _ => Nat.cast_nonneg _)
    (fun t hh => hw t (late_mem hh).1)
  have hm : (budget i:ℝ)/(256*i) ≤ budget i/2 := by
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith only [hp])
  unfold premium
  rw [← mul_sum,mul_left_comm]
  linarith only [hh,hm]

end Scan
end World
end
end Erdos1183
