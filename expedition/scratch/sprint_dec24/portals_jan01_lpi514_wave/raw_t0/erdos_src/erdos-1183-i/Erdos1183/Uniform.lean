import Erdos1183.Factors

/-! Finite union bounds, uniform sampling and deterministic selection. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


theorem E_mono_support (μ : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < μ.mass x → f x ≤ g x) : μ.E f ≤ μ.E g := by
  apply sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem exists_le (μ : Law Ω) (f : Ω → ℝ) : ∃ x, 0 < μ.mass x ∧ f x ≤ μ.E f := by
  have hp : ∃ x, 0 < μ.mass x := by
    by_contra! h
    have hz : 1 ≤ (0:ℝ) := by
      rw [← μ.total]
      exact sum_nonpos fun x _ => h x
    norm_num at hz
  obtain ⟨x,hx⟩ := hp
  by_contra! h
  have he : μ.E (fun _ => μ.E f) < μ.E f := by
    apply sum_lt_sum
    · intro y _
      rcases (μ.nonneg y).eq_or_lt with hz | hy
      · simp [← hz]
      · exact (mul_lt_mul_of_pos_left (h y hy) hy).le
    · exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rw [E_const] at he
  exact (lt_irrefl _ he)

theorem union_bound {τ : Type*} (μ : Law Ω) {A : Set Ω} (s : Finset τ) (B : τ → Set Ω)
    (h : ∀ x ∈ A, ∃ a ∈ s, x ∈ B a) :
    μ.P A ≤ ∑ a ∈ s, μ.P (B a) := by
  simp only [P]
  rw [← μ.E_sum s (fun a => ind (B a))]
  apply μ.E_mono
  intro x
  by_cases hx : x ∈ A
  · obtain ⟨a,ha,he⟩ := h x hx
    rw [ind_of_mem hx,← ind_of_mem he]
    exact single_le_sum (f := fun a => ind (B a) x) (fun _ _ => ind_nn _ _) ha
  · rw [ind_of_notMem hx]
    exact sum_nonneg fun _ _ => ind_nn _ _

theorem select_cost (μ : Law Ω) {A : Set Ω} {f : Ω → ℝ} {t : ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 < t)
    (h : μ.E f + t * μ.P A < t) :
    ∃ x, 0 < μ.mass x ∧ x ∉ A ∧ f x < t := by
  obtain ⟨x,hx,hc⟩ := μ.exists_le (fun x => f x + t * ind A x)
  rw [μ.E_add f (fun x => t * ind A x),μ.E_mul] at hc
  have he := hc.trans_lt h
  refine ⟨x,hx,?_,?_⟩
  · intro ha
    rw [ind_of_mem ha,mul_one] at he
    linarith only [he,hf x]
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg ht.le (ind_nn _ _))) he

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem E_uniform [Nonempty Ω] (f : Ω → ℝ) :
    (uniform Ω).E f = (∑ x, f x) / Fintype.card Ω := by
  simp only [uniform,E,← mul_sum,div_eq_inv_mul]

theorem E_uniform_on {τ : Type*} (s : Finset τ) [Nonempty s] (f : τ → ℝ) :
    (uniform s).E (fun x => f x.val) = (∑ x ∈ s, f x) / s.card := by
  rw [E_uniform,Fintype.card_coe]
  congr 1
  exact sum_attach s f

theorem P_uniform [Nonempty Ω] [DecidableEq Ω] (s : Finset Ω) :
    (uniform Ω).P (s : Set Ω) = (s.card : ℝ) / Fintype.card Ω := by
  rw [P,E_uniform]
  simp [ind,cut]

end
end Erdos1183.Law
