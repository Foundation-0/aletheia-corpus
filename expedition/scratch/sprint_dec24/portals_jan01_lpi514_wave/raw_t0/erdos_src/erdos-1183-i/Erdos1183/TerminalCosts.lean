import Erdos1183.Uniform

/-! Finite failure budgets at one common moment exponent. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {Ω α : Type*} [Fintype Ω] {μ : Law Ω} {B E : Set Ω} {q a b : ℕ}
variable {F G : Ω → Prop}

def Costs (μ : Law Ω) (B : Set Ω) (q a : ℕ) (F : Ω → Prop) :=
  μ.P {ω | ω ∈ B ∧ ¬ F ω} * 2^q ≤ a

theorem price_union (μ : Law Ω) (T : Finset α) (Y : α → Set Ω)
    (hc : ∀ ω ∈ E, ∃ x ∈ T, ω ∈ Y x)
    (hb : ∀ x ∈ T, μ.P (Y x) * 2^q ≤ a) :
    μ.P E * 2^q ≤ ((T.card*a:ℕ):ℝ) := by
  refine (mul_le_mul_of_nonneg_right (μ.union_bound T Y hc) (by positivity)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum hb).trans_eq (by simp)

theorem no_cost (h : ∀ ω ∈ B, F ω) : Costs μ B q a F := by
  have hh : μ.P {ω | ω ∈ B ∧ ¬ F ω} ≤ 0 := by
    by_contra! hp
    obtain ⟨ω,hω,he⟩ := μ.witness hp
    exact he (h ω hω)
  exact (mul_nonpos_of_nonpos_of_nonneg hh (by positivity)).trans (by positivity)

namespace Costs

theorem raise (h : Costs μ B q a F) (ha : a ≤ b) : Costs μ B q b F :=
  le_trans h (Nat.cast_le.mpr ha)

theorem sub (h : Costs μ B q a F) (he : E ⊆ B) : Costs μ E q a F :=
  le_trans (mul_le_mul_of_nonneg_right (μ.P_mono (B := {ω | ω ∈ B ∧ ¬ F ω}) (fun _ hx => ⟨he hx.1,hx.2⟩))
    (by positivity)) h

theorem imply (h : Costs μ B q a F) (he : ∀ ω ∈ B, F ω → G ω) : Costs μ B q a G :=
  le_trans (mul_le_mul_of_nonneg_right
    (μ.P_mono (B := {ω | ω ∈ B ∧ ¬ F ω}) (fun ω hx => ⟨hx.1,fun hf => hx.2 (he ω hx.1 hf)⟩)) (by positivity)) h

theorem all (T : Finset α) (F : α → Ω → Prop) (h : ∀ x ∈ T, Costs μ B q a (F x)) :
    Costs μ B q (T.card*a) (fun ω => ∀ x ∈ T, F x ω) := by
  apply price_union μ T (fun x => {ω | ω ∈ B ∧ ¬ F x ω}) _ h
  rintro ω ⟨hω,he⟩
  push Not at he
  obtain ⟨x,hx,hf⟩ := he
  exact ⟨x,hx,hω,hf⟩

theorem bind (h : Costs μ B q a F) (hg : Costs μ {ω | ω ∈ B ∧ F ω} q b G) :
    Costs μ B q (a+b) (fun ω => F ω ∧ G ω) := by
  let R := {ω | ω ∈ B ∧ ¬ F ω}
  let S := {ω | (ω ∈ B ∧ F ω) ∧ ¬ G ω}
  let T := {ω | ω ∈ B ∧ ¬ (F ω ∧ G ω)}
  have hh : μ.P T ≤ μ.P R + μ.P S := by
    unfold Law.P
    rw [← μ.E_add]
    apply μ.E_mono
    intro ω
    by_cases he : ω ∈ T
    · rw [ind_of_mem he]
      by_cases hf : F ω
      · rw [ind_of_mem (show ω ∈ S from ⟨⟨he.1,hf⟩,fun hh => he.2 ⟨hf,hh⟩⟩)]
        exact le_add_of_nonneg_left (ind_nn _ _)
      rw [ind_of_mem (show ω ∈ R from ⟨he.1,hf⟩)]
      exact le_add_of_nonneg_right (ind_nn _ _)
    rw [ind_of_notMem he]
    exact add_nonneg (ind_nn _ _) (ind_nn _ _)
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [add_mul,Nat.cast_add]
  exact add_le_add h hg

theorem both (h : Costs μ B q a F) (hg : Costs μ B q b G) :
    Costs μ B q (a+b) (fun ω => F ω ∧ G ω) :=
  h.bind (hg.sub (fun _ hx => hx.1))

end Costs
end
end Erdos1183.Terminal.Run
