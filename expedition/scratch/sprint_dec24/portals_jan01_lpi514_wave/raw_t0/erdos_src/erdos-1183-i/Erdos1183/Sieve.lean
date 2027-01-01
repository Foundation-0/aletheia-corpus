import Erdos1183.Greedy

/-! A count version of pruned moments. The per-extension loss can
be arbitrary for each ordered history. Only surviving lists need
a probability proof. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

namespace Sieve
variable {τ Ω : Type*} [DecidableEq τ] [Fintype Ω] {s : Finset τ} {μ : Law Ω}
    {r : List τ → Finset τ} {k : ℕ} {e p t : ℝ} {A : τ → Set Ω} {B : Set Ω}

def Valid (r : List τ → Finset τ) : List τ → Prop
  | [] => True
  | a :: l => a ∈ r l ∧ Valid r l

def occurs (r : List τ → Finset τ) (A : τ → Set Ω) (l : List τ) :=
  {x | Valid r l ∧ ∀ a ∈ l, x ∈ A a}

omit [DecidableEq τ] [Fintype Ω] in
theorem eval (A : τ → Set Ω) (s : Finset τ) (x : Ω) :
    ∑ j ∈ s, ind (A j) x = ((s.filter fun j => x ∈ A j).card:ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun j _ => by by_cases h : x ∈ A j <;> simp [ind,cut,h]

omit [Fintype Ω] in
theorem prune (A : τ → Set Ω)
    (hr : ∀ l, l.length < k → r l ⊆ s)
    (hh : ∀ l, l.length < k → ((s \ r l).card:ℝ) ≤ e) :
    Prunes r (fun x => ((s.filter fun a => x ∈ A a).card:ℝ)) e
      (fun l => ind (occurs r A l)) k := by
  rw [← funext (eval A s)]
  apply prunes_sdiff s (fun a => ind (A a)) (fun _ _ => ind_nn _ _) hr
  · intro l hl x
    rw [eval]
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hh _ hl)
  intro l hl a ha x
  by_cases hx : x ∈ occurs r A l
  · by_cases hy : x ∈ A a
    · have hz : x ∈ occurs r A (a::l) := by
        exact ⟨⟨ha,hx.1⟩,List.forall_mem_cons.mpr ⟨hy,hx.2⟩⟩
      rw [ind_of_mem hx,ind_of_mem hy,ind_of_mem hz,mul_one]
    rw [ind_of_notMem hy,mul_zero]
    exact ind_nn _ _
  rw [ind_of_notMem hx,zero_mul]
  exact ind_nn _ _

theorem tail (hr : ∀ l : List τ, l.length < k → r l ⊆ s)
    (hh : ∀ l : List τ, l.length < k → ((s \ r l).card:ℝ) ≤ e)
    (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hb : ∀ x ∈ B, e + t ≤ ((s.filter fun a => x ∈ A a).card:ℝ))
    (hv : ∀ l : List τ, l.length = k → Valid r l →
      μ.P {x | ∀ a ∈ l, x ∈ A a} ≤ p^k) :
    μ.P B * t^k ≤ (s.card * p)^k := by
  have hc : Prices r (fun l => p^l.length) (s.card*p) k := by
    intro l hl
    simp only [List.length_cons,sum_const,nsmul_eq_mul,pow_succ]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hr _ hl)))
      (by positivity : 0 ≤ p^l.length*p)).trans_eq (by ring)
  have ha (l : List τ) (hl : l.length = k) :
      μ.E (ind (occurs r A l)) ≤ p^l.length := by
    rw [hl]
    by_cases h : Valid r l
    · simpa only [P,occurs,h,true_and] using hv _ hl h
    have hz : ind (occurs r A l) = fun _ => 0 :=
      funext fun _ => ind_of_notMem fun hx => h hx.1
    rw [hz,E_const]
    positivity
  have hz (x : Ω) : ind B x ≤ ind (occurs r A []) x := by
    rw [ind_of_mem (show x ∈ occurs r A [] from ⟨trivial,by simp⟩)]
    exact ind_le _ _
  simpa using pruned_tail ht hb hz (prune A hr hh) hc (by positivity) ha

end Sieve
end
end Erdos1183.Law
