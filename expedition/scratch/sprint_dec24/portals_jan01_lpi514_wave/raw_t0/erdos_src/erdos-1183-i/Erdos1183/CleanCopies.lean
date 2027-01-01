import Erdos1183.CleanOldCost
import Erdos1183.CleanGate

/-!
For a fixed history, each factor of the current demand is measured on
its own independent copy of the whole current table. The earlier
history is shared. The resulting identities are exact.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {Ω τ : Type*} [Fintype Ω]

def simultaneous (A : τ → Set Ω) (h : List τ) :=
  {x : Fin h.length → Ω | ∀ i, x i ∈ A (h.get i)}

def many (μ : Law Ω) (q : ℕ) := product (fun _ : Fin q => μ)

omit [Fintype Ω] in
theorem terms_prod (h : List τ) (f : τ → ℝ) :
    (∏ i : Fin h.length, f (h.get i)) = (h.map f).prod := by
  induction h with
  | nil => simp
  | cons j h _ =>
    change (∏ i : Fin (h.length+1), f ((j::h).get i)) = _
    rw [Fin.prod_univ_succ]
    simp

theorem independent_copies (μ : Law Ω) (A : τ → Set Ω) (h : List τ) :
    (many μ h.length).P (simultaneous A h) =
      (h.map (fun a => μ.P (A a))).prod := by
  let B := fun (i : Fin h.length) => {x : Fin h.length → Ω | x i ∈ A (h.get i)}
  have he : ind (simultaneous A h) =
      fun x => ∏ i : Fin h.length, ind (A (h.get i)) (x i) := by
    have hs : simultaneous A h = {x | ∀ i ∈ univ, x ∈ B i} := by
      ext x
      simp [simultaneous,B]
    rw [hs]
    exact funext fun x => (ind_all univ B x).symm
  rw [P,he,many,E_prod (fun _ => μ) univ (fun i => ind (A (h.get i)))]
  exact terms_prod h (fun a => μ.P (A a))

namespace Test

variable {K : Type*} [DecidableEq K] [Fintype K] {p : ℝ}

def atKey (k : K) (r : Test K) := r.active (k ∈ r.scope)

omit [Fintype K] in
theorem atKey_iff (k : K) (r : Test K) (x : K → Bool) :
    x ∈ (r.atKey k).bad ↔ k ∈ r.scope ∧ x ∈ r.bad := Iff.rfl

theorem atKey_price (hp : p ∈ Set.Icc (0:ℝ) 1) (k : K) (r : Test K) :
    (r.atKey k).demand hp = if k ∈ r.scope then r.demand hp else 0 := by
  by_cases he : k ∈ r.scope
  · have hbad : (r.atKey k).bad = r.bad := by
      ext x
      rw [atKey_iff,and_iff_right he]
    rw [ite_eq_left he,demand,hbad]
    rfl
  · rw [ite_eq_right he,demand,atKey,inactive he]
    simp [P,Law.E,ind,cut]

theorem atKey_load (hp : p ∈ Set.Icc (0:ℝ) 1) (k : K) (rs : Finset τ)
    (test : τ → Test K) :
    (∑ j ∈ rs, ((test j).atKey k).demand hp) =
      ∑ j ∈ rs with k ∈ (test j).scope, (test j).demand hp := by
  simp only [atKey_price,sum_filter]

end Test
end
end Erdos1183.Near
