import Erdos1183.WorldModel
import Erdos1183.Tensor

/-! A single high-probability event per assignment region can be
imposed after the ordinary sweep. It need not be local in the sites
of a later observation. -/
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

structure Keeps (μ : Law α) (E : Set α) (d : ℝ) : Prop where
  nn : 0 ≤ d
  small : d ≤ 1/2
  price : 1-d ≤ μ.P E

namespace Keeps
variable {E : Set α}

theorem pos (h : Keeps μ E d) : 0 < μ.P E :=
  lt_of_lt_of_le (by linarith only [h.small]) h.price

theorem live (h : Keeps μ E d) {x : α} (hx : 0 < (μ.cond h.pos).mass x) :
    0 < μ.mass x ∧ x ∈ E := by
  have he := μ.cond_support h.pos hx
  refine ⟨?_,he⟩
  by_contra! hi
  have hh := le_antisymm hi (μ.nonneg x)
  simp [Law.cond,hh] at hx

theorem change (h : Keeps μ E d) (ha : P.Against S A B R μ ν c) :
    P.Against S A B R (μ.cond h.pos) ν (c + 2*d) := by
  apply against_nonempty
  intro T ht hn f hf hp
  have hh := (ha _ ht).shrink (Set.subset_univ E) f hf hp
  rw [cut_univ,E_cond,div_le_iff₀ h.pos,add_mul,Real.exp_add]
  have hl : 1 ≤ Real.exp (2*d*T.card) * μ.P E :=
    (renew_cost h.nn h.small).trans (mul_le_mul
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right (mul_nonneg (by norm_num) h.nn)
        (by exact_mod_cast card_pos.mpr hn))) h.price (by linarith only [h.small])
      (Real.exp_pos _).le)
  refine hh.trans ((le_mul_of_one_le_right
    (mul_nonneg (Real.exp_pos _).le (ν.E_nn hp)) hl).trans_eq ?_)
  ring

def impose (h : Keeps μ E d) (m : P.Model S A B D U V R μ c) :
    P.Model S A B D U V R (μ.cond h.pos) (c + 2*d) where
  ext := m.ext
  old := m.old
  addr := m.addr
  display := m.display
  against := h.change m.against

end Keeps
end World
end
end Erdos1183
