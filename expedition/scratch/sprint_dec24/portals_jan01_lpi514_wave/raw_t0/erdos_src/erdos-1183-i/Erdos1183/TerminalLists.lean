import Erdos1183.TerminalCrowdPrice

/-! A remote row is determined by two points of its first successful
copy, one translation, and the number of gaps. Its step need not be
bounded by any function of the local length. -/

namespace Erdos1183.Terminal.Run
open Finset Growth
open scoped Classical
noncomputable section

variable {Ω ι : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {A S : Finset ℕ} {v : RunRow} {a b c j k M n q : ℕ}

def listRows (A : Finset ℕ) (n : ℕ) :=
  let R := range (n^2+1)
  ((A ×ˢ A) ×ˢ (R ×ˢ R)).image fun p =>
    (⟨p.1.1-p.2.1,p.1.2-p.1.1,p.2.2⟩ : RunRow)

theorem listRows.polynomial (hn : 2 ≤ n) (ha : A.card ≤ n^c) :
    (listRows A n).card ≤ n^((c+c)+(3+3)) := by
  unfold listRows
  refine card_image_le.trans ?_
  simp only [card_product,card_range,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha ha)
    (Nat.mul_le_mul (square_add hn) (square_add hn))

theorem listRows.mem (ha : S ⊆ A) (hj : j ≤ n^2) (hv : v.sites j ⊆ S)
    (h₀ : 0 < v.gaps) (hg : v.gaps ≤ n^2) : v ∈ listRows A n := by
  have h₁ := ha (Anchor.row_values hv 1 (by omega))
  rw [one_mul] at h₁
  refine mem_image.mpr ⟨((v.base+j,v.base+j+v.step),j,v.gaps),?_,?_⟩
  · exact mem_product.mpr ⟨mem_product.mpr ⟨ha (Anchor.first_mem hv),h₁⟩,
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_range.mpr (Nat.lt_succ_of_le hg)⟩⟩
  simp

theorem listRows.successful {rows : List RunRow} (ha : S ⊆ A)
    (hm : M ≤ n^2) (hj : j ∈ success S M rows) (hv : v ∈ rows)
    (h₀ : 0 < v.gaps) (hg : v.gaps ≤ n^2) : v ∈ listRows A n :=
  listRows.mem ha ((mem_success.mp hj).1.trans hm) ((mem_success.mp hj).2 _ hv) h₀ hg

namespace Costs

theorem guard {P Q : Ω → Prop}
    (h : Costs μ {ω | ω ∈ E ∧ P ω} q a Q) :
    Costs μ E q a (fun ω => P ω → Q ω) := by
  unfold Costs at *
  simpa only [Set.mem_ofPred_eq,Classical.not_imp,and_assoc] using h

theorem cover (T : Finset ι) (P : ι → Ω → Prop)
    (h : ∀ t ∈ T, Costs μ E q a (P t))
    (hh : ∀ ω ∈ E, ∀ t, t ∉ T → P t ω) :
    Costs μ E q (T.card*a) (fun ω => ∀ t, P t ω) := by
  apply (Costs.all T P h).imply
  intro ω hω hp t
  by_cases ht : t ∈ T
  · exact hp t ht
  exact hh ω hω t ht

theorem bounded (n : ℕ) (P : ℕ → Ω → Prop) (h : ∀ t < n, Costs μ E q a (P t)) :
    Costs μ E q (n*a) (fun ω => ∀ t < n, P t ω) := by
  simpa using Costs.all (range n) P (fun t ht => h t (mem_range.mp ht))

theorem conditional {p : Prop} {Q : Ω → Prop} (h : p → Costs μ E q a Q) :
    Costs μ E q a (fun ω => p → Q ω) := by
  by_cases hp : p
  · exact (h hp).imply fun _ _ ht _ => ht
  exact no_cost (fun _ _ h => (hp h).elim)

end Costs
end
end Erdos1183.Terminal.Run
