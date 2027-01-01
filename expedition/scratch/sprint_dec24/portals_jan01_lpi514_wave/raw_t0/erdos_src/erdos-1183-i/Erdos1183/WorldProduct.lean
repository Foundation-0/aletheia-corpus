import Erdos1183.WorldStitch
import Erdos1183.Tensor

/-! Fixed observed sites split across the children. Their pre-cutoff
cells are wholly contained in the same child, hence the total price
is still proportional to the cardinality of the original request. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {K : Type} {q : Ray} {r : Record}
namespace Partition
variable (a : P.Partition S b K) {k' : K}
theorem in_portion : x ∈ a.portion T k' ↔ x ∈ T ∧ a.atSite x = k' :=
  mem_filter

variable [Fintype K] [DecidableEq K] {α : K → Type} [∀ k, Fintype (α k)]
    {μ ν : ∀ k, Law (α k)} {R : ∀ k, α k → Record} {c : ℝ}

theorem sum_card (T : Finset ℕ) : (∑ k, (a.portion T k).card) = T.card := by
  have h := sum_fiberwise_of_maps_to (s := T) (t := univ) (g := a.atSite)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro k _
  congr 1
  ext x
  simp [portion]

theorem prices (T : Finset ℕ) (c : ℝ) :
    (∏ k, Real.exp (c*(a.portion T k).card)) = Real.exp (c*T.card) := by
  rw [← Real.exp_sum,← mul_sum,← Nat.cast_sum,a.sum_card]

theorem around_key (hb : slab B ≤ b) (ht : T ⊆ S)
    (hx : x ∈ P.around S (slab B) T) :
    x ∈ P.around (a.part (a.atSite x)) (slab B) (a.portion T (a.atSite x)) := by
  obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a.intro_site hx,y,a.in_portion.mpr ⟨hy,((a.eq _ hx _ (ht hy)).mpr
    (coarsen hb he)).symm⟩,he⟩

def parts (P : World) (A B : ℕ) (T : Finset ℕ)
    (a : P.Partition S b K) (R : ∀ k, α k → Record) (k : K) (z : α k) :=
  P.peek (a.part k) A B (a.portion T k) (R k z)

theorem separate (hb : slab B ≤ b) (ht : T ⊆ S) {z z' : ∀ k, α k}
    (he : observe univ (parts P A B T a R) z = observe univ (parts P A B T a R) z') :
    P.peek S A B T (a.join R z) = P.peek S A B T (a.join R z') := by
  have hh (k : K) : parts P A B T a R k (z k) = parts P A B T a R k (z' k) :=
    congrFun he ⟨k,mem_univ _⟩
  refine Prod.ext (Record.view_iff.mpr ?_) (Record.view_iff.mpr ?_)
  · intro x hx
    exact Record.view_iff.mp (congrArg Prod.fst (hh (a.atSite x))) x (a.in_portion.mpr ⟨hx,rfl⟩)
  intro x hx
  exact Record.view_iff.mp (congrArg Prod.snd (hh (a.atSite x))) x (a.around_key hb ht hx)

theorem product_bound (hb : slab B ≤ b)
    (h : ∀ k, P.Against (a.part k) A B (R k) (μ k) (ν k) c) :
    P.Against S A B (a.join R) (product μ) (product ν) c := by
  intro T ht f hf hn
  rw [← a.prices T]
  refine dominates_product (π := parts P A B T a R)
    (fun k _ => h k _ (a.project ht k)) (fun _ _ => (Real.exp_pos _).le) f ?_ hn
  exact fun _ _ he => hf _ _ (a.separate hb ht he)

theorem positive {z : ∀ k, α k} (hz : 0 < (product μ).mass z) (k : K) :
    0 < (μ k).mass (z k) := by
  by_contra! h
  exact hz.ne' (prod_eq_zero (mem_univ k) (le_antisymm h ((μ k).nonneg _)))

end Partition
end World
end
end Erdos1183
