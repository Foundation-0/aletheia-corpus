import Erdos1183.Uniform
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Finite words recording leaves of bad trees. Numerical summation may
discard both separation and homogeneity after applying the probability bound. -/

namespace Erdos1183.Tree.Words
open Finset
open scoped Classical BigOperators

variable {ι β V : Type*}

noncomputable def weight (f : β → ℝ) (l : List β) : ℝ := (l.map f).prod

theorem weight_nn {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) (l : List β) : 0 ≤ weight f l := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    simp only [weight,List.map_cons,List.prod_cons]
    exact mul_nonneg (hf _) ih

@[simp] theorem weight_one (f : β → ℝ) (x : β) : weight f [x] = f x := by simp [weight]

@[simp] theorem weight_append (f : β → ℝ) (l m : List β) :
    weight f (l ++ m) = weight f l * weight f m := by simp [weight]

noncomputable def pack (A : Finset (List β)) : ℕ → Finset (List β)
  | 0 => {[]}
  | n+1 => (A ×ˢ pack A n).image fun p => p.1 ++ p.2

theorem mem_pack {A : Finset (List β)} (f : ι → List β) (s : List ι)
    (h : ∀ i ∈ s, f i ∈ A) : s.flatMap f ∈ pack A s.length := by
  induction s with
  | nil => simp [pack]
  | cons i s ih =>
    rw [List.length_cons,pack,List.flatMap_cons]
    exact mem_image.mpr ⟨(f i,s.flatMap f),mem_product.mpr
      ⟨h _ (by simp),ih (fun x hx => h _ (by simp [hx]))⟩,rfl⟩

theorem sum_union_bound [DecidableEq β] {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) (A B : Finset β) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

theorem sum_biUnion_bound [DecidableEq β] {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) (A : Finset ι)
    (B : ι → Finset β) :
    (∑ x ∈ A.biUnion B, f x) ≤ ∑ i ∈ A, ∑ x ∈ B i, f x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (sum_union_bound hf _ _).trans (add_le_add_right ih _)

theorem pack_cost {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) (A : Finset (List β)) (n : ℕ) :
    (∑ l ∈ pack A n, weight f l) ≤ (∑ l ∈ A, weight f l)^n := by
  induction n with
  | zero => simp [pack,weight]
  | succ n ih =>
    rw [pack,pow_succ']
    refine le_trans (sum_image_le_of_nonneg (fun _ _ => weight_nn hf _)) ?_
    rw [sum_product]
    simp only [weight_append,← mul_sum,← sum_mul]
    exact mul_le_mul_of_nonneg_left ih (sum_nonneg fun _ _ => weight_nn hf _)

noncomputable def singles (A : Finset β) := A.image (fun x => [x])

theorem single_mem {A : Finset β} {x : β} (hx : x ∈ A) : [x] ∈ singles A :=
  mem_image.mpr ⟨x,hx,rfl⟩

theorem singles_cost {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) (A : Finset β) :
    (∑ l ∈ singles A, weight f l) ≤ ∑ x ∈ A, f x := by
  unfold singles
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => weight_nn hf _)) ?_
  simp

/-- A direct primitive child records only its own test. Only children
which branch have to pay for a full name. -/
structure Menu (V β : Type*) where
  primitive : V → Finset β
  direct : V → Finset β
  children : V → Finset V
  arity : V → ℕ

namespace Menu
variable (M : Menu V β)

noncomputable def candidates (d : V → Finset (List β)) (v : V) :=
  singles (M.direct v) ∪ (M.children v).biUnion d

noncomputable def internal : ℕ → V → Finset (List β)
  | 0, _ => ∅
  | h+1, v => pack (M.candidates (internal h) v) (M.arity v)

noncomputable def any (h : ℕ) (v : V) := singles (M.primitive v) ∪ M.internal h v

/-- The numerical one-child inequalities, independent of how a branch
was chosen and of any probabilistic correlation. -/
structure Costs (f : β → ℝ) (B : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  positive : ∀ v, 0 ≤ B v
  branch : ∀ v, ((∑ x ∈ M.direct v, f x) + ∑ u ∈ M.children v, B u) ^ M.arity v ≤ B v


variable {M} {f : β → ℝ} {B : V → ℝ}

theorem Costs.internal (h : M.Costs f B) (d : ℕ) (v : V) :
    (∑ l ∈ M.internal d v, weight f l) ≤ B v := by
  induction d generalizing v with
  | zero => simpa [Menu.internal] using h.positive v
  | succ d ih =>
    rw [Menu.internal]
    refine (pack_cost h.nonneg _ _).trans (le_trans ?_ (h.branch v))
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => weight_nn h.nonneg _)
    unfold candidates
    refine (sum_union_bound (weight_nn h.nonneg) _ _).trans ?_
    apply add_le_add (singles_cost h.nonneg _)
    exact (sum_biUnion_bound (weight_nn h.nonneg) _ _).trans (sum_le_sum fun u _ => ih u)

theorem Costs.any (h : M.Costs f B) (d : ℕ) (v : V) :
    (∑ l ∈ M.any d v, weight f l) ≤ (∑ x ∈ M.primitive v, f x) + B v := by
  unfold Menu.any
  exact (sum_union_bound (weight_nn h.nonneg) _ _).trans
    (add_le_add (singles_cost h.nonneg (M.primitive v)) (h.internal d v))

end Menu
end Erdos1183.Tree.Words



