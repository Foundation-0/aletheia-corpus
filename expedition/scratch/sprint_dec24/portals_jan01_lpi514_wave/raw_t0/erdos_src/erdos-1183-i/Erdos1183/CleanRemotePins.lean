import Erdos1183.CleanRemoteInvoice

/-!
Sparse masks taken from designated independent coordinates of a
larger product. These coordinates are the final thinning entries in
the second conditioning of an opening supermask.
-/
namespace Erdos1183.Near.Remote
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ α K : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (κ i)] [DecidableEq K]
  {d B : ℝ} {P : ∀ i, Law (κ i)}

structure Pins (P : ∀ i, Law (κ i)) (d : ℝ) (K : Type*) where
  pos : 0 ≤ d
  tag : K → ι
  bit : (∀ i, κ i) → K → Bool
  unique : Function.Injective tag
  reads : ∀ k, Reads {tag k} (fun x => bit x k)
  small : ∀ k, (product P).P {x | bit x k = true} ≤ nominal d

namespace Pins
variable (a : Pins P d K) (r : Restriction K)

def scope := r.test.scope.image a.tag
def bad := {x | ¬r.keeps (a.bit x)}

theorem observed : Reads (a.scope r) (fun x => x ∈ a.bad r) := by
  intro x y he
  have h : ∀ k ∈ r.test.scope, a.bit x k = a.bit y k := by
    intro k hk
    apply a.reads k
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact he _ (mem_image_of_mem _ hk)
  simp only [bad,Set.mem_ofPred_eq,Restriction.keep_iff,not_not]
  exact r.test.reads_bad _ _ h

theorem price {δ : ℝ} (h : r.Fit d δ) :
    (product P).P (a.bad r) ≤ Real.exp (1-d*r.cap) := by
  let H := fun k => {x | a.bit x k = true}
  let q := fun k => ({a.tag k} : Finset ι)
  have hs : Separate (univ.image r.key) q := by
    intro k _ j _ hn
    simp [q,a.unique.ne hn]
  refine (bucket_upper P (I := univ) (H := H) (u := r.cap) h.double (show (0:ℝ) ≤ 3*d/2 by have := a.pos; positivity)
    (Real.exp_pos _).le ?_ hs (fun k _ => a.small k) ?_).trans ?_
  · intro k _
    exact readInd ((a.reads k).comp (fun z => z = true))
  · intro x hx
    have he : select univ (H ∘ r.key) x = draw r.key (a.bit x) := by
      ext j
      simp [select,H,draw]
    rw [he]
    exact le_of_not_ge hx
  rw [card_univ,Fintype.card_fin]
  exact r.tail h

variable {r : τ → Restriction K} [Fintype τ] [DecidableEq τ]

def stage (r : τ → Restriction K) : Stage τ ι κ where
  law := P
  scope j := a.scope (r j)
  bad j := a.bad (r j)
  reads j := a.observed (r j)

omit [Fintype τ] [DecidableEq τ] in
theorem small_scope (h : ∀ j, (r j).Fit d (Real.exp (-B))) (j : τ) :
    ((a.stage r).scope j).Nonempty ∧
      Real.exp (-B)*((a.stage r).scope j).card ≤ 1/2 := by
  refine ⟨((r j).test.scope_pos (h j).positive).image _,?_⟩
  have hv : ((a.stage r).scope j).card ≤ (r j).length :=
    card_image_le.trans (r j).test.scope_card
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (Real.exp_pos _).le).trans (h j).small

theorem load (v : Invoice r d B α) (h : ∀ j, (r j).Fit d (Real.exp (-B))) :
    Load univ (a.stage r).scope (a.stage r).price (Real.exp (-B)/8) := by
  have hp := v.load (w := (a.stage r).price) (fun _ => (product P).P_nn _)
    (fun j => a.price _ (h j))
  intro i
  by_cases he : ∃ k, a.tag k = i
  · obtain ⟨k,rfl⟩ := he
    refine le_trans ?_ (hp k)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (product P).P_nn _)
    intro j hj
    obtain ⟨m,hm,hh⟩ := mem_image.mp (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,a.unique hh ▸ hm⟩
  have hs : (univ.filter fun j => i ∈ (a.stage r).scope j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨m,_,hh⟩ := mem_image.mp (mem_filter.mp hj).2
    exact he ⟨m,hh⟩
  rw [hs,sum_empty]
  positivity

end Pins
end
end Erdos1183.Near.Remote
