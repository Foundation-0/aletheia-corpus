import Erdos1183.TerminalPoolCost
import Erdos1183.TerminalGreedyHalf

/-! Fixed physical requests from a tuple of disjoint full offset pools.
Both fair-key and full-key counts add on such a tuple. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical
noncomputable section

variable {β γ : Type*} {G : ℤ → β} {W : ℤ → γ}
variable {P : Finset ℤ} {T A : Finset ℕ} {q g w s : ℕ}
variable {J : Fin q → ℕ} {Y : Fin q → Finset ℕ}

structure ReadSize (G : ℤ → β) (W : ℤ → γ) (A : Finset ℕ)
    (s g w : ℕ) (T : Finset ℕ) : Prop where
  inside : T ⊆ A
  size : T.card ≤ s
  fair : g ≤ keyCount G T
  full : w ≤ keyCount W T

theorem add_keys (hr : ∀ x y : ℕ, W x = W y → G x = G y)
    (hp : Pairwise fun i j => Disjoint (offsetKeys G P (J i)) (offsetKeys G P (J j)))
    (hc : ∀ i, Covered P (J i) (Y i)) (hw : ∀ i, w ≤ keyCount W (Y i)) :
    q*w ≤ keyCount W (univ.biUnion Y) := by
  let F (i : Fin q) := (Y i).image fun x : ℕ => W x
  have hd : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro z hzi hzj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hzi
    obtain ⟨y,hy,he⟩ := mem_image.mp hzj
    apply disjoint_left.mp (hp hij) ((hc i).keys G (mem_image_of_mem _ hx))
    apply (hc j).keys G
    exact mem_image.mpr ⟨y,hy,hr _ _ he⟩
  unfold keyCount
  rw [biUnion_image,card_biUnion hd]
  have hh : q*w = ∑ _i : Fin q, w := by simp
  rw [hh]
  exact sum_le_sum fun i _ => hw i

theorem ReadSize.join (hr : ∀ x y : ℕ, W x = W y → G x = G y)
    (hp : Pairwise fun i j => Disjoint (offsetKeys G P (J i)) (offsetKeys G P (J j)))
    (hc : ∀ i, Covered P (J i) (Y i)) (hy : ∀ i, ReadSize G W A s g w (Y i)) :
    ReadSize G W A (q*s) (q*g) (q*w) (univ.biUnion Y) := by
  refine ⟨?_,?_,add_keys (fun _ _ h => h) hp hc (fun i => (hy i).fair),
    add_keys hr hp hc (fun i => (hy i).full)⟩
  · exact biUnion_subset.mpr fun i _ => (hy i).inside
  simpa using card_biUnion_le_card_mul univ Y s (fun i _ => (hy i).size)

end
end Erdos1183.Terminal.Run
