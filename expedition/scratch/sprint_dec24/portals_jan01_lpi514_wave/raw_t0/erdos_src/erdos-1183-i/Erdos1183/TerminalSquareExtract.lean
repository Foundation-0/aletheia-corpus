import Erdos1183.TerminalSquareName

/-! A separated square of accepted vertical columns is a fixed
request with pairwise disjoint primary-letter sets. -/

namespace Erdos1183.Terminal.Run.Square
open Finset
open scoped Classical
noncomputable section

variable {β : Type*} {G : ℤ → β}
variable {k M t j : ℕ} {v : RunRow} {S : Finset ℕ}

def Seen (G : ℤ → β) (S : Finset ℕ) (M : ℕ) (v : RunRow) (p : Name k) :=
  (∀ i, start p i ∈ success S M [v]) ∧
    Pairwise fun i i' => Disjoint (offsetKeys G (offsets v) (start p i))
      (offsetKeys G (offsets v) (start p i'))

theorem read {z : β} (hz : z ∈ offsetKeys G (offsets v) j) :
    ∃ t ≤ v.gaps, G (((v.base+j:ℕ):ℤ)+t*v.step) = z := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),by
    congr 1
    simp only [Nat.cast_add,Nat.cast_mul]
    ring⟩

theorem extract (hk : 0 < k)
    (h : ¬ SquareLaw G (verticalPositions S M v) k v.gaps v.step) :
    ∃ p ∈ names k M, Seen G S M v p := by
  unfold SquareLaw at h
  push Not at h
  obtain ⟨a,X,Y,hx,hy,hs,hd,_⟩ := h
  obtain ⟨p,hp,f,g,hf,hg,he⟩ := normalize hk hx hy hs
  refine ⟨p,hp,?_,?_⟩
  · intro i
    have hh : v.base+start p i ∈ verticalPositions S M v := by
      rw [he i]
      exact hs _ (hf _) _ (hg _)
    obtain ⟨_,hu,hv⟩ := verticalPositions_mem.mp hh
    refine mem_success.mpr ⟨by omega,?_⟩
    intro u hu
    rw [show u = v by simpa using hu]
    exact hv
  intro i i' hi
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨r,hr,hz⟩ := read hz
  obtain ⟨t,ht,hz'⟩ := read hz'
  rw [he i] at hz
  rw [he i'] at hz'
  obtain ⟨h₁,h₂⟩ := hd _ (hf _) _ (hg _) _ (hf _) _ (hg _) r hr t ht (hz.trans hz'.symm)
  exact hi (Prod.ext (f.injective h₁) (g.injective h₂))

end
end Erdos1183.Terminal.Run.Square
