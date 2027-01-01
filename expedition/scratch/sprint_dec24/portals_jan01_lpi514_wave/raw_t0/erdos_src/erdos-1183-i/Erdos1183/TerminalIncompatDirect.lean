import Erdos1183.TerminalBundles
import Erdos1183.TerminalMovers
import Erdos1183.TerminalCleanGrid

/-! A direct entropy estimate on a single antichain suffices in place
of a code for all moving items. It gives an actual item direction. -/

namespace Erdos1183.Terminal
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] [PartialOrder α]
variable {wt : α → ℕ} {H Y : Finset α}
variable {S : Finset ℕ} {a d s r K M C A Q h D p : ℕ}

def SparseAnti (wt : α → ℕ) (p D : ℕ) :=
  ∀ Y, Anti Y → Y.card ≤ p → (sums (binary wt) Y).card ≤ 2^D

def bases (S : Finset ℕ) (d s : ℕ) := S.filter fun z => row z d s ⊆ S

@[simp] theorem mem_bases {z : ℕ} : z ∈ bases S d s ↔ row z d s ⊆ S := by
  rw [bases,mem_filter]
  exact ⟨fun h => h.2,fun hr => ⟨hr (mem_row.mpr ⟨0,Nat.zero_le _,by simp⟩),hr⟩⟩

theorem expose_shift (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hf : Flat wt d H) (hh : s ≤ H.card) (ha : Anti Y) (hp : Apart H Y) :
    ∃ b, ∀ z ∈ sums (binary wt) Y, b+z ∈ bases S d s := by
  have ht : ∀ I, IsIdeal I → weight wt I ∈ idealWeights wt :=
    fun I hi => mem_idealWeights.mpr ⟨I,hi,rfl⟩
  obtain ⟨b,hb⟩ := expose_rows ht hf hh ha hp
  refine ⟨a+b,?_⟩
  intro z hz
  obtain ⟨X,hx,rfl⟩ := binary_sums.mp hz
  rw [mem_bases,add_assoc]
  refine row_shift (b:=a) ?_ (hb _ (mem_starts.mpr ⟨X,hx,rfl⟩))
  intro w hw
  obtain ⟨I,hi,rfl⟩ := mem_idealWeights.mp hw
  exact hs _ hi

theorem SparseAnti.bound (he : SparseAnti wt (p+1) D)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (ht : Strip S (bases S d s) d s r K M C A)
    (hk : 0 < K) (hM : 0 < M) (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q)
    (hh : Q*Q*r ≤ M*h) (hp : (D+1)*(M*K) ≤ p+1) :
    AntichainBound wt d Q h s p := by
  intro H hf hh' Y hy ha hyh
  by_contra! hge
  obtain ⟨X,hx,hsize⟩ := exists_subset_card_eq (show p+1 ≤ Y.card from hge)
  have ha' := ha.sub hx
  obtain ⟨b,hb⟩ := expose_shift hs hf hh' ha' (hyh.sub (Subset.refl _) hx)
  obtain ⟨x,hm,_,hr⟩ := (binary_shifts wt X).ap (Nat.mul_pos hM hk)
    (hp.trans hsize.ge) (he X ha' hsize.le)
  exact (mem_incompatible.mp (hy (hx hm))) (ht.compatible hM hQ hh (row_shift hb hr))

end Erdos1183.Terminal
