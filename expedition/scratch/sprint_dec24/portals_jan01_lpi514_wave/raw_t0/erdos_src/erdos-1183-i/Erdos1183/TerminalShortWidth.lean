import Erdos1183.TerminalConicTest
import Erdos1183.TerminalMainSites

/-! A row of successful horizontal starts cannot span less than
one vertical gap. Thus the same grid test bounds the width of
all horizontal blocks directly. -/

namespace Erdos1183.Terminal
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N K M : ℕ} {L : ℤ} {key : ℤ → γ}
variable {a x p D : ℕ} {S : Finset ℕ} {v : RunRow}

theorem Conic.GridThin.separate (h : Conic.GridThin key S v.step s K)
    (H : Conic.Broad s N L) (U : Frame ι L key)
    (hs : 2^32*(K+1)^9 ≤ s) (hl : s ≤ v.gaps) (hm : M < v.step)
    (hx : 0 < x) (hr : Erdos1183.Terminal.row a x K ⊆ verticalPositions S M v) : False := by
  have hd := (Nat.zero_le _).trans_lt hm
  have hb : ∀ b e, b ≤ max K 1 → b*e = v.step → RowBound S e S.card := by
    intro b e _ he y z hz
    have hp : 0 < e := Nat.pos_of_ne_zero (by intro h0;rw [h0,mul_zero] at he;omega)
    have hc := card_le_card hz
    rw [row_card hp] at hc
    exact (Nat.le_succ _).trans hc
  have ht : 0 < s := lt_of_lt_of_le (by positivity) hs
  have ha : S.card < (s-s/2)*(S.card+1) :=
    Nat.lt_succ_of_le le_rfl |>.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  have hc : Erdos1183.Terminal.row a x K ⊆ bases S v.step s := by
    intro y hy
    exact mem_bases.mpr ((row_sub hl).trans (verticalPositions_mem.mp (hr hy)).2.2)
  obtain ⟨j,hj,hj',hv,_⟩ := (h.strip H U hs hd hb ha).overlap hc
  have hh := Nat.le_of_dvd (Nat.mul_pos hj hx) hv
  have h₁ := (verticalPositions_mem.mp (hr row_first)).1
  have h₂ := (verticalPositions_mem.mp (hr row_last)).2.1
  have := hh.trans (Nat.mul_le_mul_right x hj')
  omega

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {Y : Finset α}

omit [Fintype α] in
theorem SparseAnti.induced (he : SparseAnti wt p D) (Y : Finset α) :
    SparseAnti (inducedWeight wt Y) p D := by
  intro X ha hx
  have ha' : Anti (Tree.extend X) := by
    intro a b ha' hb' hab
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb'
    exact congrArg Subtype.val (ha hu hv hab)
  have hw : (Tree.extend X).card ≤ p := by rw [extend_card];exact hx
  refine le_trans (card_le_card ?_) (he _ ha' hw)
  intro z hz
  obtain ⟨V,hV,rfl⟩ := binary_sums.mp hz
  exact binary_sums.mpr ⟨_,Tree.extend_mono hV,Tree.extend_weight wt V⟩

theorem SparseAnti.width (he : SparseAnti wt (p+1) D)
    (hm : (D+1)*K ≤ p+1) (hk : 0 < K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hc : ∀ b x, 0 < x → row b x K ⊆ S → False) : WidthLE α p := by
  intro X ha
  by_contra! hn
  obtain ⟨V,hv,hsize⟩ := exists_subset_card_eq (show p+1 ≤ X.card from hn)
  have hh := ha.sub hv
  obtain ⟨x,_,_,hr⟩ := (binary_shifts wt V).ap hk (hm.trans hsize.ge) (he V hh hsize.le)
  exact hc _ _ (hw x) (row_shift (hh.expose hs) hr)

theorem AllStarts.narrow (ht : AllStarts S wt Y v)
    (he : SparseAnti (inducedWeight wt Y) (p+1) D)
    (hm : (D+1)*K ≤ p+1) (hk : 0 < K) (hw : ∀ x, 0 < wt x)
    (h : Conic.GridThin key S v.step s K)
    (H : Conic.Broad s N L) (U : Frame ι L key)
    (hs : 2^32*(K+1)^9 ≤ s) (hl : s ≤ v.gaps) (ha : weight wt Y < v.step) :
    WidthLE ↥Y p := by
  refine he.width hm hk (fun x => hw x.val) (a:=v.base)
    (S:=verticalPositions S (weight wt Y) v) ?_ ?_
  · intro I hi
    have hu := ht.positions _ (Tree.extend_ideal hi)
    rwa [Tree.extend_weight] at hu
  · exact fun _ _ hx hr => h.separate H U hs hl ha hx hr

end Erdos1183.Terminal
