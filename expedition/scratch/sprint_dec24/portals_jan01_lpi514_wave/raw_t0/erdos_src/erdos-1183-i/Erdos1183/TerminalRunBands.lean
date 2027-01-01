import Erdos1183.TerminalRunFrame
import Erdos1183.TerminalLowTime
import Mathlib.Data.Nat.Log

/-! Cover all omitted high ideals by dyadic clock bins. A larger
scale meeting a bin provides a second row on its same heavy block. -/

namespace Erdos1183.Terminal.Run

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {J : Tree.Extension α} {C : Finset Tree.Tile}
variable {h H M L i j s t u v a b : ℕ} {E : Finset (Finset α)}

def Present (wt : α → ℕ) (h t i : ℕ) : Prop :=
  ∃ d, 2^i ≤ d ∧ d < 2*(2^i) ∧ ∃ G ⊆ zone α t t, Flat wt d G ∧ h ≤ G.card

theorem Piece.present (P : Piece J wt C H M (2^i) h E u v) (hu : u ≤ t) (hv : t ≤ v) :
    Present wt h t i := by
  obtain ⟨d,hl,hu',G,hg,hfl,hc⟩ := P.flat
  exact ⟨_,hl,hu',_,hg.trans (body_sub hu hv),hfl,hc⟩

theorem Piece.larger (P : Piece J wt C H M (2^i) h E u v) (hu : u ≤ t) (hv : t ≤ v)
    (hj : Present wt h t j) (hij : i ≤ j) :
    ∃ d, 2^j ≤ d ∧ d < 2*(2^j) ∧ ∃ G ⊆ body α u v, Flat wt d G ∧ h ≤ G.card := by
  obtain ⟨d,hl,hu',G,hg,hfl,hc⟩ := hj
  have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hij
  refine ⟨d,hl,hu',G,?_,hfl,hc⟩
  intro x hx
  obtain ⟨h1,h2⟩ := mem_zone.mp (hg hx)
  exact P.stable.heavy (mem_zone.mpr ⟨h1.trans hv,hu.trans h2⟩)
    (by rw [hfl.equal _ hx]; exact P.scale.trans_le (hle.trans hl))

theorem band_log {d : ℕ} (hd : 0 < d) : 2^Nat.log 2 d ≤ d ∧ d < 2*(2^Nat.log 2 d) :=
  ⟨Nat.pow_log_le_self 2 hd.ne',by rw [← Nat.pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩

structure Cuts where
  bands : Finset ℕ
  H : ℕ → ℕ
  M : ℕ → ℕ
  gap : ℕ
  tiny : ∀ i ∈ bands, H i < 2^i
  order : ∀ i ∈ bands, H i < M i

namespace Cuts

variable {R : Cuts} {x : α} {p : ℕ × ℕ}

def size (R : Cuts) (n i : ℕ) := 3*(n/(R.H i+1))+1
def bins (R : Cuts) (n : ℕ) :=
  R.bands.biUnion fun i => (range (R.size n i)).image fun s => (i,s)

@[simp] theorem mem_bins {n : ℕ} :
    p ∈ R.bins n ↔ p.1 ∈ R.bands ∧ p.2 < R.size n p.1 := by
  rcases p with ⟨i,s⟩
  simp [bins]

noncomputable def targets (R : Cuts) (J : Tree.Extension α) (wt : α → ℕ) (C : Finset Tree.Tile)
    (h : ℕ) (p : ℕ × ℕ) :=
  family J wt C (R.H p.1) (R.M p.1) (2^p.1) h p.2

def Includes (R : Cuts) (wt : α → ℕ) (C : Finset Tree.Tile) (h : ℕ) : Prop :=
  ∀ I ∈ Tree.outside α C, ∀ d, 0 < d → Rich wt d h I → Nat.log 2 d ∈ R.bands

theorem Includes.cover (hr : R.Includes wt C h) (J : Tree.Extension α) :
    Tree.highOutside (HighFamily wt h) C ⊆
      (R.bins (weight wt univ)).biUnion (R.targets J wt C h) := by
  intro I hi
  obtain ⟨hi,d,hd,hp⟩ := mem_filter.mp hi
  let i := Nat.log 2 d
  have hb : i ∈ R.bands := hr I hi d hd hp
  let s := index J wt (R.H i) (R.M i) I.card
  have hs : s < R.size (weight wt univ) i :=
    Nat.lt_succ_of_le (index_bound J wt (R.order _ hb) _)
  exact mem_biUnion.mpr ⟨(i,s),mem_bins.mpr ⟨hb,hs⟩,mem_filter.mpr
    ⟨hi,⟨d,(band_log hd).1,(band_log hd).2,hp⟩,rfl⟩⟩

theorem piece (hp : p ∈ R.bins (weight wt univ)) (hh : 0 < h)
    (hne : (R.targets J wt C h p).Nonempty) :
    ∃ u v, Piece J wt C (R.H p.1) (R.M p.1) (2^p.1) h (R.targets J wt C h p) u v :=
  family_piece (R.tiny _ (mem_bins.mp hp).1) hh hne

def larger (R : Cuts) (wt : α → ℕ) (h i u v : ℕ) : Prop :=
  ∃ t, u ≤ t ∧ t ≤ v ∧ ∃ j ∈ R.bands, i+R.gap < j ∧ Present wt h t j

noncomputable def charged (R : Cuts) (J : Tree.Extension α) (wt : α → ℕ)
    (C : Finset Tree.Tile) (h : ℕ) (p : ℕ × ℕ) :=
  univ.filter fun x => Tree.missed C (J.entry x) ∧
    index J wt (R.H p.1) (R.M p.1) (J.entry x) = p.2 ∧ Present wt h (J.entry x) p.1 ∧
    ∀ j ∈ R.bands, Present wt h (J.entry x) j → j ≤ p.1+R.gap

theorem charges (P : Piece J wt C (R.H p.1) (R.M p.1) (2^p.1) h (R.targets J wt C h p) u v)
    (hb : Blocked α C h) (hn : ¬R.larger wt h p.1 u v) :
    light J u v ⊆ R.charged J wt C h p := by
  obtain ⟨I,hi,rfl⟩ := P.lower
  have he : index J wt (R.H p.1) (R.M p.1) I.card = p.2 := (mem_filter.mp hi).2.2
  intro x hx
  obtain ⟨h1,h2⟩ := light_entry P.stable.bound hx
  refine mem_filter.mpr ⟨mem_univ _,P.missed_all hb h1.le h2,
    (P.constant_index h1.le h2).trans he,P.present h1.le h2,?_⟩
  exact fun j hj h => le_of_not_gt fun hlt => hn ⟨_,h1.le,h2,j,hj,hlt,h⟩

end Cuts
end Erdos1183.Terminal.Run
