import Erdos1183.ReferenceMenu
import Erdos1183.TerminalPalette
import Erdos1183.TerminalTrajectory

/-! The trajectory argument from actual high- and low-digit comparisons
to a common palette controlling all translated ideal ranks. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction

variable {S : Finset ℕ} {k N M D m : ℕ} {p : Fin m → ℕ} {b : Choice p} {q L B C : ℤ}

variable {I J : Type*} [Fintype I] [Fintype J]


structure Family (J I : Type*) (M N : ℕ) where
  dim : J → ℕ
  F : ∀ j, High M N (dim j)
  D : J → ℕ
  D₀ : I → ℕ
  r₀ : I → ℕ
  pos : ∀ i, 0 < r₀ i

namespace Family
variable (H : Family J I M N)

def r (j : J) := radix (H.F j).p
abbrev Vector := Σ j, Fin (H.dim j)

def low := ∏ i, (2*N*H.r₀ i+1)

def count (k : ℕ) := paletteCount N M H.low (Fintype.card J)
  (∏ j, Match.supportCost M N k (H.dim j))

def height (n : ℕ) := paletteHeight N M n
  (∑ j, Match.peak N (H.dim j) (H.F j).L)

structure Seen (A : Match S k M) where
  high : ∀ j, Match.Readable (H.D j) A (H.F j)
  split : ∀ x ∈ S, A.here x-A.there x =
      (∑ j, (H.D j:ℤ)*A.changeAt (H.D j) (H.r j) x) +
        (∑ i, (H.D₀ i:ℤ)*A.changeAt (H.D₀ i) (H.r₀ i) x)

variable {A : Match S k M} {n : ℕ}

theorem Seen.palette {H : Family J I M N} (T : H.Seen A)
    (hm : 0 < M) (hn : S.Nonempty) (P : Correction S (k+1) N)
    (hc : Preserves S (P.apply A.code))
    (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n) :
    ∃ (V : ℕ → H.Vector → ℤ) (E : Finset ℤ), Palette S (P.apply A.code) V E ∧
      E.card ≤ H.count k ∧ ∀ z ∈ E, z.natAbs ≤ H.height n := by
  let U := fun i => A.changeAt (H.D₀ i) (H.r₀ i)
  have ht := P.lower_count H.D₀ (g₀ := U) (r := H.r₀)
    (fun i x _ => A.change_bound (H.pos i) _ x)
  obtain ⟨E,hs,h1,h2⟩ := combine_palette (c := A.code) (P := P)
    (D := H.D) (radix := H.r) (m := H.dim) (g := fun j => A.changeAt (H.D j) (H.r j))
    (A := fun j => (T.high j).vec P) (E := fun j => (T.high j).dots P)
    (u := fun j => Match.supportCost M N k (H.dim j))
    (v := fun j => Match.peak N (H.dim j) (H.F j).L)
    (A.bounded hm) hc (fun j => (T.high j).result P hc)
    (A.physical_split P H.D H.r H.D₀ H.r₀ T.split) ht hw
    (fun j => (T.high j).card P hn hc) (fun j => (T.high j).height P)
  exact ⟨_,E,hs,h1,h2⟩


variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    {l bits step off : ℕ} {wt : α → ℕ}

theorem Seen.trajectory {H : Family J I M (projectionCost (k+1) M)} (T : H.Seen A)
    (hm : 0 < M)
    (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n)
    (hl : H.height n ≤ 2^l) (hb : PaletteBits (k+1) (Fintype.card H.Vector) (H.count k) l bits)
    (hs : ∀ U, IsIdeal U → off+weight wt U ∈ S)
    (hp : ∀ x, 0 < wt x) (hcap : ∀ e, 0 < e → RowBound S e step) :
    WidthLE α (bundleSize (Fintype.card H.Vector) bits (step+1)) ∧
      ∀ t, (rankFamily wt t).card ≤ 2^(bits * bundleSize (Fintype.card H.Vector) bits (step+1)) := by
  have hn : S.Nonempty := ⟨_,hs ∅ (by intro x y _ hy; simp at hy)⟩
  obtain ⟨P,hc⟩ := projection_exists (c := A.code) hn (A.bounded hm)
  obtain ⟨V,E,he,h1,h2⟩ := T.palette hm hn P hc hw
  exact he.trajectory h1 (fun z hz => (h2 z hz).trans hl) hb hs hp hcap

end Family
end
end Erdos1183.Trajectory
