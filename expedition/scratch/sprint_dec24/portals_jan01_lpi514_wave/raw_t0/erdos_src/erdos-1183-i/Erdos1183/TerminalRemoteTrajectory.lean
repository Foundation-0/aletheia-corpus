import Erdos1183.TerminalTruncated
import Erdos1183.TerminalFibreInput

/-! The same high-coordinate trajectories work above an arbitrary
step. The finite physical palette needs only one extra low term
at the truncation place. -/

namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction
open Erdos1183.Digits

variable {S : Finset ℕ} {k N M D m B n : ℕ}
variable {I J : Type*} [Fintype I] [Fintype J]
variable {β : Type*} {F : ℤ → β} {d : ℤ} {ref : Fin k → ℤ}

namespace Family.Cut
variable {H : Family J I M N} (Z : H.Cut F B) {A : Match S k M}

include Z in
theorem occurs (j : J) {x : ℕ} {t : ℤ}
    (hc : OnReference F M A.d A.ref (x+t*A.d)) :
    seen (H.F j).b (H.F j).L (H.F j).B (H.D j:ℤ) (fun x : ℕ => (x:ℤ)) (fun _ => A.d) x t ∈
      A.menu (H.F j) (H.D j) := by
  obtain ⟨i,y,hy,hy',he⟩ := hc
  exact mem_image.mpr ⟨(i,y),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hy,hy'⟩⟩,
    (Z.readout _ _ he j).symm⟩

def high (h : ThreeMatches S F M A.d A.ref)
    (he : ∀ x ∈ S, F (A.here x) = F (A.there x)) (j : J) :
    Match.Readable (H.D j) A (H.F j) where
  iso := (Z.flanks j).isolate A (radix_pos (H.F j).tame.prime)
      (fun x hx => Z.unchanged _ _ (he x hx) j)
  hit := fun x hx => Z.readout _ _ (he x hx) j
  triple := by
    intro x hx
    obtain ⟨a,u,v,ha,hu,hv,hm,h1,h2,h3⟩ := h x hx
    exact ⟨a,u,v,ha,hu,hv,hm,Z.occurs (A := A) j h1,Z.occurs (A := A) j h2,
      Z.occurs (A := A) j h3⟩

include Z in
theorem palette (h : ThreeMatches S F M A.d A.ref)
    (he : ∀ x ∈ S, F (A.here x) = F (A.there x))
    (hm : 0 < M) (hn : S.Nonempty) (P : Correction S (k+1) N)
    (hc : Preserves S (P.apply A.code))
    (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n) (hb : n ≤ B) :
    ∃ (V : ℕ → H.Vector → ℤ) (E : Finset ℤ), Palette S (P.apply A.code) V E ∧
      E.card ≤ H.remoteCount k ∧ ∀ z ∈ E, z.natAbs ≤ H.height n := by
  obtain ⟨x₀,hx⟩ := hn
  let z := (x₀:ℤ)/B
  let T := Z.high h he
  let g₀ := A.low H.D₀ H.r₀ B z
  have ht := P.lower_count (H.lowPlace B) (g₀ := g₀) (r := H.lowRadix)
    (Z.low_bound x₀ (fun x hx' => (hw x hx' x₀ hx).trans hb) A)
  rw [H.remoteLow_eq] at ht
  obtain ⟨E,hs,h1,h2⟩ := combine_palette (c := A.code) (P := P)
    (D := H.D) (radix := H.r) (m := H.dim) (g := fun j => A.changeAt (H.D j) (H.r j))
    (A := fun j => (T j).vec P) (E := fun j => (T j).dots P)
    (u := fun j => Match.supportCost M N k (H.dim j))
    (v := fun j => Match.peak N (H.dim j) (H.F j).L)
    (A.bounded hm) hc (fun j => (T j).result P hc)
    (P.physical (a := A.reduced B z) (D₀ := H.lowPlace B) (g₀ := g₀) (Z.split he z)) ht hw
    (fun j => (T j).card P ⟨x₀,hx⟩ hc) (fun j => (T j).height P)
  exact ⟨_,E,hs,h1,h2⟩

end Family.Cut

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    {l bits step off : ℕ} {wt : α → ℕ}

theorem Family.Cut.bound {H : Family J I M (projectionCost (k+1) M)}
    (Z : H.Cut F B) (h : ThreeMatches S F M d ref)
    (hm : 0 < M) (hc : n ≤ B)
    (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n)
    (hl : H.height n ≤ 2^l)
    (hb : PaletteBits (k+1) (Fintype.card H.Vector) (H.remoteCount k) l bits)
    (hs : ∀ U, IsIdeal U → off+weight wt U ∈ S)
    (hp : ∀ x, 0 < wt x) (hcap : ∀ e, 0 < e → RowBound S e step) :
    WidthLE α (bundleSize (Fintype.card H.Vector) bits (step+1)) ∧
      ∀ t, (rankFamily wt t).card ≤ 2^(bits * bundleSize (Fintype.card H.Vector) bits (step+1)) := by
  have hn : S.Nonempty := ⟨_,hs ∅ (by intro x y _ hy; simp at hy)⟩
  obtain ⟨A,rfl,rfl,he⟩ := h.select hn
  obtain ⟨P,hv⟩ := projection_exists (c := A.code) hn (A.bounded hm)
  obtain ⟨V,E,hp',h1,h2⟩ := Z.palette h he hm hn P hv hw hc
  exact hp'.trajectory h1 (fun z hz => (h2 z hz).trans hl) hb hs hp hcap

end
end Erdos1183.Trajectory
