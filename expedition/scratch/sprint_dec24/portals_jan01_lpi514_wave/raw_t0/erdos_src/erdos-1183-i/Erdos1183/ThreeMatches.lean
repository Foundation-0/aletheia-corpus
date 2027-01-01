import Erdos1183.Flanks

/-! Three points in a common set of reference trajectories. Reference
indices and times can all be chosen independently. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction

variable {S : Finset ℕ} {k N M D m : ℕ} {p : Fin m → ℕ} {b : Choice p} {q L B C : ℤ}

variable {I J : Type*} [Fintype I] [Fintype J]

open Erdos1183.Digits

variable {β : Type*} {F : ℤ → β} {d : ℤ} {ref : Fin k → ℤ}


def OnReference (F : ℤ → β) (M : ℕ) (d : ℤ) (ref : Fin k → ℤ) (z : ℤ) :=
  ∃ i, ∃ t : ℤ, 0 ≤ t ∧ t ≤ M ∧ F z = F (ref i+t*d)

def ThreeMatches (S : Finset ℕ) (F : ℤ → β) (M : ℕ) (d : ℤ) (ref : Fin k → ℤ) :=
  ∀ x ∈ S, ∃ a u v : ℤ, 0 ≤ a ∧ a < u ∧ u < v ∧ v ≤ M ∧
    OnReference F M d ref (x+a*d) ∧ OnReference F M d ref (x+u*d) ∧
    OnReference F M d ref (x+v*d)

theorem ThreeMatches.select (h : ThreeMatches S F M d ref) (hn : S.Nonempty) :
    ∃ A : Match S k M, A.d = d ∧ A.ref = ref ∧ ∀ x ∈ S, F (A.here x) = F (A.there x) := by
  have hw (x : ℕ) (hx : x ∈ S) : ∃ a i u, 0 ≤ a ∧ a ≤ (M:ℤ) ∧
      0 ≤ u ∧ u ≤ (M:ℤ) ∧ F (x+a*d) = F (ref i+u*d) := by
    obtain ⟨a,u,v,ha,hu,hv,hl,⟨i,t,ht,ht',he⟩,_⟩ := h x hx
    exact ⟨a,i,t,ha,by omega,ht,ht',he⟩
  have : Nonempty (Fin k) := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨_,i,_⟩ := hw x hx
    exact ⟨i⟩
  choose! t i u ht hu hv hw he using hw
  exact ⟨⟨d,ref,i,t,u,fun x hx => ⟨ht x hx,hu x hx⟩,
    fun x hx => ⟨hv x hx,hw x hx⟩⟩,rfl,rfl,he⟩

namespace Family.Covers
variable {H : Family J I M N} (Z : H.Covers F) {A : Match S k M}

include Z in
theorem occurs (j : J) {x : ℕ} {t : ℤ}
    (hc : OnReference F M A.d A.ref (x+t*A.d)) :
    seen (H.F j).b (H.F j).L (H.F j).B (H.D j:ℤ) (fun x : ℕ => (x:ℤ)) (fun _ => A.d) x t ∈
      A.menu (H.F j) (H.D j) := by
  obtain ⟨i,y,hy,hy',he⟩ := hc
  exact mem_image.mpr ⟨(i,y),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hy,hy'⟩⟩,
    (Z.readout _ _ he j).symm⟩

def support (h : ThreeMatches S F M A.d A.ref)
    (he : ∀ x ∈ S, F (A.here x) = F (A.there x)) : H.Seen A where
  high j := {
    iso := (Z.flanks j).isolate A (radix_pos (H.F j).tame.prime)
      (fun x hx => Z.unchanged _ _ (he x hx) j)
    hit := fun x hx => Z.readout _ _ (he x hx) j
    triple := by
      intro x hx
      obtain ⟨a,u,v,ha,hu,hv,hm,h1,h2,h3⟩ := h x hx
      exact ⟨a,u,v,ha,hu,hv,hm,Z.occurs (A := A) j h1,Z.occurs (A := A) j h2,
        Z.occurs (A := A) j h3⟩ }
  split x hx := H.rest_change (Z.remainder _ _ (he x hx))

end Family.Covers
variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    {l bits step off : ℕ} {wt : α → ℕ}

theorem Family.Covers.bound {H : Family J I M (projectionCost (k+1) M)}
    (Z : H.Covers F) (h : ThreeMatches S F M d ref) {n : ℕ}
    (hm : 0 < M)
    (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n)
    (hl : H.height n ≤ 2^l) (hb : PaletteBits (k+1) (Fintype.card H.Vector) (H.count k) l bits)
    (hs : ∀ U, IsIdeal U → off+weight wt U ∈ S)
    (hp : ∀ x, 0 < wt x) (hcap : ∀ e, 0 < e → RowBound S e step) :
    WidthLE α (bundleSize (Fintype.card H.Vector) bits (step+1)) ∧
      ∀ t, (rankFamily wt t).card ≤ 2^(bits * bundleSize (Fintype.card H.Vector) bits (step+1)) := by
  have hn : S.Nonempty := ⟨_,hs ∅ (by intro x y _ hy; simp at hy)⟩
  obtain ⟨A,rfl,rfl,he⟩ := h.select hn
  exact (Z.support h he).trajectory hm hw hl hb hs hp hcap

end
end Erdos1183.Trajectory
