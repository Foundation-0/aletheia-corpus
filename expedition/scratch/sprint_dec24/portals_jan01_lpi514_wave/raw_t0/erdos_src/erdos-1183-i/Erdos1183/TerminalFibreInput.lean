import Erdos1183.TerminalFibre
import Erdos1183.ThreeMatches

/-! On each enlarged sparse translate it suffices to find a common
list of reference trajectories meeting every vertical at three
positions, together with the horizontal progression cap. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset Trajectory
open scoped Classical

variable {α β J I : Type*} [DecidableEq α] [Fintype α] [Fintype J] [Fintype I]
variable {D : Neighbourhood} {F : ℤ → β} {S : Finset ℕ}
variable {q i k M n l bits step : ℕ} {d : ℤ}
variable {H : Family J I M (projectionCost (k+1) M)}

noncomputable def patch (D : Neighbourhood) (S : Finset ℕ) (q i y : ℕ) : Finset ℕ :=
  S.filter fun x : ℕ => D.Near q i ((x : ℤ)-y)

def Hits (D : Neighbourhood) (S : Finset ℕ) (q i : ℕ) (F : ℤ → β)
    (M : ℕ) (d : ℤ) (k step : ℕ) : Prop :=
  ∀ y ∈ S, (∃ ref : Fin k → ℤ, ThreeMatches (D.patch S q i y) F M d ref) ∧
    ∀ e, 0 < e → RowBound (D.patch S q i y) e step

theorem Hits.input (h : D.Hits S q i F M d k step) (Z : H.Covers F)
    (hm : 0 < M) (hw : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n)
    (hl : H.height n ≤ 2^l)
    (hb : PaletteBits (k+1) (Fintype.card H.Vector) (H.count k) l bits) :
    D.FibreInput S q i (2^(bits * bundleSize (Fintype.card H.Vector) bits (step+1))) α := by
  intro E T hT y hy hnear u b hpos hu z
  obtain ⟨⟨ref,hmatch⟩,hcap⟩ := h y hy
  have ht : ∀ U, IsIdeal U → b+weight u U ∈ D.patch S q i y := by
    intro U hi
    have hx := hu U hi
    exact mem_filter.mpr ⟨hT hx,hnear _ hx⟩
  have hw' : ∀ x ∈ D.patch S q i y, ∀ z ∈ D.patch S q i y, ((x:ℤ)-z).natAbs ≤ n :=
    fun x hx z hz => hw x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
  exact (Z.bound hmatch hm hw' hl hb ht hpos hcap).2 z

end Erdos1183.Terminal.Neighbourhood
