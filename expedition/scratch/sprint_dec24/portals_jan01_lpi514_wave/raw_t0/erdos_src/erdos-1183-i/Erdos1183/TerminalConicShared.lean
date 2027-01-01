import Erdos1183.TerminalConicThree
import Erdos1183.TerminalConicSeparate

/-! A common letter on three distinct physical rows gives three
different sites. Apply the bounded lattice argument to one chosen
representative on each row for each such letter. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {G : Sheet} {p q r : Point} {I : Finset γ} {u v w : γ → ℤ} {x y z : ℤ}

structure Visible (G : Sheet) (key : ℤ → γ) (s : ℕ) (I : Finset γ) (x : ℤ)
    (u : γ → ℤ) : Prop where
  bounded : ∀ i ∈ I, Bounded s (x,u i)
  reads : ∀ i ∈ I, key (G.site (x,u i)) = i

theorem Visible.times (h : Visible G key s I x u) : Times I u s := by
  refine ⟨?_,fun i hi => (h.bounded i hi).2⟩
  intro i hi j hj he
  rw [← h.reads i hi,he,h.reads j hj]

theorem Visible.matches (h : Visible G key s I x u) (h' : Visible G key s I y v)
    (i : γ) (hi : i ∈ I) : G.Match s key ((x,u i),(y,v i)) :=
  ⟨h.bounded i hi,h'.bounded i hi,(h.reads i hi).trans (h'.reads i hi).symm⟩

theorem Visible.fits (hu : Visible G key s I x u) (hv : Visible G key s I y v)
    (hw : Visible G key s I z w) {Q : Form} (hh : ConstantOn (G.Match s key) Q) :
    Fits Q I x y z u v w :=
  fun i hi => ⟨hh _ (hu.matches hv i hi),hh _ (hu.matches hw i hi)⟩

theorem Visible.edge (hu : Visible G key s I x u) (hv : Visible G key s I y v)
    (hw : Visible G key s I z w)
    (H : Broad s N M) (U : Frame ι M key) (h : Hit G key s p q r)
    (hne : ∀ i ∈ I, G.site (x,u i) ≠ G.site (y,v i)) :
    Edge I x y z u v w := by
  intro i hi
  obtain ⟨Q,hq,he⟩ := h.edge H U (hu.matches hv i hi) (hne i hi)
  exact ⟨Q,hu.fits hv hw hq,he⟩

theorem shared (H : Broad s N M) (U : Frame ι M key) (hk : 0 < k)
    (hu : Visible G key s I x u) (hv : Visible G key s I y v) (hw : Visible G key s I z w)
    (hx : x < y) (hy : y < z)
    (hne : ∀ i ∈ I, G.site (x,u i) ≠ G.site (y,v i))
    (hne' : ∀ i ∈ I, G.site (x,u i) ≠ G.site (z,w i))
    (hne'' : ∀ i ∈ I, G.site (y,v i) ≠ G.site (z,w i)) :
    I.card ≤ 4*budgetArc s k := by
  rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  have h : Hit G key s (x,u i) (y,v i) (z,w i) :=
    ⟨hu.matches hv _ hi,hu.matches hw _ hi,hne i hi,hx,hy⟩
  obtain ⟨Q,hq,hn⟩ := h.axis H U
  exact three hn hk hx.ne (hx.trans hy).ne hy.ne hu.times hv.times hw.times (hu.fits hv hw hq)
    (hu.edge hv hw H U h hne) (hu.edge hw hv H U h hne') (hv.edge hw hu H U h hne'')

end Erdos1183.Terminal.Conic
