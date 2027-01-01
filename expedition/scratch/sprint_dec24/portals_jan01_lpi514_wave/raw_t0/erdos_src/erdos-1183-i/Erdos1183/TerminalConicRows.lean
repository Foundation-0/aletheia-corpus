import Erdos1183.TerminalConicShared
import Erdos1183.TerminalOverlap
import Erdos1183.TerminalStrip

/-! The three-row intersection test on arbitrary horizontal and
vertical steps. No diameter restriction is placed on the grid. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a x d r i j l : ℕ} {I : Finset γ}

def grid (a x d : ℕ) : Sheet := ⟨a,x,d⟩
def column (a x d r i : ℕ) : Finset ℕ := Erdos1183.Terminal.row (a+i*x) d r
noncomputable def symbols (key : ℤ → γ) (a x d r i : ℕ) :=
  (column a x d r i).image fun y : ℕ => key y

theorem grid_site {i t : ℕ} :
    (grid a x d).site (i,t) = ((a+i*x+t*d:ℕ):ℤ) := by
  simp [Sheet.site,Sheet.slope,dot,grid]
  ring

theorem visible_symbol (hi : i ≤ s) (hr : r ≤ s) (hs : I ⊆ symbols key a x d r i) :
    ∃ u, Visible (grid a x d) key s I i u ∧ ∀ z ∈ I,
      ∃ y ∈ column a x d r i, (grid a x d).site (i,u z) = (y:ℤ) := by
  have hx : ∀ z ∈ I, ∃ t ≤ r, key ((a+i*x+t*d:ℕ):ℤ) = z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hs hz)
    obtain ⟨t,ht,rfl⟩ := mem_row.mp hw
    exact ⟨t,ht,rfl⟩
  choose! f hf hg using hx
  refine ⟨fun z => (f z:ℤ),⟨?_,?_⟩,?_⟩
  · intro z hz
    simp only [Bounded,abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨by exact_mod_cast hi,by exact_mod_cast (hf _ hz).trans hr⟩
  · intro z hz
    rw [grid_site]
    exact hg _ hz
  · intro z hz
    exact ⟨_,mem_row.mpr ⟨_,hf _ hz,rfl⟩,grid_site⟩

theorem sites_ne {u v : γ → ℤ} (hd : Disjoint (column a x d r i) (column a x d r j))
    (hu : ∀ z ∈ I, ∃ y ∈ column a x d r i, (grid a x d).site (i,u z) = (y:ℤ))
    (hv : ∀ z ∈ I, ∃ y ∈ column a x d r j, (grid a x d).site (j,v z) = (y:ℤ)) :
    ∀ z ∈ I, (grid a x d).site (i,u z) ≠ (grid a x d).site (j,v z) := by
  intro z hz he
  obtain ⟨y,hy,hy'⟩ := hu z hz
  obtain ⟨t,ht,ht'⟩ := hv z hz
  have ht : y = t := by exact_mod_cast hy'.symm.trans (he.trans ht')
  exact disjoint_left.mp hd hy (by subst t; assumption)

theorem triples (H : Broad s N M) (U : Frame ι M key) (hk : 0 < k)
    (hij : i < j) (hjl : j < l) (hl : l ≤ s) (hr : r ≤ s)
    (h₁ : Disjoint (column a x d r i) (column a x d r j))
    (h₂ : Disjoint (column a x d r i) (column a x d r l))
    (h₃ : Disjoint (column a x d r j) (column a x d r l)) :
    (symbols key a x d r i ∩ symbols key a x d r j ∩ symbols key a x d r l).card ≤
      4*budgetArc s k := by
  let I := symbols key a x d r i ∩ symbols key a x d r j ∩ symbols key a x d r l
  have ha : I ⊆ symbols key a x d r i := inter_subset_left.trans inter_subset_left
  have hb : I ⊆ symbols key a x d r j := inter_subset_left.trans inter_subset_right
  have hc : I ⊆ symbols key a x d r l := inter_subset_right
  obtain ⟨u,hu,hu'⟩ := visible_symbol ((hij.trans hjl).le.trans hl) hr ha
  obtain ⟨v,hv,hv'⟩ := visible_symbol (hjl.le.trans hl) hr hb
  obtain ⟨w,hw,hw'⟩ := visible_symbol hl hr hc
  exact shared H U hk hu hv hw (by exact_mod_cast hij) (by exact_mod_cast hjl)
    (sites_ne h₁ hu' hv') (sites_ne h₂ hu' hw') (sites_ne h₃ hv' hw')

end Erdos1183.Terminal.Conic
