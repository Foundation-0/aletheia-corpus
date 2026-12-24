import Conjectures.Asides.Xkcd2529Rich
import Conjectures.Asides.Xkcd2529Variables

/-! # A shear makes every candidate line a graph -/

namespace MarbleWalk.Drawing
open Finset MarbleWalk.Polynomial
open scoped Classical
noncomputable section

def shear (n : ℕ) (p : Point) : Pt := (p.1 + (2*(n:ℝ)+1)*p.2,p.2)

variable {n : ℕ} {p q : Point}

theorem injective (n : ℕ) : Function.Injective (shear n) := by
  intro p q he
  obtain ⟨a,b⟩ := Prod.ext_iff.mp he
  simp only [shear] at a b
  rw [b] at a
  exact Prod.ext (Int.cast_inj.mp (add_right_cancel a)) (Int.cast_inj.mp b)

private theorem separate (hp : p ∈ vertices n) (hq : q ∈ vertices n)
    (h : p.2 < q.2) : (shear n p).1 < (shear n q).1 := by
  have p₁ := mem_vertices.mp hp
  have q₁ := mem_vertices.mp hq
  unfold taxicab at p₁ q₁
  have p₂ : p.1 ≤ (n:ℤ) := by omega
  have q₂ : -(n:ℤ) ≤ q.1 := by omega
  have h₁ : p.2 + 1 ≤ q.2 := by omega
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*(n:ℤ)+1 by omega)
  show (p.1:ℝ) + (2*n+1)*p.2 < q.1 + (2*n+1)*q.2
  exact_mod_cast (show p.1 + (2*(n:ℤ)+1)*p.2 < q.1 + (2*(n:ℤ)+1)*q.2 by linarith)

theorem sep (hp : p ∈ vertices n) (hq : q ∈ vertices n) (hne : p ≠ q) :
    (shear n q).1 - (shear n p).1 ≠ 0 := by
  apply sub_ne_zero.mpr
  rcases lt_trichotomy p.2 q.2 with lt|e|gt
  · exact (separate hp hq lt).ne'
  · exact fun h => hne (injective n (Prod.ext h.symm (by simp [shear,e])))
  · exact (separate hq hp gt).ne

theorem graph_of_pair (hp : p ∈ vertices n) (hq : q ∈ vertices n) (hne : p ≠ q) :
    ∃ g, ∀ r, onGraph g (shear n r) ↔ aligned p q r = true := by
  let x := fun r => (shear n r).1
  let m := ((q.2:ℝ)-p.2)/(x q-x p)
  have ne : x q-x p ≠ 0 := sep hp hq hne
  have he : m * (x q-x p) = q.2 - (p.2:ℝ) := div_mul_cancel₀ _ ne
  refine ⟨(m,p.2-m*x p),fun r => ?_⟩
  change m*x r+(p.2-m*x p) = (r.2:ℝ) ↔ _
  rw [aligned,ite_eq_right hne,beq_iff_eq]
  have eq : (x q-x p) * ((r.2:ℝ)-p.2) - (q.2-(p.2:ℝ)) * (x r-x p) =
      ((q.1:ℝ)-p.1) * (r.2-(p.2:ℝ)) - (q.2-(p.2:ℝ)) * (r.1-(p.1:ℝ)) := by
    unfold x shear
    dsimp
    ring
  constructor
  · intro h
    have e : ((q.1:ℝ)-p.1) * (r.2-(p.2:ℝ)) = (q.2-(p.2:ℝ)) * (r.1-(p.1:ℝ)) := by
      linear_combination -(x q-x p)*h + (x r-x p)*he - eq
    exact_mod_cast e
  intro h
  have e : ((q.1:ℝ)-p.1) * (r.2-(p.2:ℝ)) = (q.2-(p.2:ℝ)) * (r.1-(p.1:ℝ)) :=
    by exact_mod_cast h
  apply mul_left_cancel₀ ne
  linear_combination (x r-x p)*he - eq - e

theorem graph_of_axis {l : Finset Point} (hl : l ∈ axes n) :
    ∃ g, ∀ r, r ∈ l ↔ r ∈ vertices n ∧ onGraph g (shear n r) := by
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hl
  obtain ⟨hpq,hne⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨g,hg⟩ := graph_of_pair hp hq hne
  exact ⟨g,fun r => by rw [hits,mem_filter,hg]⟩

end
end MarbleWalk.Drawing
