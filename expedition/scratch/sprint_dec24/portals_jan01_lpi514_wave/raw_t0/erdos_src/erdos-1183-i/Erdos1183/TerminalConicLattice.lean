import Erdos1183.TerminalConicBins
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-! A nondegenerate hyperbola has few bounded lattice points.
The coefficients are integers of arbitrary height. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

variable {s k : ℕ} {a b c d : ℤ} {S : Finset Point} {x : Point}

def sign (b : Bool) : ℤ := if b then 1 else -1
def quadrant (a b c : ℤ) (x : Point) :=
  (decide (0 ≤ a*x.1+b),decide (0 ≤ a*x.2+c))
def flip (q : Bool × Bool) (x : Point) := (sign q.1*x.1,sign q.2*x.2)

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> decide
theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> decide

theorem flip_injective (q : Bool × Bool) : Function.Injective (flip q) := by
  have hinv : Function.LeftInverse (flip q) (flip q) := by
    intro x
    simp [flip,← mul_assoc,← sq,sign_sq]
  exact hinv.injective

theorem flip_bounded (q : Bool × Bool) (h : Bounded s x) : Bounded s (flip q x) := by
  simpa only [Bounded,flip,abs_mul,sign_abs,one_mul] using h

theorem flip_sign (x : ℤ) : 0 ≤ sign (decide (0 ≤ x))*x := by
  by_cases h : 0 ≤ x <;> simp [h,sign]
  omega

theorem flip_arc (ha : a ≠ 0) (hd : 0 < d)
    (he : (a*x.1+b)^2 - (a*x.2+c)^2 = d) {q : Bool × Bool} (hq : quadrant a b c x = q) :
    Arc a (sign q.1*b) (sign q.2*c) d (flip q x) := by
  have h1 : a*(flip q x).1+sign q.1*b = sign q.1*(a*x.1+b) := by simp only [flip]; ring
  have h2 : a*(flip q x).2+sign q.2*c = sign q.2*(a*x.2+c) := by simp only [flip]; ring
  have hp : 0 ≤ a*(flip q x).1+sign q.1*b := by
    rw [h1,← hq]
    exact flip_sign _
  have hr : 0 ≤ a*(flip q x).2+sign q.2*c := by
    rw [h2,← hq]
    exact flip_sign _
  have hm : (a*(flip q x).1+sign q.1*b)^2 - (a*(flip q x).2+sign q.2*c)^2 = d := by
    rwa [h1,h2,mul_pow,mul_pow,sign_sq,sign_sq,one_mul,one_mul]
  exact ⟨ha,hr,by nlinarith only [hp,hr,hm,hd],hm⟩

theorem count_pos (ha : a ≠ 0) (hd : 0 < d) (hk : 0 < k)
    (hb : ∀ x ∈ S, Bounded s x)
    (he : ∀ x ∈ S, (a*x.1+b)^2 - (a*x.2+c)^2 = d) :
    S.card ≤ 4*budgetArc s k := by
  let T := fun q => S.filter (fun x => quadrant a b c x = q)
  have hs : S ⊆ univ.biUnion T := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
  have bound (q) : (T q).card ≤ budgetArc s k := by
    rw [← card_image_of_injective _ (flip_injective q)]
    apply arc_bound (a := a) (b := sign q.1*b) (c := sign q.2*c) (d := d) hk
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact flip_bounded _ (hb _ (mem_filter.mp hx).1)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact flip_arc ha hd (he _ (mem_filter.mp hx).1) (mem_filter.mp hx).2
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  refine (sum_le_sum (fun q _ => bound q)).trans ?_
  simp [Fintype.card_prod]

theorem lattice (ha : a ≠ 0) (hd : d ≠ 0) (hk : 0 < k)
    (hb : ∀ x ∈ S, Bounded s x)
    (he : ∀ x ∈ S, (a*x.1+b)^2 - (a*x.2+c)^2 = d) :
    S.card ≤ 4*budgetArc s k := by
  rcases lt_or_gt_of_ne hd with hl | hl
  · rw [← card_image_of_injective _ (Prod.swap_injective (α := ℤ) (β := ℤ))]
    apply count_pos (b := c) (c := b) ha (neg_pos.mpr hl) hk
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ⟨(hb x hx).2,(hb x hx).1⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (neg_sub _ _).symm.trans (congrArg Neg.neg (he x hx))
  · exact count_pos ha hl hk hb he

end Erdos1183.Terminal.Conic
