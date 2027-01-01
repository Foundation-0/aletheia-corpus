import Erdos1183.CleanLidBudget
import Erdos1183.WorldSeal

/-!
Every auxiliary seal remains valid at a later cutoff after the
telescoping mask losses. The remaining sign assignments can be
absorbed by the permitted main-letter function.
-/
namespace Erdos1183.World
open Finset Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {R : Record} {r : Ray} {i u g t : ℕ}

namespace Record

def tail (R : Record) (i g x : ℕ) := blend (Ico i g) (fun j => R.signBit j x)

theorem change_signs (R : Record) (P : World) (hi : P.B < i) (hg : i ≤ g) (x : ℕ) :
    R.shift P g t x = (R.shift P i t x ^^ R.tail i g x) := by
  have hx (a b c d : Bool) : ((a ^^ (b ^^ c)) ^^ d) = (((a ^^ b) ^^ d) ^^ c) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [shift,shift,blend_split hi hg]
  exact hx _ _ _ _

theorem Legal.later (h : R.Legal P S) (i g : ℕ) :
    P.ThroughMain S i (R.tail (i+1) g) := by
  intro x hx y hy he
  apply blend_congr
  intro j hj
  have hi : i < j := (mem_Ico.mp hj).1
  exact h.signs j x hx y hy (Layout.later he (back_mono hi.le) hi)

theorem pre_later (R : Record) (P : World) (hi : P.B < i) (hg : i < g) (x : ℕ) :
    R.shift P g (Time.sign P.B i) x =
      ((R.pre P i x ^^ R.signBit i x) ^^ R.tail (i+1) g x) := by
  rw [R.change_signs P (hi.trans (Nat.lt_succ_self _)) hg x,
    R.change_signs P hi (Nat.le_succ i) x]
  have he : R.tail i (i+1) x = R.signBit i x := by
    rw [tail,show Ico i (i+1) = {i} by ext; simp,blend_one]
  rw [he]
  rfl

def Intact (R : Record) (P : World) (r : Ray) (t : ℕ) :=
  Lid.Erosion R P r (r.witness P) (Time.sign P.B r.i) t (Remote.witnessBudget r.i)

theorem Seal.excludes (h : R.Seal P r) (hw : R.Legal P S) (hr : r.Fits P S)
    (hd : r.Deficient P) (he : R.Intact P r t)
    (ht : Time.sign P.B r.i ≤ t) (hg : r.i < g)
    {c : Cut} (hc : c ∈ cuts r.n)
    (ha : ∀ j < r.n, R.shift P g t (r.point j) = cutBit c j) : False := by
  obtain ⟨E,hb,hs⟩ := Lid.Erosion.unchanged he (epoch_sign ..) ht
    (by unfold Remote.witnessBudget; positivity) g
  have hm : E.card ≤ Kit.damage r.i := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    have ht : (E.card:ℝ)*64 ≤ stretch r.i := by
      unfold Remote.witnessBudget at hb
      linarith only [hb,Nat.cast_nonneg (α := ℝ) (stretch r.i)]
    exact_mod_cast ht
  obtain ⟨f,hf⟩ := (hw.later r.i g).factor
  apply h c hc f E hm
  intro j hj hu
  have hj' := mem_range.mp (hd.picked_sites.sub hj)
  rw [hf _ (hr.legal j (hj'.le.trans hr.bound)),← R.pre_later P hr.active hg,← hs j hj hu]
  exact ha _ hj'

end Record
end
end Erdos1183.World
