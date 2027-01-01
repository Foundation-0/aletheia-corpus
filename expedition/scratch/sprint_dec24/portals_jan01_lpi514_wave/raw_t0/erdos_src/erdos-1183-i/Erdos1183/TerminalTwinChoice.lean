import Erdos1183.TerminalTwinRows
import Erdos1183.TerminalGiantChoice

/-! The same angular alternative as with ordered rows, retaining
the measured interval in either coordinate for later transfer. -/

namespace Erdos1183.Terminal.Giant.Twin
open Finset Run
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {I : Finset α}
variable {J : Tree.Extension α} {σ : Scope} {ok : ℕ → Prop}
variable {s P t l j a r u v d n : ℕ} {S : Finset ℕ} {primary : RunRow}
variable {X C δ w A H k Z m K : ℕ} {T : Twin σ cw P}

def Measured (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    {P : ℕ} (T : Twin σ cw P) (U : Angle.Frame ι M key)
    (a d s : ℕ) (i : ι) (k n : ℕ) :=
  (∃ Y : Finset ℕ, n ≤ k*Y.card ∧ ∀ z ∈ Y, ∃ x w, Shared σ J wt cw T U a d s i x z w) ∧
  (∃ Y : Finset ℕ, n ≤ k*Y.card ∧ ∀ x ∈ Y, ∃ z w, Shared σ J wt cw T U a d s i x z w)

theorem choice (p : Sided σ wt cw I u v ok r T.lo) (q : Sided σ wt cw I u v ok r T.hi)
    (hb : Suitable σ wt β) (hs : Band J wt σ.H σ.M s u v)
    (hl : σ.L ≤ weight wt (light J u v))
    (hpos : ∀ x, 0 < wt x)
    (ho : ∀ e, ok e → 0 < e)
    (hg : ∀ e, ok e → Legal (combined wt cw) σ.T σ.h σ.p e)
    (hcap : ∀ e, ok e → RowBound
       (idealWeights (inducedWeight (combined wt cw) (largeBlock α β u v))) e A)
    (hsite : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S)
    (he : (σ.E:ℤ) ≤ 3*M^2*(d:ℤ))
    (hh : Jointed S key primary ok (weight wt (light J u v)) A r m X C δ w)
    (B : Budget U A H C k Z) (hd : d ≤ H*weight wt (light J u v))
    (hw : w+δ+δ+2*(2*σ.h)+m ≤ 2*r)
    (hk : LightCap (combined wt cw) (liftBlock (light J u v) β) K)
    (hmain : AllStarts S (combined wt cw) (liftBlock (light J u v) β) primary) :
    (Tree.traces (liftBlock (light J u v) β)).card ≤ X*K ∨
      ∃ i, Measured σ J wt cw T U a d s i k (weight wt (light J u v)+1) := by
  have hp := clock_patch (β := β) J hs.ordered hs.bound
  have heq := lift_weight wt cw (light J u v)
  rw [← heq] at hh hd
  have hu := rows (T := T) p q hb hs hg ho a
  have hc := hh.choice B hd hw hk hmain (hp.all_starts p.row hsite) (hp.all_starts q.row hsite)
    p.chosen q.chosen (p.long.trans (Nat.le_add_right _ _)) (q.long.trans (Nat.le_add_right _ _))
    (p.row.cap (hcap _ p.chosen)) (q.row.cap (hcap _ q.chosen)) (hu.trans (Nat.le_add_right _ _))
  rw [heq] at hc
  rcases hc with hc | ⟨t,l,i,hn,hY⟩
  · exact Or.inl hc
  right
  have hs' := fun j hj => shared (T := T) (j := j) p q hb hs hg hpos hl he hn hj
  refine ⟨i,⟨_,hY,?_⟩,?_⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact ⟨_,_,hs' _ hj⟩
  · let D := Angle.long U (p.display J a) (q.display J a) d (weight wt (light J u v)) t l i
    let f := place J wt cw I u v σ.T a
    have hi : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
    refine ⟨D.image f,?_,?_⟩
    · rw [card_image_of_injective _ hi]
      rwa [card_marks] at hY
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact ⟨_,_,hs' _ hj⟩

end
end Erdos1183.Terminal.Giant.Twin
