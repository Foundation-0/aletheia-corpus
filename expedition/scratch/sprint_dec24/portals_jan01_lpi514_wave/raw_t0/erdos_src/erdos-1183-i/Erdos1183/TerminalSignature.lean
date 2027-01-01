import Erdos1183.TerminalPrime
import Erdos1183.TerminalPalette
import Erdos1183.TerminalModular

/-! From the finite integer palette to a modular code, over an
alphabet of size p^(1+k+R). Only the high vector is reindexed when
passing to rational coordinates for the dimension argument. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {S : Finset ℕ} {E : Finset ℤ}
variable {k p : ℕ} {C : ℕ → Fin k → ℤ} {A : ℕ → ι → ℤ} {x y : ℕ}

abbrev ModCode (k : ℕ) (ι : Type*) (p : ℕ) :=
  ZMod p × (Fin k → ZMod p) × (ι → ZMod p)

def signature (p : ℕ) (C : ℕ → Fin k → ℤ) (A : ℕ → ι → ℤ) (x : ℕ) :
    ModCode k ι p :=
  (x,fun i => C x i,fun j => A x j)

noncomputable def liftQ (A : ℕ → ι → ℤ) (x : ℕ) : Fin (Fintype.card ι) → ℚ :=
  fun i => A x ((Fintype.equivFin ι).symm i)

theorem signature_card [NeZero p] :
    Fintype.card (ModCode k ι p) = p^(1+k+Fintype.card ι) := by
  simp [ModCode,ZMod.card,Nat.pow_add,Nat.mul_assoc]

theorem Palette.signature_preserves (h : Palette S C A E) (p : ℕ) :
    Preserves S (signature p C A) := by
  intro q hq
  obtain ⟨hx,hy,hz,ht,he⟩ := hq
  apply sub_eq_zero.mpr
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (q.x : ZMod p)+q.t = (q.y : ZMod p)+q.z
    rw [← Nat.cast_add,← Nat.cast_add,he]
  · funext i
    have hc := congrFun (h.colors.sum hx hy hz ht he) i
    change (C q.x i : ZMod p)+C q.t i = (C q.y i : ZMod p)+C q.z i
    rw [← Int.cast_add,← Int.cast_add]
    exact congrArg (fun n : ℤ => (n : ZMod p)) hc
  · funext i
    have ha := congrFun (h.vectors.sum hx hy hz ht he) i
    change (A q.x i : ZMod p)+A q.t i = (A q.y i : ZMod p)+A q.z i
    rw [← Int.cast_add,← Int.cast_add]
    exact congrArg (fun n : ℤ => (n : ZMod p)) ha

theorem Palette.lift_preserves (h : Palette S C A E) : Preserves S (liftQ A) := by
  intro q hq
  obtain ⟨hx,hy,hz,ht,he⟩ := hq
  apply sub_eq_zero.mpr
  funext i
  have ha := congrFun (h.vectors.sum hx hy hz ht he) ((Fintype.equivFin ι).symm i)
  simp only [Pi.add_apply,liftQ,← Int.cast_add]
  exact congrArg (fun n : ℤ => (n : ℚ)) ha

theorem liftQ_inj (h : liftQ A x = liftQ A y) : A x = A y := by
  funext i
  have hh := congrFun h (Fintype.equivFin ι i)
  simpa [liftQ] using hh

theorem liftQ_dot (A : ℕ → ι → ℤ) (q : Quad) :
    (liftQ A q.y - liftQ A q.x) ⬝ᵥ (liftQ A q.z - liftQ A q.x) =
      ((A q.y - A q.x) ⬝ᵥ (A q.z - A q.x) : ℤ) := by
  simp only [dotProduct,liftQ,Pi.sub_apply,Int.cast_sum,Int.cast_mul,Int.cast_sub]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm
    (fun i => ((A q.y i : ℚ) - A q.x i)*((A q.z i : ℚ) - A q.x i))

theorem Palette.color_eq (h : Palette S C A E) (hd : Distinguishes E p)
    (hx : x ∈ S) (hy : y ∈ S) (he : signature p C A x = signature p C A y) :
    C x = C y := by
  funext i
  exact hd.eq (h.cDiff x hx y hy i) (congrFun (congrArg (fun w => w.2.1) he) i)

theorem Palette.modular (h : Palette S C A E) (hd : Distinguishes E p) :
    Modular S (signature p C A) (liftQ A) := by
  refine ⟨h.signature_preserves p,h.lift_preserves,?_,?_⟩
  · intro x hx y hy he hv
    have hc := h.color_eq hd hx hy he
    have hp := h.physical x hx y hy hc (liftQ_inj hv)
    have hz : (x : ZMod p) = (y : ZMod p) := congrArg Prod.fst he
    have := hd.eq hp (by simpa using hz)
    exact Int.ofNat_inj.mp this
  · intro q hq hy hz ht
    obtain ⟨hx,hY,hZ,hT,hSum⟩ := hq
    have he := h.dots q ⟨hx,hY,hZ,hT,hSum⟩ (h.color_eq hd hx hY hy)
      (h.color_eq hd hx hZ hz) (h.color_eq hd hx hT ht)
    have hu : ∀ i, (A q.y i : ZMod p) = (A q.x i : ZMod p) :=
      fun i => congrFun (congrArg (fun w => w.2.2) hy.symm) i
    have hw : ((A q.y - A q.x) ⬝ᵥ (A q.z - A q.x) : ℤ) = 0 := by
      apply hd _ he
      simp only [dotProduct,Pi.sub_apply,Int.cast_sum,Int.cast_mul,Int.cast_sub,hu,
        sub_self,zero_mul,sum_const_zero]
    rw [liftQ_dot,hw,Int.cast_zero]

end Erdos1183.Terminal
