import Erdos1183.CleanJointDiscount

/-!
The full physical joint quote, valid for arbitrary deterministic
site colours and later observation horizons.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

variable {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω} {c : ℝ}

theorem joint (h : Span P i g A B D) (hs : H ⊆ S) (hk : K ⊆ H)
    (hu : Set.InjOn (P.refined i) ↑K) (hw : Set.InjOn (P.phase.slow J) ↑H)
    (hj : J = epoch P.B i) (hb : B ≤ J) (ht : i < U)
    (z : P.Model S A B D U U R μ c) :
    μ.P {a | ∀ x ∈ H, (R a).shift P g U x = w x} ≤
      Real.exp (c*H.card) * (1/2:ℝ)^K.card *
        Real.exp (-(finalRate (budget J) J / 2) * (H.card-K.card:ℕ)) := by
  have hh : Combined P S H K A B D U i J g := ⟨h,hk,hs,hu,hw,hj,hb,ht⟩
  have he := compare (i := i) (w := w) (g := g) (I := ∅) z hs
  simp only [event,test,notMem_empty,false_and,exists_false,or_false] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (hh.source z.display) (Real.exp_pos _).le)

theorem joint_slow (h : Span P J g A J D) (hs : H ⊆ S)
    (hw : Set.InjOn (P.phase.slow J) ↑H) (hj : epoch P.B J = J) (ht : J < U)
    (z : P.Model S A J D U U R μ c) :
    μ.P {a | ∀ x ∈ H, (R a).shift P g U x = w x} ≤
      Real.exp (c*H.card) * Real.exp (-(finalRate (budget J) J / 2) * H.card) := by
  simpa using joint (w := w) h hs (empty_subset _) (by simp) hw hj.symm le_rfl ht z

end
end Erdos1183.World.Scan
