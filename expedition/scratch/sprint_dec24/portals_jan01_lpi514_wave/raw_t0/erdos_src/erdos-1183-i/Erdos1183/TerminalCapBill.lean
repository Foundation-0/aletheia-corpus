import Erdos1183.TerminalFairRow
import Erdos1183.TerminalGridBill
import Erdos1183.TerminalRecipeGrid

/-! A single fixed-step threshold excludes all long grids and
also supplies the coarser caps required at smaller divisors. -/

namespace Erdos1183.Terminal.Run
open Finset Law Word Growth Growth.Design
open scoped Classical
noncomputable section

variable {γ Ω : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {G : ℤ → γ} {A S : Finset ℕ} {X : Ω → Finset ℕ}
variable {H m a l s K V i d : ℕ} {v : Kit H} {b : ℝ} {P : Recipe}

theorem Only.rows (h : Only μ B X G A ((s+1)/2) b) (hb : 0 ≤ b)
    (hs : 0 < s) (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hf : ∀ x e, d ≤ e → row x e s ⊆ A → s+1 ≤ 2*keyCount G (row x e s)) :
    μ.P {ω | ω ∈ B ∧ ∃ e ≥ d, ¬RowBound (X ω) e s} ≤ (A.card:ℝ)^2*b := by
  let F (p : ℕ × ℕ) := row p.1 (p.2-p.1) s
  rw [sq,← Nat.cast_mul,← card_product]
  apply h.cover hb (A ×ˢ A) F
  rintro ω ⟨hω,e,he,hr⟩
  unfold RowBound at hr
  push Not at hr
  obtain ⟨x,n,hx,hn⟩ := hr
  have ht := (row_sub hn.le).trans hx
  have hA := ht.trans (ha ω hω)
  have hl : x+e ∈ A := hA (mem_row.mpr ⟨1,hs,by simp⟩)
  refine ⟨hω,(x,x+e),mem_product.mpr ⟨hA row_first,hl⟩,?_⟩
  rw [show F (x,x+e) = row x e s by simp [F]]
  have := hf x e he hA
  exact ⟨hA,by omega,ht⟩

theorem FairRange.caps (h : FairRange v A m l s) (ha : a ≤ l) (hs : 0 < s)
    (hx : ∀ ω ∈ B, X ω ⊆ A)
    (hq : Only μ B X (v.book.plus m a l) A ((s+1)/2) b) (hb : 0 ≤ b) :
    μ.P {ω | ω ∈ B ∧ ∃ e ≥ v.book.D l, ¬RowBound (X ω) e s} ≤ (A.card:ℝ)^2*b :=
  hq.rows hb hs hx (fun _ _ hd hA => h.half ha hs le_rfl hd hA)

theorem Recipe.gridTests_of_all
    (hg : ∀ d > 0, Conic.GridThin G S d P.f K)
    (hc : ∀ e ≥ d, RowBound S e P.cap)
    (hd : P.Q*(max K V*d) ≤ 2^i) :
    P.GridTests i K V G S := by
  refine ⟨fun t ht => hg t ht.1,?_⟩
  intro t ht b e hb he
  apply hc
  rcases ht with ⟨ht,h₁,_⟩
  change 2^i ≤ P.Q*t at h₁
  have hq : 0 < P.Q := Nat.pos_of_ne_zero (by
    intro hq
    rw [hq,zero_mul] at h₁
    exact (Nat.pow_pos (by decide : 0 < (2:ℕ))).not_ge h₁)
  have hh : max K V*d ≤ t := Nat.le_of_mul_le_mul_left (hd.trans h₁) hq
  have hp : 0 < b := Nat.pos_of_ne_zero (by intro hb; rw [hb,zero_mul] at he;omega)
  have hh' := (Nat.mul_le_mul_right d hb).trans (hh.trans he.ge)
  exact Nat.le_of_mul_le_mul_left hh' hp

end
end Erdos1183.Terminal.Run
