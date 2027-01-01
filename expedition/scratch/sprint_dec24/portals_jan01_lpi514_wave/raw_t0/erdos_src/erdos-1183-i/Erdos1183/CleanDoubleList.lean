import Erdos1183.CleanDoubleFinal

/-! Choose a deterministic list for sparse overlap hits. When the
whole thin set is too large it has no relevant hit, so the fixed
list can be empty. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Angle Giant Growth Growth.Design Word
open scoped Classical
noncomputable section

variable {P : Recipe} {i h m c e M j : ℕ} {v : Kit h}
    {X : Finset ℕ} {p q : RunRow}

variable {γ : Type*} {W : ℤ → γ}

def shortThin (P : Recipe) (i : ℕ) (W : ℤ → γ) (p q : RunRow) (M : ℕ) : Finset ℕ :=
  let T := thin W p q M (p.gaps+1-P.b/128) P.b ((P.plan i).threshold p.gaps)
  if T.card*P.F^24 ≤ M+1 then T else ∅

theorem shortThin_size (P : Recipe) (i : ℕ) (W : ℤ → γ) (p q : RunRow) (M : ℕ) :
    (P.shortThin i W p q M).card*P.F^24 ≤ M+1 := by
  unfold shortThin
  dsimp only
  split
  · assumption
  · simp

variable (H : P.Valid) (hi : i ∈ P.bands)
    (hc : h ≤ c) (he : e ≤ c) (hm : Reach e (P.F^200)) (hr : rank c+1 ≤ P.F)
    (hd : P.N^2 ≤ v.book.D c)
    (ha : AliasBound (v.book.W m e) X (v.book.D c))
    (hp : (P.plan i).Main p) (hq : q.gaps = 2*P.b)
    (hs : (P.plan i).ratio*(P.plan i).d ≤ q.step)
    (hl : P.floor i ≤ M)
include H hi hc he hm hr hd ha hp hq hs hl

theorem Valid.shortThin_mem (hj : j ∈ success X M [p,q])
    (h₁ : p.gaps+1-P.b/128 ≤ (letters (v.book.W m e) p j).card)
    (h₂ : P.b ≤ (letters (v.book.W m e) q j).card)
    (hn : ¬ Many (v.book.W m e) p q ((P.plan i).threshold p.gaps) j) :
    j ∈ P.shortThin i (v.book.W m e) p q M := by
  obtain ⟨hj,hxy⟩ := mem_success.mp hj
  have h := H.thin_double hi hc he hm hr hd ha hp hq hs hl
    (hxy p (by simp)) (hxy q (by simp)) h₁ h₂ hn
  unfold shortThin
  dsimp only
  rw [if_pos h]
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h₁,h₂,lt_of_not_ge hn⟩

theorem Valid.thin_or_empty :
    let W := v.book.W m e
    let T := thin W p q M (p.gaps+1-P.b/128) P.b ((P.plan i).threshold p.gaps)
    T.card * P.F^24 ≤ M+1 ∨ success X M [p,q] ∩ T = ∅ := by
  dsimp only
  by_cases h : (success X M [p,q] ∩ thin (v.book.W m e) p q M
      (p.gaps+1-P.b/128) P.b ((P.plan i).threshold p.gaps)).Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨ha',ht⟩ := mem_inter.mp hj
    obtain ⟨_,hxy⟩ := mem_success.mp ha'
    obtain ⟨_,h₁,h₂,hn⟩ := mem_filter.mp ht
    exact Or.inl (H.thin_double hi hc he hm hr hd ha hp hq hs hl
      (hxy p (by simp)) (hxy q (by simp)) h₁ h₂ hn.not_ge)
  exact Or.inr (not_nonempty_iff_eq_empty.mp h)

end
end Erdos1183.Terminal.Run.Recipe
