import Erdos1183.TerminalTogether
import Erdos1183.CleanDoubleList

/-! The arbitrary-step second row only supplies half as many distinct
letters. The deterministic thin list is still short. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Word Angle Growth.Design
open scoped Classical
noncomputable section

variable {Ω β γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ}
variable {v p u : RunRow} {A V : Finset ℕ}
variable {M q g w s r b a t c h k J L F T B U d N : ℕ}

namespace LocalTariff
variable (H : LocalTariff μ E X A G W v M J L q F T B U d)
include H

theorem masked (hd : Bits (jointOffsets v v p).card U) (hw : v.gaps+1+d ≤ w)
    (hb : B ≤ M+1) (hv : V.card*F^24 ≤ M+1)
    (ha : ∀ ω ∈ E, ∀ j ∈ success (X ω) M [v,p], ¬ Many W v p w j → j ∈ V) :
    Costs μ E q (4*(M+2)) (fun ω =>
      (success (X ω) M [v,p]).card ≤ localTarget v M F) := by
  let Z := fun ω => success (X ω) M [v,p]
  let Y := fun ω => (Z ω).filter (Many W v p w)
  have hz : ∀ ω, Z ω ⊆ success (X ω) M [v] := by
    intro ω j hj
    obtain ⟨hm,he⟩ := mem_success.mp hj
    exact mem_success.mpr ⟨hm,fun z hz => he _ (by simp at hz; simp [hz])⟩
  have hy := H.joint (Z := Y) hd hw (fun ω _ => (filter_subset ..).trans (hz ω)) (by
    intro ω _ j hj
    obtain ⟨hz,hm⟩ := mem_filter.mp hj
    exact ⟨(mem_success.mp hz).2 _ (by simp),(mem_success.mp hz).2 _ (by simp),hm⟩)
  rw [mul_comm] at hv
  have hV := H.sparse (Z := fun ω => Z ω ∩ V)
    (fun ω _ => ⟨inter_subset_left.trans (hz ω),inter_subset_right⟩) (hv.trans H.wide)
  rw [show 4*(M+2) = 2*(M+2)+2*(M+2) by omega]
  apply (hy.both hV).imply
  intro ω hω h
  have hf : 0 < F := lt_of_lt_of_le (by decide) H.fund
  refine (card_le_card ?_).trans
    ((card_union_le _ _).trans (target_le hf H.fund hb h.1 h.2))
  intro j hj
  by_cases hm : Many W v p w j
  · exact mem_union_left _ (mem_filter.mpr ⟨hj,hm⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨hj,ha ω hω j hj hm⟩)

end LocalTariff

variable {P : Recipe} {i m e : ℕ} {z : Kit h}

theorem Recipe.Valid.transverse (H : P.Valid) (hi : i ∈ P.bands)
    (hc : h ≤ c) (he : e ≤ c) (hm : Reach e (P.F^200)) (hr : rank c+1 ≤ P.F)
    (hd : P.N^2 ≤ z.book.D c)
    (ha : ∀ ω ∈ E, AliasBound (z.book.W m e) (X ω) (z.book.D c))
    (hp : (P.plan i).Main v) (hq : p.gaps = 2*P.b)
    (hs : (P.plan i).ratio*(P.plan i).d ≤ p.step)
    (hl : P.floor i ≤ M)
    (ht : LocalTariff μ E X A G (z.book.W m e) v M J L q P.F T B U d)
    (hb : B ≤ M+1) (ho : Bits (jointOffsets v v p).card U) (hw : 1+d ≤ P.b/64)
    (hv : ∀ ω ∈ E, ∀ j, v.sites j ⊆ X ω → Ranked (z.book.W m e) v (P.b/128) j)
    (hu : ∀ ω ∈ E, ∀ j, p.sites j ⊆ X ω → P.b ≤ (letters (z.book.W m e) p j).card) :
    Costs μ E q (4*(M+2)) (fun ω =>
      (success (X ω) M [v,p]).card ≤ P.targets M v.gaps) := by
  refine ht.masked (w := (P.plan i).threshold v.gaps) ho
    (show v.gaps+1+d ≤ v.gaps+P.b/64 by omega) hb (P.shortThin_size i (z.book.W m e) v p M) ?_
  intro ω hω j hj hh
  exact H.shortThin_mem hi hc he hm hr hd (ha ω hω) hp hq hs hl hj
    (Nat.sub_le_iff_le_add.mpr (hv ω hω j ((mem_success.mp hj).2 _ (by simp))))
    (hu ω hω j ((mem_success.mp hj).2 _ (by simp))) hh

end
end Erdos1183.Terminal.Run
