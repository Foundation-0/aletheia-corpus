import Erdos1183.TerminalLocalTariff
import Erdos1183.TerminalJointTransfer

/-! A single pair price handles both orderings for the two extra
rows. The sparse trial is charged only for a short deterministic
set of displacements. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Word Angle
open scoped Classical
noncomputable section

variable {Ω β γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ}
variable {v p u : RunRow} {A V : Finset ℕ}
variable {M q g w s r b a t c h k J L F T B U d N : ℕ}

def localTarget (v : RunRow) (M F : ℕ) := (M+1)/(2^v.gaps*F^12)

theorem target_le (hv : 0 < F) (hf : 256 ≤ F) (hb : B ≤ M+1)
    (hy : a*strongCost v F ≤ B+B) (hz : b*strongCost v F ≤ B+B) :
    a+b ≤ localTarget v M F := by
  have h₁ : 2*F^12 ≤ F^20 := by
    have h₂ : 2 ≤ F^8 := (le_trans (by decide : 2 ≤ 256) hf).trans (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul_right _ h₂).trans_eq (by ring)
  have h₂ : 4*(2^v.gaps*F^12) ≤ strongCost v F := by
    rw [show 4*(2^v.gaps*F^12) = 2^(v.gaps+1)*(2*F^12) by ring]
    exact Nat.mul_le_mul_left _ h₁
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^v.gaps*F^12)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ h₂).trans ?_
  rw [add_mul]
  omega

namespace LocalTariff
variable (H : LocalTariff μ E X A G W v M J L q F T B U d)
include H

theorem separate (hd : Bits (jointOffsets v p u).card U) (hw : v.gaps+1+d ≤ w)
    (hb : B ≤ M+1) (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v])
    (hm : ∀ ω ∈ E, ∀ j ∈ Z ω, p.sites j ⊆ X ω ∧ u.sites j ⊆ X ω)
    (ha : ∀ ω ∈ E, ∀ j ∈ Z ω, ¬ Many W p u w j → j ∈ V) :
    Costs μ E q (4*(M+2)) (fun ω =>
      ((Z ω).filter (Many W p u w)).card ≤ localTarget v M F ∧
      ((Z ω).card ≤ localTarget v M F ∨ M+1 ≤ F^24*V.card)) := by
  let Y := fun ω => (Z ω).filter (Many W p u w)
  have hy := H.joint (Z := Y) hd hw (fun _ h => (filter_subset ..).trans (hz _ h))
    (fun ω h j hj => ⟨(hm ω h j (mem_filter.mp hj).1).1,
      (hm ω h j (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩)
  have hf : 0 < F := lt_of_lt_of_le (by decide) H.fund
  have hs (ω : Ω) (he : (Y ω).card*strongCost v F ≤ B+B) :
      (Y ω).card ≤ localTarget v M F :=
    (Nat.le_add_right _ 0).trans (target_le hf H.fund hb he (by simp))
  rcases le_or_gt (M+1) (F^24*V.card) with hr|hr
  · exact (hy.raise (by omega : 2*(M+2) ≤ 4*(M+2))).imply
      (fun ω _ h => ⟨hs ω h,Or.inr hr⟩)
  have hV := H.sparse (Z := fun ω => Z ω ∩ V)
    (fun _ h => ⟨inter_subset_left.trans (hz _ h),inter_subset_right⟩) (hr.le.trans H.wide)
  rw [show 4*(M+2) = 2*(M+2)+2*(M+2) by omega]
  apply (hy.both hV).imply
  intro ω hω h
  refine ⟨hs ω h.1,Or.inl ((card_le_card ?_).trans
    ((card_union_le _ _).trans (target_le hf H.fund hb h.1 h.2)))⟩
  intro j hj
  by_cases hm : Many W p u w j
  · exact mem_union_left _ (mem_filter.mpr ⟨hj,hm⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨hj,ha ω hω j hj hm⟩)

theorem together (hd : Bits (jointOffsets v p u).card U) (hw : v.gaps+1+d ≤ w)
    (hb : B ≤ M+1)
    (hr : ∀ ω ∈ E, ∀ j ∈ success (X ω) M [v,p,u], Ranked W p h j ∧ Ranked W u h j) :
    Costs μ E q (4*(M+2)) (fun ω =>
      PairCount W (X ω) M [v,p,u] p u h w (localTarget v M F) ∧
      JointWins (X ω) W v p u M (localTarget v M F) (F^24) h w) := by
  refine (H.separate (V := Angle.sparse W p u M h h w)
    (Z := fun ω => success (X ω) M [v,p,u]) hd hw hb ?_ ?_ ?_).imply
    (fun ω hω hh => ⟨⟨hr ω hω,hh.1⟩,hh.2⟩)
  · intro ω _ j hj
    have ht := mem_success.mp hj
    exact mem_success.mpr ⟨ht.1,fun z hz => ht.2 _ (by simp at hz; simp [hz])⟩
  · intro ω _ j hj
    exact ⟨(mem_success.mp hj).2 _ (by simp),(mem_success.mp hj).2 _ (by simp)⟩
  intro ω hω j hj hm
  have he := hr ω hω j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,he.1.sites,he.2.sites,lt_of_not_ge hm⟩

end LocalTariff
end
end Erdos1183.Terminal.Run
