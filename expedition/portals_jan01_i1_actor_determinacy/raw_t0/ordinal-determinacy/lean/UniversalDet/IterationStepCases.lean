import UniversalDet.IterationStepTest

/-! Evaluate the three branches of the row choice without any assumption
on the orientation of the current order except in its limit decision. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

theorem vacant_iff : Vacant i.toZFSet ↔ i = 0 := by
  constructor
  · intro h
    by_contra ne
    exact h ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (bot_lt_iff_ne_bot.mpr ne),rfl⟩
  · rintro rfl ⟨_,hx,_⟩
    obtain ⟨_,k,_⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact (not_lt_of_ge bot_le k)

theorem last_iff (hj : j < i) : Last i.toZFSet j.toZFSet ↔ j+1 = i := by
  constructor
  · intro h
    rcases (show j+1 ≤ i from succ_le_iff.mpr hj).eq_or_lt with eq|lt
    · exact eq
    · have no : j < j+1 := lt_succ j
      rcases h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) with e|l
      · exact (no.ne' (Ordinal.toZFSet_injective e)).elim
      · exact (no.not_ge (Ordinal.toZFSet_mem_toZFSet_iff.mp l).le).elim
  · rintro rfl x hx
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    rcases (show a ≤ j from lt_succ_iff.mp ha).eq_or_lt with h|h
    · exact .inl (congrArg Ordinal.toZFSet h)
    · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

variable (c : Background M S i) (h : Table M S i H)
include c h

theorem supTest_iff (ub : IsLUB ((fun b => (S b).γ) '' Set.Iio i) σ)
    (hs : σ.toZFSet ∈ M) (hx : X ∈ M) :
    SupTest M H i.toZFSet X ↔ X = σ.toZFSet := by
  have precise : SupTest M H i.toZFSet σ.toZFSet := by
    intro x _
    constructor
    · intro k
      obtain ⟨b,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
      have w : ∃ j < i, b < (S j).γ := by
        by_contra! no
        exact lt.not_ge (ub.2 (by rintro _ ⟨j,hj,rfl⟩; exact no j hj))
      obtain ⟨j,hj,e⟩ := w
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,
        (over_iff c h hj _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr e)⟩
    · rintro ⟨j,hj,e⟩
      obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      obtain ⟨z,hz,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((over_iff c h hb _).mp e)
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hz.trans_le (ub.1 ⟨b,hb,rfl⟩))
  constructor
  · intro e
    ext z
    by_cases hz : z ∈ M
    · exact (e z hz).trans (precise z hz).symm
    · exact iff_of_false (fun k => hz (c.model.trans _ hx k)) (fun k => hz (c.model.trans _ hs k))
  · rintro rfl
    exact precise

theorem step_iff :
    StepOrdinal M H i.toZFSet P R t K ↔
      (i = 0 ∧ Rows.NextTest M omegaZ K) ∨
      (∃ j : Ord, j+1 = i ∧ K = (S j).δ.toZFSet) ∨
      (IsSuccLimit i ∧ ∃ X ∈ M, SupTest M H i.toZFSet X ∧ Rows.Decision M P R t X K) := by
  rw [StepOrdinal,vacant_iff,Limit.noLast_iff]
  apply or_congr
  · apply and_congr_right
    intro _
    constructor
    · rintro ⟨ω,_,k,l⟩
      rwa [Seed.omega_iff.mp k] at l
    · exact fun k => ⟨_,c.model.omega_mem,Seed.omega_iff.mpr rfl,k⟩
  apply or_congr_left
  constructor
  · rintro ⟨b,hb,q,k⟩
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact ⟨j,(last_iff hj).mp q,(over_iff c h hj _).mp k⟩
  · rintro ⟨j,e,k⟩
    have lt : j < i := (lt_succ _).trans_eq e
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,
      (last_iff lt).mpr e,(over_iff c h lt _).mpr k⟩

theorem step_first (eq : i = 0) :
    StepOrdinal M H i.toZFSet P R t K ↔ Rows.NextTest M omegaZ K := by
  rw [step_iff c h]
  constructor
  · rintro (⟨_,k⟩|⟨j,e,_⟩|⟨l,_⟩)
    · exact k
    · exact (not_lt_of_ge bot_le ((lt_succ j).trans_eq (e.trans eq))).elim
    · exact ((isSuccLimit_iff_of_orderBot.mp l).1 eq).elim
  · exact fun k => .inl ⟨eq,k⟩

theorem step_successor (eq : j+1 = i) :
    StepOrdinal M H i.toZFSet P R t K ↔ K = (S j).δ.toZFSet := by
  rw [step_iff c h]
  have lt : j < i := (lt_succ j).trans_eq eq
  constructor
  · rintro (⟨e,_⟩|⟨b,e,k⟩|⟨l,_⟩)
    · exact (not_lt_of_ge bot_le (lt.trans_eq e)).elim
    · have bj : b = j := succ_injective (e.trans eq.symm)
      rwa [bj] at k
    · exact ((l.succ_lt lt).ne eq).elim
  · exact fun k => .inr (.inl ⟨j,eq,k⟩)

theorem step_limit (lim : IsSuccLimit i)
    (ub : IsLUB ((fun b => (S b).γ) '' Set.Iio i) σ)
    (hs : σ.toZFSet ∈ M) :
    StepOrdinal M H i.toZFSet P R t K ↔ Rows.Decision M P R t σ.toZFSet K := by
  rw [step_iff c h]
  constructor
  · rintro (⟨e,_⟩|⟨b,e,_⟩|⟨_,X,hx,q,k⟩)
    · exact ((isSuccLimit_iff_of_orderBot.mp lim).1 e).elim
    · exact ((lim.succ_lt ((lt_succ b).trans_eq e)).ne e).elim
    · rwa [(supTest_iff c h ub hs hx).mp q] at k
  · exact fun k => .inr (.inr ⟨lim,_,hs,(supTest_iff c h ub hs hs).mpr rfl,k⟩)

end
end UniversalDet.Stages
