module

public import AbcConjecture.Foundations.Tiling.AdditiveLaws.SystemMonoid

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.AdditiveLaws

variable {ρ κ ρ' κ' : Type} {I : Finset Bit} {E : Finset ℝ} {J : SysFun Bit} {W : ℝ}

def Below [Fintype ρ] [Fintype κ] (J : SysFun Bit) (W : ℝ) (s : Sys Bit ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsShare J s sh → IsCouplingForMatrix s.v sh w → r + couplingLogRatioSumCost s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem isCoupling_left_block (h : IsCouplingForMatrix (s.sum s').v sh w) : IsCouplingForMatrix s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i hv := h.supp (.inl j) (.inl i) hv
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem isCoupling_right_block (h : IsCouplingForMatrix (s.sum s').v sh w) : IsCouplingForMatrix s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i hv := h.supp (.inr j) (.inr i) hv
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem couplingLogRatioSumCost_sum (h : IsCouplingForMatrix (s.sum s').v sh w) :
    couplingLogRatioSumCost (s.sum s').v w = couplingLogRatioSumCost s.v w.toBlocks₁₁ + couplingLogRatioSumCost s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [couplingLogRatioSumCost, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (hadd : LawAdd I E J) (hs : s.Valid (Local I E))
  (hs' : s'.Valid (Local I E))
include hadd hs hs'

theorem share_left (h : IsShare J (s.sum s') sh) : IsShare J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.sum s').withβ (Sum.elim β s'.β)) = J (s.withβ β) + J s' := hadd (s.withβ β) s' hs hs'
  have h₃ : J (s.sum s') = J s + J s' := hadd s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [Sys.sum, Sys.block, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem share_right (h : IsShare J (s.sum s') sh) : IsShare J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.sum s').withβ (Sum.elim s.β β)) = J s + J (s'.withβ β) := hadd s (s'.withβ β) hs hs'
  have h₃ : J (s.sum s') = J s + J s' := hadd s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [Sys.sum, Sys.block, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem Below.sum {r r' : ℝ} (h : Below J W s r) (h' : Below J W s' r') : Below J W (s.sum s') (r + r') := by
  intro sh w hsh hw
  have h₁ := h _ _ (share_left hadd hs hs' hsh) (isCoupling_left_block hw)
  have h₂ := h' _ _ (share_right hadd hs hs' hsh) (isCoupling_right_block hw)
  rw [couplingLogRatioSumCost_sum hw, hadd s s' hs hs']
  linarith

end sum

theorem couplingLogRatioSumCost_one [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : IsCouplingForMatrix (1 : Matrix ρ ρ ℤ) sh w) : couplingLogRatioSumCost (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i hne => h.supp j i (Matrix.one_apply_ne hne.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ hne => off i i' hne) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem below_diag [Fintype ρ] [DecidableEq ρ] (hdiag : LawDiag I E J) {x : ρ → LeveledPartitionParty Bit}
    (hx : ∀ j, Local I E (x j)) (β : ρ → ℝ) : Below J W (Sys.diag x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : couplingLogRatioSumCost (Sys.diag x β).v w = 0 := couplingLogRatioSumCost_one hw
  rw [this, hdiag x β hx, add_zero]

theorem lawStar_iff {P : Finset ℕ} {Δ : ℕ → SysFun Bit} : LawStar I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ), s.Valid (Local I E) →
      ∀ r, Below J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, hsh, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w hsh hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hne
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w hsh hw => by
      have hlt := not_le.1 fun hle => hne ⟨sh, w, hsh, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def belowPairs (hadd : LawAdd I E J) (hdiag : LawDiag I E J) (W : ℝ) : AddSubmonoid (Cls I E × ℝ) where
  carrier := {x | ∃ a : FiniteValidSystem I E, x.1 = cls a.valid ∧ Below J W a.s x.2}
  zero_mem' := ⟨⟨valid_nil⟩, rfl, by
    simpa [nil] using below_diag (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨valid_sum a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, cls_add], h.sum hadd a.valid b.valid h'⟩

end AbcFoundations.Tiling.AdditiveLaws
