module

public import AbcConjecture.Foundations.Places.ModelNorms.Defs
import AbcConjecture.Foundations.Places.ModelTags.Realization
import AbcConjecture.Foundations.Places.ModelTags.ScalarAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N}

theorem exists_fReal (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) (hf : Under Q J f) : Nonempty (VolumeRealization Q f) :=
  (hf.tagSys hQ h).exists_real.map Under.fReal

namespace VolumeRealization
variable (R : VolumeRealization Q f) (hQ : IsLeveledPartitionClass Q)
theorem U_mem {x : LeveledPartitionParty N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed.uniformizerPow_zero (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem vol_uniformizerPow_U {x : LeveledPartitionParty N} (hx : Q x) (hf : Laws Q f) (ϑ : ℝ) :
    R.T.toNormSys.vol (R.T.pw (-ϑ) (R.U x)) = ϑ := by
  have := R.value (Sys.diag (fun _ : Unit => x) fun _ => ϑ) (Sys.valid_diag (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [Sys.diag, PP.Sub.span_unit] using this
private theorem vol_two {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toNormSys.vol (R.T.pw (-β) (R.U x) ⊔ R.T.pw (-β') (R.U x')) = f (Sys.two x β x' β') := by
  rw [← R.value _ (Sys.valid_two hx hx' β β'), PP.Sub.span_bool]
  exact congrArg _ (congrArg₂ _ (PP.Sub.col_one _).symm (PP.Sub.col_one _).symm)
theorem rel_U {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (hf : Laws Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.pw (-ϑ) (R.U x'))).toReal = f (Sys.pair x x' ϑ) - ϑ := by
  have := R.vol_two hx hx' 0 ϑ
  rw [neg_zero, Closed.uniformizerPow_zero (R.mem x hx)] at this
  rw [Closed.toReal_rel (R.U_mem hx) (Closed.uniformizerPow_mem_L _ (R.U_mem hx')), this, R.vol_uniformizerPow_U hx' hf]
  rfl
private theorem valRel_U {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (hf : Laws Q f) (r : ℝ) :
    ValLat.rel (⟨_, R.U_mem hx⟩ : R.T.L Unit) (ShiftLat.shift r ⟨_, R.U_mem hx'⟩) = f (Sys.pair x x' r) - r := by
  have e : (ShiftLat.shift r ⟨_, R.U_mem hx'⟩ : R.T.L Unit) = ⟨_, Closed.uniformizerPow_mem_L (-r) (R.U_mem hx')⟩ :=
    Subtype.ext ((R.T.power_eq_shift (-r) ⟨_, R.U_mem hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := ValLat.modular (⟨_, R.U_mem hx⟩ : R.T.L Unit) ⟨_, Closed.uniformizerPow_mem_L (-r) (R.U_mem hx')⟩
  rw [← R.rel_U hx hx' hf, Closed.toReal_rel (R.U_mem hx) (Closed.uniformizerPow_mem_L _ (R.U_mem hx')), e, ValLat.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
private theorem integrableOn_valRel_U {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (hf : Laws Q f) {d : ℝ}
    (h : ∀ r, f (Sys.pair x x' r) - r ≤ normalExcess d r) : IntegrableOn (fun r =>
      ValLat.rel (⟨_, R.U_mem hx⟩ : R.T.L Unit) (ShiftLat.shift r ⟨_, R.U_mem hx'⟩)) (Set.Ioi 0) := by
  simp only [R.valRel_U hx hx' hf]
  refine integrableOn_of_le_normalExcess (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.le_pair hx hx' r)) h
  simp only [← R.rel_U hx hx' hf]
  exact ENNReal.toReal_mono (Closed.rel_L_ne_top (R.U_mem hx) (Closed.uniformizerPow_mem_L _ (R.U_mem hx')))
    (R.T.rel_anti_right _ (Closed.uniformizerPow_anti (neg_le_neg hr) (R.mem x' hx')))
include hQ in
theorem exists_pt' (hf : Laws Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → LeveledPartitionParty.OneChain I x x' →
      f (Sys.pair x x' ϑ) ≤ ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ) {x : LeveledPartitionParty N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toNormSys.vol (R.U x) = 0 := by
  have e : (ShiftLat.base : R.T.L Unit) = ⟨_, R.U_mem hQ.zero⟩ :=
    Subtype.ext ((PP.Sub.pow_unit _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.U_mem hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := Closed.uniformizerPow_anti (neg_nonpos.2 hs) (R.mem x hx)
    rwa [Closed.uniformizerPow_zero (R.mem x hx), R.T.power_eq_shift (-s) ⟨_, R.U_mem hx⟩, neg_neg] at this
  · exact e ▸ R.integrableOn_valRel_U hx hQ.zero hf fun r => (hQ.pair_zero_le hp hx r).1
  · exact e ▸ R.integrableOn_valRel_U hQ.zero hx hf fun r => (hQ.pair_zero_le hp hx r).2
  · simpa only [neg_zero, Closed.uniformizerPow_zero (R.mem x hx)] using R.vol_uniformizerPow_U hx hf 0
include hQ in
theorem exists_pt (h : IsModel Q J Δ) (hf : Under Q J f) {x : LeveledPartitionParty N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toNormSys.vol (R.U x) = 0 :=
  R.exists_pt' hQ hf.laws (hf.pair_le h) hx
include hQ in
private theorem vol_window_span {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toNormSys.vol (R.T.win φ (PP.Sub.span s.v fun i => R.T.pw (-s.β i) (R.U (s.x i)))) = f (s.win φ) := by
  rw [← R.value _ (Sys.valid_window hQ.zero hx φ), Closed.win, Closed.uniformizerPow_pow _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← PP.Sub.span_one, ← PP.Sub.span_fromCols]
  congr 2
  funext i
  cases i <;> simp [Sys.win, R.U_zero]
include hQ in
theorem vol_span_congr {κ₀ : Type} (x x' : κ₀ → LeveledPartitionParty N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = LeveledPartitionParty.zero ∧ x' a = LeveledPartitionParty.zero) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → κ₀) (β : κ → ℝ),
      HasUnits v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (hv : Onto v) (a : κ → κ₀) (β : κ → ℝ) :
    R.T.toNormSys.vol (PP.Sub.span v fun i => R.T.pw (c * β i) (R.U (x' (a i)))) =
      c * R.T.toNormSys.vol (PP.Sub.span v fun i => R.T.pw (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toNormSys.span_mem hv fun i => Closed.uniformizerPow_mem_L (β i) (R.U_mem (hx (a i)))
  have hL' := R.T.toNormSys.span_mem hv fun i => Closed.uniformizerPow_mem_L (c * β i) (R.U_mem (hx' (a i)))
  refine tendsto_nhds_unique ((Closed.tendsto_vol_window hL').comp (tendsto_id.const_mul_atTop hc))
    (((Closed.tendsto_vol_window hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.vol_window_span hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.vol_window_span hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (Sys.valid_window (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, Sys.win]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
theorem exists_act (hf : Laws Q f) :
    ∃ a : R.T.Act (GG N), ∀ (g : GG N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.exists_act _ R.gen
    (fun (g : GG N) (p : {x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α hv => by
      simpa only [one_mul] using R.vol_span_congr hQ (fun p : {x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, LeveledPartitionParty.move_zero _⟩ 1
        (fun v a β hv => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, hv⟩ g.2)
        one_pos v hv (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (Closed.uniformizerPow_zero (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [LeveledPartitionParty.move_zero]
      exact (Closed.uniformizerPow_zero (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t + p.2), Closed.uniformizerPow_add _ _ (R.mem _ p.1.2),
      fun g => Closed.uniformizerPow_add _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [Closed.uniformizerPow_zero (R.mem _ hx), Closed.uniformizerPow_zero (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)

section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : Sys N Unit Bool, s.Valid Q → (s.mulCol true q t).Valid Q → f (s.mulCol true q t) = f s)
include H
private theorem vol_sup_smul {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toNormSys.vol (R.T.pw (-β) (R.U x) ⊔ (R.T.pw (-(β' + t)) (R.U x')).smul q) =
      R.T.toNormSys.vol (R.T.pw (-β) (R.U x) ⊔ R.T.pw (-β') (R.U x')) := by
  have hs := Sys.valid_two hx hx' β β'
  have hs' : ((Sys.two x β x' β').mulCol true q t).Valid Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.vol_two hx hx', ← H _ hs hs', ← R.value _ hs', PP.Sub.span_bool, PP.Sub.smul_eq, ← PP.Sub.col_unit]
  simp [Sys.mulCol, Sys.two, PP.Sub.col_one]
include hQ
private theorem shifts_U {x : LeveledPartitionParty N} (hx : Q x) : R.T.Shifts q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.U_mem hx
  have hA := Closed.smul_mem_C q (R.T.power_mem_aux (-t) _ hC)
  have h₁ : (R.T.pw (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.vol_sup_smul H hx hx 0 0
    rw [neg_zero, zero_add, Closed.uniformizerPow_zero hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (Closed.eq_of_vol_le hL
      (R.T.map_sup_mem _ _ (Closed.uniformizerPow_mem_L _ hL) _ hL) le_sup_right e.le).ge
  have h₂ : R.U x ≤ (R.T.pw (-t) (R.U x)).smul q := Closed.le_of_le_window hC hA fun φ => by
    have e := R.vol_sup_smul H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, Closed.uniformizerPow_zero hC, R.U_zero, ← PP.Sub.pow_unit R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (Closed.eq_of_vol_le (Closed.window_mem_finiteVolume φ hA) (Closed.window_mem_finiteVolume φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [Closed.piPow_smul _ _ (R.T.power_mem_aux _ _ hC), ← Closed.uniformizerPow_add _ _ hC, add_neg_cancel, Closed.uniformizerPow_zero hC]
private theorem smul_eq_uniformizerPow {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.pw t S :=
  ((R.U_zero ▸ R.shifts_U hQ H hQ.zero : R.T.Shifts q t R.T.o).of_mem_C R.gen
    (fun p => (R.shifts_U hQ H p.1.2).pw p.2) hS).eq
end Scalar
end VolumeRealization
theorem VolumeRealization.atPrime {ℓ : ℕ} (hℓ : ℓ.Prime) (R : VolumeRealization Q (Δ ℓ)) (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) :
    R.T.AtPrime ℓ :=
  Closed.atPrime_of_smul (fun _ hS => R.smul_eq_uniformizerPow hQ (fun s => h.towers.prime ℓ hℓ s true) hS) hℓ
theorem VolumeRealization.atZero (R : VolumeRealization Q J) (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) : R.T.AtZero := by
  intro ι _ _ S hS q hq
  rw [← PP.Sub.smul_eq, R.smul_eq_uniformizerPow hQ (fun s => h.unit s true q hq) hS, Closed.uniformizerPow_zero hS]
set_option linter.unusedVariables false in
theorem Under.sub_le (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) (hf : Under Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ) (x' : κ → LeveledPartitionParty N) (hs : s.Valid Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (Sys.pair (s.x i) (x' i) 0) := by
  have := hf.laws.mapAtoms_le (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.laws.two_comm (hx' i) (hs.1 i), hf.laws.two_eq_pair (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (Sys.valid_two (hs.1 i) (hx' i) _ _)

end AbcFoundations
