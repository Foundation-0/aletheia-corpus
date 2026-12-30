module

public import AbcConjecture.Foundations.JetTheory.BlockGradings
public import AbcConjecture.Foundations.JetTheory.OrthogonalCopies.PowerFunctional

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard FiniteLengthSystem

theorem nonpos_of_le_sqrt {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]

theorem nrm_boxSum_of_orth {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, nrm (z i) = c)
    (h : ∀ N, ip (boxSum z N) (z N) = 0) (N : ℕ) : nrm (boxSum z N) = c * √N := by
  have sq : nrm (boxSum z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [boxSum]
    | succ N ih => rw [boxSum, nrm_box_sq, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (nrm_nonneg _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem IsCone.boxSum {𝒦 : Set X} (h : IsCone 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : boxSum z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction Ren X] [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem inInvariantPolarCone_of_orthogonal_copies {x : X} (g : ℕ → Ren) (h : ∀ N, ip (boxSum (fun i => g i • x) N) (g N • x) = 0) : InInvariantPolarCone x := by
  intro p hp
  refine nonpos_of_le_sqrt (D := nrm p * nrm x) fun N _ => ?_
  have hn : ∀ i, nrm (g i • x) = nrm x := fun i => by rw [nrm, ← g_zero (g i), _root_.dist_smul, nrm]
  have h₁ := sum_inner_le_inner_boxSum p (fun i => g i • x) N
  have h₂ : ∀ i, ip p (g i • x) = ip x p := fun i => by rw [← hp (g i), inner_smul_invariant, hp, coneInner_comm]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← nrm_boxSum_of_orth (nrm_nonneg x) hn h]
  exact h₁.trans ((le_abs_self _).trans (abs_coneInner_le _ _))

theorem nrm_boxSum_copies {I σ J} (h : CopiesOf ∅ I σ J) {x : X} (hN : InInvariantPolarCone x) (hx : LivesOn I x) {N : ℕ}
    (pos : 0 < N) : nrm (boxSum (fun i => σ i • x) N) ≤ nrm x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := mean_blk h (u := x) (by simpa using hx) pos
  rw [projLivesOn_empty hx, (inInvariantPolarCone_iff x).1 hN, ← nrm, sN, nrm_smul, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (nrm_nonneg _) (mul_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι : Type} [Fintype ι]

theorem mean_eq_zero_of_inInvariantPolarCone {x : W.M.F} (h : InInvariantPolarCone x) : x.mean = 0 := by
  have inv : ∀ c, IsRenamingInvariant (Fil.const c : W.M.F) := fun c g =>
    Fil.mapVal_const _ (W.act_length g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [coneInner_comm, Fil.inner_const_left] at h₁ h₂
  linarith

theorem sum_powerFunctional_le_boxSum (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, fv (z i) S ≤ fv (boxSum z N) S := by
  induction N with
  | zero =>
    have e : fAt (0 : W.M.F) S = 0 := funext fun a => by
      rw [fAt, Fil.zero_step]; split_ifs <;> simp [length_bot₂]
    simp [boxSum, fv, e]
  | succ N ih => rw [Finset.sum_range_succ, boxSum]; linarith [powerFunctional_add_le_box (boxSum z N) (z N) S]

theorem powerFunctional_smul_act (g : Ren) (x : W.M.F) (S : W.M.Sub ι) : fv (g • x) ((W.act.hom g).app ι S) = fv x S := by
  simp only [fv, fAt, W.smul_def, W.mv_step, ← PP.Hom.app_pow, ← PP.Hom.app_inf, W.act_length]

theorem livesOn_F {I : Finset Name} {x : LeveledPartitionParty Name} (h : x.IsOn I) : LivesOn I (W.F x) := fun g _ hg hd => by
  rw [W.smul_def, W.mv_F g ⟨I, h⟩, h.move_of_disjoint hg hd.symm]

theorem exists_finset_fixing_word {I : Finset Name} {S : W.M.Sub ι} (hS : PP.Word (stepsOff W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : Ren) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg hJ => congrArg (Fil.step · a) (livesOn_F hx g J hg hJ)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => PP.Hom.app_bot _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [PP.Hom.app_inf, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [PP.Hom.app_sup, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [PP.Hom.app_map, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [PP.Hom.app_comap, h.2 g J hg hd]⟩

theorem powerFunctional_nonpos_of_word {I : Finset Name} {x : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x) {S : W.M.Sub ι}
    (hS : PP.Word (stepsOff W I) ι S) : fv x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := exists_finset_fixing_word hS
  obtain ⟨σ, J, hσ, hJ⟩ := exists_copies (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := exists_powerFunctional_le S
  refine nonpos_of_le_sqrt (D := C * nrm x) fun N pos => ?_
  have e : ∀ i, fv (σ i • x) S = fv x S := fun i => by
    rw [← powerFunctional_smul_act (σ i) x S,
      fix (σ i) _ (hσ.exch i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (hJ i).symm⟩)]
  have h₁ := sum_powerFunctional_le_boxSum (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (nrm_boxSum_copies hσ hN hx pos) hC))

theorem powerFunctional_eq_zero_of_word {I : Finset Name} {x : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x)
    (ind : ∀ U ∈ stepsOff W I, ip (Fil.ind U) x = 0) {S : W.M.Sub ι} (hS : PP.Word (stepsOff W I) ι S) :
    fv x S = 0 :=
  powerFunctional_word_eq_zero (mean_eq_zero_of_inInvariantPolarCone hN) (fun _ _ _ h => powerFunctional_nonpos_of_word hN hx h) (fun U hU => by rw [powerFunctional_unit, ind U hU]) hS

theorem inner_eq_zero_of_steps₂ {I : Finset Name} {x y : W.M.F} (hN : InInvariantPolarCone x) (hx : LivesOn I x)
    (ind : ∀ U ∈ stepsOff W I, ip (Fil.ind U) x = 0) (hy : LivesOff W I y) : ip x y = 0 :=
  inner_eq_zero_of_words (mean_eq_zero_of_inInvariantPolarCone hN) (fun _ hS => powerFunctional_eq_zero_of_word hN hx ind hS) hy

theorem inner_ind_eq_mul_mean_of_indep {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, lg (U ⊓ x.step a) = lg U * lg (x.step a)) :
    ip (Fil.ind U) x = lg U * x.mean := by
  have top : lg (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.mean, ← Fil.inner_const_left, ← Fil.ind_top, Fil.inner_ind_eq_integral₂, Fil.inner_ind_eq_integral₂,
    ← integral_const_mul]
  simp only [val_eq_length, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end AbcFoundations.JetTheory
