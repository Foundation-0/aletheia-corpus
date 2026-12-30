module

public import AbcConjecture.Foundations.JetTheory.WindowJets.Defs
public import AbcConjecture.Foundations.JetTheory.Jets
import AbcConjecture.Foundations.JetTheory.WindowJets.ProductOfCones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard WindowJets
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, Par p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l')
  (T : ∀ l : Λ, Window D n η l)
include h hd

omit h hd in
private def jets [NeZero p] (h : Wins p η Λ) (hp : 3 ≤ p) : Jets W n η Λ where
  comb := comb T
  comb_add _ a b hE := many_add T h hE a b
  comb_smul E t a _ := by
    rw [comb, comb, smul_finsetBoxSum]
    exact finsetBoxSum_congr₃ fun α _ => comb_smul T t _ _
  gram _ a b hE := many_gram T h hE a b
  sub _ i _ hE ha := many_sub T h hE i ha
  equi E a g hE := by
    rw [comb, renaming_smul_finsetBoxSum]
    exact finsetBoxSum_congr₃ fun α _ => (isNormalPoint_jet_comb T h _).eqv g _ ((unif_pi_iff.1 hE).1 α)
  modp _ _ _ _ _ e := finsetBoxSum_congr₃ fun α _ => comb_mod T _ (e α)
  shear _ a _ _ β χ i e hE ha := many_shear T h hE a β χ i e ha
  shift_invariant E Z κ a ϱ hE ind ha := by
    rw [comb_unit_type, comb_unit_type]
    exact shift_box_eq (isNormalPoint_jet_comb T h _).eqv (comb_le_F T h _ ha) hE ind κ
  mass E a hE := by rw [comb_unit_type, mass_comb T hE h]
  mass' E Z a hE ind := by
    have x := cone_sub hE h (comb_mem T E fun q => a ((), q))
    have prod := N_prod_var ind x.1 (inInvariantPolarCone_variableFiltration hE.1) (cone_sub hE h ((flat_cone T hE h).box _ (comb_mem T E _) _
      (top_mem T E))).1 x.2 (fix_varFiltration hE.1) (cone_fix Z).1.zero (fix_varFiltration ind.2.1)
    rw [comb_unit_type, (varFiltration_pair ind).1, ← mass_comb T hE h fun q => a ((), q)]
    simpa using prod.2.1
  inX _ _ _ _ := LeveledPartitionPartyModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := many_prod T h hE ind a b hy.2 hy'.2
  pos E Z a y hE hZ hy := by
    rw [comb_unit_type]
    exact inner_nonneg_of_le_self (isNormalPoint_jet_comb T h _) (flat_comb T h _) hE (hy.2.inPlus hZ)
  moment _ a k hE := subGaussian_jetCombination T h hE hp a k
  modulusOfContinuity E E' a ϱ hE hE' ha := by
    rw [comb_unit_type, comb_unit_type]
    simpa using Mod (isNormalPoint_jet_comb T h _).eqv (le_iff.1 (comb_le_F T h _ ha)) hE hE'
  mean _ a hE := (inInvariantPolarCone_jetCombination T h hE a).1.mean
  unit _ _ β hE := finsetBoxSum_congr₃ fun α _ => comb_unit T _ (β α) ((unif_pi_iff.1 hE).1 α)

omit h hd in
private theorem phi_eq [NeZero p] (h : Wins p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif (pair E₁ E₂)) (s : OnePoint (ZMod p)) :
    (jets T h hp).Phi l j E₁ E₂ s = lab ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (unif_line hE s).1
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 line
  have two : Unif fun ω α => ![planeLine E₁ E₂ s, colineVar E₁ E₂ s] α ω := by
    convert line.comp (balanced_equiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (jets T h hp).Phi l j E₁ E₂ s = comb T ![planeLine E₁ E₂ s, colineVar E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, many_two T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, finsetBoxSum_empty₃,
    box_zero, lab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [comb_single T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).G_zero, ← comb_zero T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [comb_single T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem jets_curveNorms [NeZero p] (h : Wins p η Λ) (hp : 3 ≤ p) : (jets T h hp).CurveNorms := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have lo0 : 0 ≤ lo η l := mul_nonneg (by linarith [par.l2]) (by linarith [par.η4])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have J6 := (T l).curve_mix_estimate j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.wd_le.2.2, par.η4])
  have one : mix ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [mix]
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 (unif_line hE s).1
  have top := (T l).GWindowIsNormalPoint (j + 1) j.2
  have low := (T l).GWindowIsNormalPoint j j.2.le
  have norm : nrm (lab ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * wd η := by
    rw [lab, nrm_box_sq, N_var ind (top.inN _ h₁) (top.eqv.fix h₁) (low.eqv.fix h₂),
      ((T l).G_mass _ j.2 _ h₁).2, ((T l).G_mass _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, nrm_smul, mul_pow, norm, Real.coe_toNNReal _ lo0, NNReal.coe_one, mul_one, smul_smul] at J6
  simp only [phi_eq T h hp l j hE]
  exact ⟨J6.1.trans (by ring), J6.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem exists_jets_dense [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : Jets W n η Λ, 𝒥.CurveNorms ∧
    ∀ (l : Λ) (j : Fin n) E, Unif E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨jets T ⟨h, hd⟩ (by omega), jets_curveNorms T _ _, fun l j E hE => ?_⟩
  simp only [jets]
  rw [comb_unit_type, comb_single T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end AbcFoundations.JetTheory
