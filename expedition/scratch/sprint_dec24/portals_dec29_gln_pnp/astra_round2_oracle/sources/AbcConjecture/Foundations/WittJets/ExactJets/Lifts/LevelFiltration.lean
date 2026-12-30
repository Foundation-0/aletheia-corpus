module
public import AbcConjecture.Foundations.JetTheory.WindowJets
import all AbcConjecture.Foundations.JetTheory.WindowJets
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel
import AbcConjecture.Foundations.JetTheory.WindowStep.Lifts

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.LevelWindow
open HCone Hadamard JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

open WindowStep in
theorem exists_window [W.IsDense] {D : Digits W} {η l : ℝ} (h : JetTheory.Par p η l) (T : Levels D η l) (n : ℕ) :
    ∃ T' : Window D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq near using T.step
  have hG := T.good
  have hf := fun j => (O j).lift_f h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (fOf (T.G j)).up n
    q j := (T.q j).up n
    G_zero E := by rw [T.zero]
    GWindowIsNormalPoint j hj := isNormalPoint_up hj (hG j).isNormalPoint₂
    G_mod j hj E E' := up_mod hj _
    G_unit j hj β E := unit_up hj (hG j).unit β
    G_le j j' := T.le_up h
    G_le_F j hj := up_le_varFiltration hj (hG j).isNormalPoint₂.eqv ((hG j).le_F h)
    G_mass j hj E hE := ⟨((hG j).read_up h hj).2.2.2.2.1 E hE, (hG j).nrm_sq h (unif_red hj hE)⟩
    G_near j hj := ((hG j).read_up h hj).2.2.2.2.2
    G_shift j hj L L' hL := by simpa only [one_smul] using lift_shift h (hG j) hj (hG' j) hL
    f_normalPoint j hj := isNormalPoint_up hj (hf j).isNormalPoint₂
    f_le_F j hj := up_le_varFiltration hj (hf j).isNormalPoint₂.eqv ((hG j).f_le_F h)
    f_nrm j hj E hE := ((hG j).f_mass h (unif_red hj hE)).2
    f_mod j hj E E' := up_mod hj _
    f_flat j hj := WindowStep.le_up hj ((hG j).f_flat h)
    f_shift j hj L L' hL := by simpa only [one_smul] using lift_shift h (hG j) hj (hf j) hL
    G_le_f j hj := WindowStep.le_up hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    q_normalPoint j hj := isNormalPoint_up hj (hq j).isNormalPoint₂
    q_mod j hj E E' := up_mod hj _
    q_unit j hj β E := unit_up hj (fun β _ => (hq j).unit h (hG j) β) β
    q_flat j hj := WindowStep.le_up hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    q_le j hj := le_F_up hj (hq j).isNormalPoint₂.eqv (hq j).le
    q_nrm j hj E hE := nrm_q_le h (hG j) (hq j) hj.le (unif_red hj hE)
    q_shift j hj L L' := lift_shift h (hG j) hj (hq j)
    mix_normalPoint j hj α := mix_normalPoint h (hG j) hj (hG' j)
    innerMixture j hj α hα α' hα' E := inner_mix_mix h (hG j) hj (hG' j) hα hα'
    mix_shift j hj α hα L L' := mix_shift h (hG j) hj (hG' j) hα
    subG j hj α hα E E' := subGaussian₂ h (hG j) hj (hG' j) (hq j) hα
    curve_cut_eq j hj x hx E₁ E₂ := curve_cut_eq h (hG j) hj (hG' j) (hq j) hx
    meet_near_jet j hj ρ hρ := meet_near_jet h (hG j) hj (hq j) hρ (near j ρ hρ)
    proj_shift_eq j hj c ϱ hϱ E E' := proj_shift_up h (hG j) hj hϱ
    curve_mix_estimate j hj α hα C E₁ E₂ s := curve_mix_estimate h (hG j) hj (hG' j) hα C s
    curve_q_near j hj C E₁ E₂ s := curve_q_near h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end AbcFoundations.WittJets.LevelWindow
