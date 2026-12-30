import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement
import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
import AbcConjecture.Foundations.WittJets.ExactJets.Words.Pullback

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace NormalOf

private theorem tendsto_real_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem law_eq_of_near {L : Type} [RkLat L] {y : Fil L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : Fil L, x.law = G ∧ Near x y δ) : y.law = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine Fil.law_unique y fun a => le_antisymm ?_ ?_
  · rw [← Fil.law_Ici]
    refine ge_of_tendsto' (tendsto_real_Ici y.law a) fun k => ?_
    obtain ⟨x, hx, near⟩ := h _ (pos k)
    rw [← hx, Fil.law_Ici, Fil.law_Ici]
    exact Fil.val_mono (near.1 a)
  · refine ge_of_tendsto' (tendsto_real_Ici G a) fun k => ?_
    obtain ⟨x, hx, near⟩ := h _ (pos k)
    rw [← hx, Fil.law_Ici]
    exact Fil.val_mono (near.2 a)

private theorem nrm_eq_of_near {L : Type} [RkLat L] {y : Fil L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : Fil L, nrm x = s ∧ Near x y δ) : nrm y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(mass L) + 1 := by positivity
  obtain ⟨x, hx, near⟩ := h (ε / (√(mass L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(mass L) + 1) * √(mass L) :=
    Fil.dist_le_of_le (div_pos hε root).le (fun a => near.1 a) fun a => near.2 a
  have small : ε / (√(mass L) + 1) * √(mass L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (mass L)]
  rw [Real.dist_eq, ← hx, HCone.nrm, HCone.nrm]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem isFrame_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (Witt p)) := by
  have rows : (fun α l => ((1 : Matrix σ σ (Witt p)) α l).coeff 0) = fun α => Pi.basisFun (JetTheory.Kb p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold IsFrame
  rw [rows]
  exact (Pi.basisFun (JetTheory.Kb p) σ).linearIndependent

end NormalOf

open NormalOf in
theorem normalOf : NormalOf := by
  intro _ p _ _ W n ζ ξ κ _ _ hex hrule htr A σ _ _ _ Z w a hZ hw
  classical
  obtain ⟨E, hE, hnear⟩ := htr (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) hZ hw
    fun _ => isFrame_one
  have base := hrule.base E a hE
  have near : ∀ δ > 0, ∃ x : W.M.F, (x.law = (ζ E a).law ∧ nrm x = nrm (ζ E a)) ∧ Near x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := hnear δ hδ
    refine ⟨homFiltration hΦ (ζ E a), ⟨FiniteLengthSystem.law_mapFiltration _ _ _, WittJets.norm_mapFiltration₃ _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold WittJets.Normal at hn ⊢
  rw [law_eq_of_near fun δ hδ => (near δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    nrm_eq_of_near fun δ hδ => (near δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
