module

public import AbcConjecture.Foundations.Tiling.RaysInFrame
public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
public import AbcConjecture.Foundations.Preliminaries.Probability.Quadrant
import AbcConjecture.Foundations.Tiling.GaussianLevels.Level
import AbcConjecture.Foundations.HadamardValuedLattices.LevelFunctions.FiltrationOfLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.ChainParties

theorem integral_mul_normalPair (p q s : ℝ) : ∫ z, z.1 * z.2 ∂normalPair p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [integral_normalPair p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : HeightedRankFunction C R} {ρ : LengthRealization r} {c₀ : C} {r₀ : R}

theorem le_cut (ρ : LengthRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.cut k₀ γ c b :=
  (ρ.isGLB_cut k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem cut_le (ρ : LengthRealization r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.cut k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_cut k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : InFrame r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_plain (ρ : LengthRealization r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.one_eq hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.rel_sup_left, ρ.rel_one, one]

variable (W : Window ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem mass_eq_one (j : J) : W.N.mass = 1 := by
  rw [← FiniteLengthSystem.mass_eq, GaussianLevels.mass_window W le_sup_right, rel_plain h hc hr ρ j, ENNReal.toReal_one]

theorem isFil_cut (j : J) : IsFil fun b => W.read Unit (ρ.cut ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine LevelFunctions.isFil_of_law (fun _ _ hb => (W.read Unit).mono (ρ.cut_mono _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [GaussianLevels.val_read W (le_cut ρ _ _ _ _) (cut_le ρ _ (hc j) _ _), h.rel_cut hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [FiniteLengthSystem.mass_eq, mass_eq_one h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem length_cut_inf (a b : ℝ) : FiniteLengthSystem.lg (M := W.N) (W.read Unit (ρ.cut ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.cut ⟨r₀, 0⟩ (pc j') 0 b)) = normalCorner p q s a b := by
  rw [← GaussianLevels.read_inf W (le_cut ρ _ _ _ _) (cut_le ρ _ (hc j) _ _) (le_cut ρ _ _ _ _) (cut_le ρ _ (hc j') _ _),
    ← FiniteLengthSystem.val_eq_length, GaussianLevels.val_read W (le_inf (le_cut ρ _ _ _ _) (le_cut ρ _ _ _ _))
      (inf_le_left.trans (cut_le ρ _ (hc j) _ _)), h.rel_cut_inf hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem inner_eq_gram {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.cut ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.cut ⟨r₀, 0⟩ (pc j') 0 b)) : HCone.ip x y = G j j' := by
  have law : Fil.law2 x y = normalPair p q s := Fil.jointLaw_unique x y fun a b => by
    rw [normalPair_quadrant, hx, hy, FiniteLengthSystem.val_eq_length, length_cut_inf h hc hr W hp hq hs]
  rw [Fil.ip_eq_integral_law2, law, integral_mul_normalPair, hq]

end AbcFoundations.Tiling.ChainParties
