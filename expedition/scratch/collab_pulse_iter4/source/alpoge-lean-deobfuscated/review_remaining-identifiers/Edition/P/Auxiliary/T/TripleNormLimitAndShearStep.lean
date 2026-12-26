/- Reading edition
Approximates a sheared configuration by a point whose defect gain is controlled by
depth-weighted Busemann slopes, and shows normalized norms of glued triples converge and
are 1-Lipschitz in each argument.
-/

module
public import P.Auxiliary.S.ShearSupportWitnessConstruction
import P.Auxiliary.L.LocalHeightComparisonInequalities

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
theorem busemannSlope_lower_bound (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) z (α γ : σ) w (𝔭 : Place2), α ≠ γ →
    R.JointBoxLaw Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.withinBounds R →
    InterlacingTails (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ levelProfile, R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (norm2 (S.K Z w) ^ 2 - (mass2 R.n S.κ (fun j => w (α, j)) -
          mass2 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.exists_geometric_base_change.busemannSlope 𝔭 x (S.exists_geometric_base_change.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hPrimeData hZMem hz hGamma hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
    linarith [Real.log_nonneg hIndexJ]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (mass2 R.n S.κ (fun j => w (α, j)) -
      mass2 R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (mass2 R.n S.κ (fun j => w (α, j)) -
      mass2 R.n S.κ fun j => w (γ, j)))).sqrt
  have hDepthScaledTendsto : Tendsto (fun k : ℕ => 𝔭.depth R * ((mass2 R.n S.κ (fun j => w (α, j)) -
      mass2 R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (mass2 R.n S.κ (fun j => w (α, j)) -
      mass2 R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (hDepthScaledTendsto.eventually (gt_mem_nhds
      e2))).exists
  have hDistTendstoZero : Tendsto (fun a => dist (S.K Z w) (S.truncate2 a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.tendsto_truncate2 (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.truncate2 a (S.K Z w)) *
      norm2 (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((hDistTendstoZero.const_mul ((k : ℝ) + 3)).mul_const (norm2 (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((hDistTendstoZero.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := BoundedRoots.exists_near_tripleForm_busemannSlope_bound (S := S) hn hPrimeData hZMem hz' hGamma hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem exists_range_of_rep {x : S.ambientCone} {y : ℕ → S.A.M.F} (h : S.DegreeCompatible y x) (i : ℕ) : ∃ ρ,
    LocalModels.IsIntegerStep (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem norm_triple_glue_lipschitz_bounds {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, LocalModels.IsIntegerStep a ρ) (hb : ∃ ρ,
    LocalModels.IsIntegerStep b ρ)
    (hc : ∃ ρ, LocalModels.IsIntegerStep c ρ) (ha' : ∃ ρ, LocalModels.IsIntegerStep a' ρ) (hb' : ∃ ρ, LocalModels.IsIntegerStep b' ρ)
    (hc' : ∃ ρ, LocalModels.IsIntegerStep c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    MetricCone.norm2 (S.degree_blockSum_ge a b c) / l - MetricCone.norm2 (S.degree_blockSum_ge a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    MetricCone.norm2 (S.degree_blockSum_ge a b c) / l ≤ MetricCone.norm2 a / l + MetricCone.norm2 b / l + MetricCone.norm2 c / l := by
  have hTripleIntegerSteps : ∀ {u v t : S.A.M.F}, (∃ ρ, LocalModels.IsIntegerStep u ρ) → (∃ ρ, LocalModels.IsIntegerStep v ρ) → (∃ ρ,
      LocalModels.IsIntegerStep t ρ) →
      ∀ e : Fin 3, ∃ ρ, LocalModels.IsIntegerStep (![u, v, t] e) ρ := fun hu hVStep ht e => by
    fin_cases e
    exacts [hu, hVStep, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := dist_and_norm_gluedFiber_le S.A.mass standardThreePoints_injective (hTripleIntegerSteps ha hb hc) (hTripleIntegerSteps ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have degree_blockSum_ge := dist_triangle (genericFiberOrZero S.A.mass (zeroOneInfinity ℚ) ![a, b, c] (0, 1)) (genericFiberOrZero S.A.mass (zeroOneInfinity ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [MetricCone.norm2, FinitePlace2.degree_blockSum_ge]
  linarith

theorem tendsto_tripleNormLimit {x y z : S.X} {x' y' z'} (hx : S.DegreeCompatible x' x.1) (hy : S.DegreeCompatible y' y.1) (hz : S.DegreeCompatible z'
    z.1) :
    Tendsto (fun i => MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.tripleNormLimit x y z)) := by
  set f := fun i => MetricCone.norm2 (S.degree_blockSum_ge (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have hLamNonneg2 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have hModLoc := fun (u : S.X) i => S.exists_range_of_rep (S.rep_spec2 u) i
  have hEventuallyAbsBound : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (MetricCone.norm2 x.1 + 1) + (MetricCone.norm2 y.1 + 1) +
      (MetricCone.norm2 z.1 + 1) := by
    filter_upwards [(DegreeCompatible.tendsto_scaled_norm (S.rep_spec2 x)).1.eventually_le_const (lt_add_one _),
      (DegreeCompatible.tendsto_scaled_norm (S.rep_spec2 y)).1.eventually_le_const (lt_add_one _),
      (DegreeCompatible.tendsto_scaled_norm (S.rep_spec2 z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (normOf_nonneg _) (hLamNonneg2 i))]
    have := (S.norm_triple_glue_lipschitz_bounds (hModLoc x i) (hModLoc y i) (hModLoc z i) (hModLoc x i) (hModLoc y i) (hModLoc z i) (hLamNonneg2 i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.tripleNormLimit x y z)) := tendsto_ultrafilterLimit_of_bounded R.U hEventuallyAbsBound
  have hDistanceSumLimit : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((DegreeCompatible.tendsto_dist_ultraproduct hx (S.rep_spec2 x)).add (DegreeCompatible.tendsto_dist_ultraproduct hy (S.rep_spec2 y))).add
      (DegreeCompatible.tendsto_dist_ultraproduct hz (S.rep_spec2 z))
  have hScaledNormDiffTendsto : Tendsto (fun i => MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) hDistanceSumLimit
    have up := (S.norm_triple_glue_lipschitz_bounds (S.exists_range_of_rep hx i) (S.exists_range_of_rep hy i) (S.exists_range_of_rep hz i) (hModLoc x i) (hModLoc y
        i) (hModLoc z i)
      (hLamNonneg2 i)).1
    have down := (S.norm_triple_glue_lipschitz_bounds (hModLoc x i) (hModLoc y i) (hModLoc z i) (S.exists_range_of_rep hx i) (S.exists_range_of_rep hy i)
        (S.exists_range_of_rep hz i)
      (hLamNonneg2 i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using hScaledNormDiffTendsto.add lim
theorem tripleNormLimit_sub_le (x y z x' y' z' : S.X) : S.tripleNormLimit x y z - S.tripleNormLimit x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have hLamNonneg2 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have hModLoc := fun (u : S.X) i => S.exists_range_of_rep (S.rep_spec2 u) i
  have hDistanceSumLimit := ((DegreeCompatible.tendsto_dist_ultraproduct (S.rep_spec2 x) (S.rep_spec2 x')).add (DegreeCompatible.tendsto_dist_ultraproduct (S.rep_spec2 y)
    (S.rep_spec2 y'))).add (DegreeCompatible.tendsto_dist_ultraproduct (S.rep_spec2 z) (S.rep_spec2 z'))
  exact le_of_tendsto_of_tendsto' ((S.tendsto_tripleNormLimit (S.rep_spec2 x) (S.rep_spec2 y) (S.rep_spec2 z)).sub
    (S.tendsto_tripleNormLimit (S.rep_spec2 x') (S.rep_spec2 y') (S.rep_spec2 z'))) hDistanceSumLimit fun i =>
    (S.norm_triple_glue_lipschitz_bounds (hModLoc x i) (hModLoc y i) (hModLoc z i) (hModLoc x' i) (hModLoc y' i) (hModLoc z' i) (hLamNonneg2 i)).1
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
