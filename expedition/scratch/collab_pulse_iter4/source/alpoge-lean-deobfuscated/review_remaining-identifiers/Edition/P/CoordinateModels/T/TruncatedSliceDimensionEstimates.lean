/- Reading edition
Proves the slice map preserves meets above the base, counts indices via weighted lattice
points, and bounds slice dimensions relative to the relative mass uniformly for small ε
under general position.
-/

module

public import P.CoordinateModels.A.AffineWeightedSystemMassBounds
import P.CoordinateModels.M.MatrixImageDimensionGains

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ)
theorem slice_inf (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.CoordPolynomial S.P ≤ Z') :
    S.blockRelationSpace t (Z ⊓ Z') = S.blockRelationSpace t Z ⊓ S.blockRelationSpace t Z' := by
  unfold blockRelationSpace
  rw [S.m.lift_inf Z Z' (S.baseKernel_le_exceptional.trans h),
    (LatticePointCounting.matrix_map_comap_gc S.monomialActionMatrix).u_inf, inf_inf_distrib_left]
theorem card_layeredIndex_eq_ncard_points : (Fintype.card (LayeredIndex S.p dep S.P.N) : ℝ) =
    (weightedSimplexIndices (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := LayeredIndex S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => LatticePointCounting.mem_period_points_zero_iff.symm)]

private theorem GeneralPosition2.constant_nonneg {S : AffineWeightedSystem dep} {t : WittPolynomials.CoordIndex dep → ℕ} {C₀ : ℝ}
    (h : S.GeneralPosition2 t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem dim_lift_bounds {Z : S.Ω.Sub Unit} (h : S.X.CoordPolynomial S.P ≤ Z) :
    size2 (Z ⊓ S.X.M S.P) - size2 (S.X.baseKernel S.P) ≤ size2 (S.m.lift Z) ∧
      size2 (S.m.lift Z) ≤ size2 (Z ⊓ S.X.M S.P) - size2 (S.X.baseKernel S.P) + 2 * S.P.ε * S.X.relativeMass S.P := by
  have hK := inf_eq_right.2 (S.baseKernel_le_exceptional.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.eight_le_delta] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (WittPolynomials.CoordIndex dep)))
  refine ⟨hK ▸ S.m.lowerBound5 Z, (hK ▸ S.m.upperBound5 Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [LatticePointCounting.epsilon_le_one S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.box_mass_le_twice_relativeMass hr hε]

private theorem relativeDimensionGain_eq_sub : S.X.relativeMass S.P = size2 (S.X.M S.P) - size2 (S.X.CoordPolynomial S.P) := by
  rw [GeometricPoint2.relativeMass, ValuedLattice.rel, inf_eq_right.2 S.exceptional_le_main]; rfl
end AffineWeightedSystem

theorem total_layout_size_le (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GeneralPosition2 t C₀ →
    |Fintype.card (LayeredIndex S.p dep S.P.N) * size2 (S.leadingCoefficientSpace t) - S.X.relativeMass S.P| ≤
      C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, count⟩ := LatticePointCounting.exists_lattice_count_two_sided dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittPolynomials.CoordIndex dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.card_layeredIndex_eq_ncard_points, abs_of_nonneg ht.constant_nonneg]
  set V := volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)
  set b := (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ)
  set g := size2 (S.leadingCoefficientSpace t)
  have hg : 0 ≤ g := dim_bot (M := S.m.N) (ι := Unit) ▸ dim_strictMono.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.relativeMass_simplex_error
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := LatticePointCounting.epsilon_le_one S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.constant_nonneg
  have e := mul_le_mul_of_nonneg_left (LatticePointCounting.base_volume_mass_le_two_rel S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem uniform_slice_sum_codim_bound (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GeneralPosition2 t C₀ →
    size2 (⊤ : S.m.N.Sub Unit) - size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.CoordPolynomial S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C, hC, count⟩ := LatticePointCounting.exists_shrunk_lattice_count_lower dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittPolynomials.CoordIndex dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.constant_nonneg]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (simplex (WittPolynomials.CoordIndex dep) S.P.N)
  set b := (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ)
  have hk : size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ size2 (S.leadingCoefficientSpace t) := dim_strictMono.monotone inf_le_left
  have hHigh := LatticePointCounting.lattice_count_dim_gap_add_le S t ht.high
  have top := (S.dim_lift_bounds (le_top : S.X.CoordPolynomial S.P ≤ ⊤)).2
  have low := (S.dim_lift_bounds le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.exceptional_le_main] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.relativeMass_simplex_error
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.constant_nonneg
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (LatticePointCounting.base_volume_mass_le_two_rel S) hε.le
  nlinarith [S.relativeDimensionGain_eq_sub, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.degreeScale * (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel)) by linarith [ht.ker]) c₂]

theorem uniform_slice_dim_error (dep : ι → ℕ) (C₀ : ℝ) : UniformForSmallEpsilon dep fun S C => ∀ t, S.GeneralPosition2 t C₀ → ∀ Z,
    S.X.CoordPolynomial S.P ≤ Z → Z ≤ S.X.M S.P →
    |size2 (S.blockRelationSpace t Z) - (size2 Z - size2 (S.X.CoordPolynomial S.P))| ≤ C * S.P.ε * S.X.relativeMass S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := total_layout_size_le dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, hBoundSpec⟩ := uniform_slice_sum_codim_bound dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have hRelation := LatticePointCounting.dim_sup_map_sub_eq S.monomialActionMatrix ((S.leadingCoefficientSpace t).pow _) (S.m.lift Z)
  rw [dim_pow] at hRelation
  have mono : size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.CoordPolynomial S.P) : S.m.N.Sub Unit) ≤
      size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    dim_strictMono.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := dim_strictMono.monotone
    (le_top : (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.dim_lift_bounds (le_top : S.X.CoordPolynomial S.P ≤ ⊤)
  have z := S.dim_lift_bounds hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := hBoundSpec S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.relativeMass_pos
  rw [abs_le, AffineWeightedSystem.blockRelationSpace]; constructor <;> nlinarith [S.relativeDimensionGain_eq_sub, top.1, top.2, z.1, z.2]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
