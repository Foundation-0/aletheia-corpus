/- Reading edition
Proves a Galois connection between matrix images and preimages of subsystems, dimension
inequalities for images, and lower bounds on dimensions of combined monomial images
counted by lattice points in a shrunken simplex.
-/

module

public import P.CoordinateModels.L.LatticePointCountingInSimplex

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
open FiniteRankModel SubmoduleModel

section StrictMeasuredSystem
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_map_comap_gc (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) :
    GaloisConnection (Sub.mapEndMatrix t : M.Sub ι → M.Sub κ) (Sub.comapEndMatrix t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem dim_map_add_dim_le_of_le_ker (f : M.toSubmoduleModel.endomorphismAlgebra) {A F : M.Sub ι} (h : F ≤ Sub.comapEnd f ⊥) :
    size2 (A.mapEnd f : M.Sub ι) + size2 F ≤ size2 (A ⊔ F) := by
  have h₁ := dim_eq_endo_add_ker f (A ⊔ F)
  have h₂ := dim_strictMono.monotone ((Sub.gc_mapEnd_comapEnd f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := dim_strictMono.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.comapEnd f ⊥)
  linarith

theorem dim_sup_map_sub_eq (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub ι) (B : M.Sub κ) :
    size2 (A.mapEndMatrix t ⊔ B : M.Sub κ) - size2 B = size2 A - size2 (A ⊓ B.comapEndMatrix t) := by
  have h := congrArg ENNReal.toReal (MeasuredSystem.rel_sup_map_end_matrix_eq_comap _ t A B)
  rwa [rel_toReal, rel_toReal, ValuedLattice.rel, ValuedLattice.rel, inf_eq_right.2 le_sup_right] at h

theorem map_entry_le_pow_matrix_map (t : Matrix Unit ι M.toSubmoduleModel.endomorphismAlgebra) (U : M.Sub Unit) (i : ι) :
    U.mapEnd (t () i) ≤ (U.pow ι).mapEndMatrix t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.mem_step_iff_fixed.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [endMatrixAction_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end StrictMeasuredSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep)
  (t : WittPolynomials.CoordIndex dep → ℕ)

theorem leading_space_map_eq (f : S.m.N.toSubmoduleModel.endomorphismAlgebra) :
    (S.leadingCoefficientSpace t).mapEnd f = Sub.mapEnd (f * S.m.a.G.prob (S.degreeBlock t)) ⊤ :=
  (Sub.mapEnd_mul f _ ⊤).symm

theorem dim_gap_le_dim_shifted_map {a : WittPolynomials.WittMultiIndex dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤
      size2 (((S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))).mapEnd
        (S.m.a.G.prob (S.degreeBlock (t + a)))) := by
  rw [← Sub.mapEnd_mul, leading_space_map_eq, S.rho_leading_block_eq_mu, ← leading_space_map_eq]
  have h₁ := dim_eq_endo_add_ker (S.h.μ (MvPolynomial.monomial a 1)) (S.leadingCoefficientSpace t)
  have h₂ := dim_strictMono.monotone (inf_le_inf_left (S.leadingCoefficientSpace t) (S.mu_monomial_kernel_le_top_kernel h))
  linarith

theorem card_mul_dim_gap_le_dim_sup (𝒜 : Finset (WittPolynomials.WittMultiIndex dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    𝒜.card * (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel)) ≤
      size2 (𝒜.sup fun a => (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WittPolynomials.affineHeight2 S.p) with
  | empty => simp [dim_bot]
  | x_2 => infer_instance
  | insert a 𝒜 ha hBelowFind ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (dim_map_add_dim_le_of_le_ker (S.m.a.G.prob (S.degreeBlock (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.gc_mapEnd_comapEnd _ _ _).1 (by rw [← Sub.mapEnd_mul, leading_space_map_eq,
        S.rho_block_zero_of_ne_height_le (by rintro rfl; exact ha ha') (hBelowFind a' ha') t, Sub.mapEnd_zero])))
    linarith [dim_gap_le_dim_shifted_map S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem monomial_map_le_low_weight (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WittPolynomials.WittMultiIndex dep}
    (ha : WittPolynomials.dualIndexWeight S.p 1 a <
      S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) :
    (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.sub2 {d | ∑ β, S.relativeDimensionGain d β < S.P.N - 2 * Fintype.card (WittPolynomials.CoordIndex dep)} := by
  refine (S.rho_monomial_map_le_weight_blocks a t).trans (S.m.a.G.sub_mono_on_support fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.relativeDimensionGain d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.mem_degreeBlock_iff_scaledDegree.1 hd) β).2
      have h₂ := (div_le_one (by linarith [one_le_prime_pow S β])).2 (one_le_prime_pow S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← weighted_degree_one_eq_sum, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.eight_le_delta)]

theorem lattice_count_dim_gap_add_le (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (weightedSimplexIndices (fun β : WittPolynomials.CoordIndex dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ)).ncard *
        (size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel)) + size2 (S.m.lift (S.X.CoordPolynomial S.P)) ≤
      size2 (((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix ⊔ S.m.lift (S.X.CoordPolynomial S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.eight_le_delta, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep))]
  have fin := finite_weighted_region_indices (fun β => one_le_prime_pow S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (weightedSimplex_coord_bounds _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.sizeCeiling : ℝ) := Nat.le_ceil _
    have hp := one_le_prime_pow S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.sizeCeiling by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => mem_period_points_zero_iff.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.leadingCoefficientSpace t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.leadingCoefficientSpace t).pow _).mapEndMatrix S.monomialActionMatrix := Finset.sup_le fun a ha =>
    map_entry_le_pow_matrix_map S.monomialActionMatrix _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => monomial_map_le_low_weight S t ht (deg a ha))
    S.lift_exceptional_le_high_degrees).trans ((S.m.a.G.sub_inter _ _).symm.le.trans ((S.m.a.G.sub_mono_on_support fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.sub_empty.le)))
  have h₁ := dim_sup_add_dim_inf F (S.m.lift (S.X.CoordPolynomial S.P))
  have h₂ := dim_strictMono.monotone (sup_le_sup_right inside (S.m.lift (S.X.CoordPolynomial S.P)))
  have h₃ := card_mul_dim_gap_le_dim_sup S t _ low
  rw [meet, dim_bot] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.LatticePointCounting
