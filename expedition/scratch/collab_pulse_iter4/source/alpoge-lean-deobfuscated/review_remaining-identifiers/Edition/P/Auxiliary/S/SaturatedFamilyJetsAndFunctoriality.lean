/- Reading edition
For invertible g, proves jet size q * growthRate, truncation, polynomial stability,
and independent-row constraint limits. Tracks fibers (p nonzero for pull), jets,
growth rate, and degree under size-preserving maps, GL2 changes, and Frobenius pull.
-/

module

public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegree
import P.Auxiliary.P.PolynomialTruncationProducts
import P.Auxiliary.F.FrobeniusPullbackOfGradedFamilies

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace SaturatedFamily
variable (𝔟 otherFamily2 : SaturatedFamily M)
theorem jet_const (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).jets g q = productSub fun _ => S := PolynomialTruncation.jet_const hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem monotone_jet_truncated_images (q : ℕ) : Monotone fun e => ((𝔟.b e).comap2 (symPowMatrix g e)).map (trunc K q e) :=
  PolynomialTruncation.monotone_truncated_images (PolynomialTruncation.chart2 𝔟 hg) q
theorem val_jet (q : ℕ) : FiniteRankModel.relativeDimension (𝔟.jets g q) = q * 𝔟.growthRate := PolynomialTruncation.val_jet 𝔟 hg q
theorem map_first_coord_jet_eq_eval : (𝔟.jets g 1).map (coord2 K 1 0) = 𝔟.eval2 (firstRowKernelVector g) :=
    PolynomialTruncation.map_first_coord_jet_eq_eval 𝔟 hg
theorem map_trunc_jets {q q' : ℕ} (h : q ≤ q') : (𝔟.jets g q').map (trunc K q q') = 𝔟.jets g q :=
  PolynomialTruncation.map_trunc_truncatedFamily (PolynomialTruncation.chart2 𝔟 hg) h
theorem comap_X_pow_jets (q i : ℕ) : (𝔟.jets g (q + i)).comap2 (multMatrix (X ^ i) q (q + i)) = 𝔟.jets g q :=
  PolynomialTruncation.comap_X_pow_truncatedFamily (PolynomialTruncation.chart2 𝔟 hg) q i
theorem map_poly_jets_le (r : K[X]) (q : ℕ) : (𝔟.jets g q).map (multMatrix r q q) ≤ 𝔟.jets g q :=
  PolynomialTruncation.map_poly_truncatedFamily_le (PolynomialTruncation.chart2 𝔟 hg) r q
end
theorem jets_mono {𝔟 otherFamily2 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily2) (g : Matrix (Fin 2) (Fin 2) K)
    (q : ℕ) : 𝔟.jets g q ≤ otherFamily2.jets g q :=
  iSup_mono fun e => SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.comap_mono2 _ (h e))
theorem tendsto_dim_distinct_jet_constraints {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => FiniteRankModel.relativeDimension (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap2 (truncInvSymPow (g v) (q v) _)) -
      FiniteRankModel.relativeDimension (𝔟.b e)) atTop (𝓝 (∑ v, FiniteRankModel.relativeDimension (M := M) (𝔟.jets (g v) (q v) ⊓ Λ v))) :=
  PolynomialTruncation.tendsto_dim_distinct_jet_constraints 𝔟 q hg pairwise_first_rows_independent Λ

section
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A)
include hφ
theorem _root_.AuxiliaryTheory.LocalModels.dim_app_eq (ι : Type) [Fintype ι] (A : M.Sub ι) : FiniteRankModel.relativeDimension (M :=
    N) (φ.app ι A) = FiniteRankModel.relativeDimension A :=
  PolynomialTruncation.dim_app_eq φ hφ A
theorem eval_hom (p : K × K) : (𝔟.hom φ).eval2 p = φ.app Unit (𝔟.eval2 p) := by
  rw [eval2, eval2, PolynomialTruncation.app_iSup φ hφ]
  exact iSup_congr fun e => (φ.mapComm _ _).symm
theorem jets_hom (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).jets g q = φ.app (Fin q) (𝔟.jets g q) := by
  rw [jets, jets, PolynomialTruncation.app_iSup φ hφ]
  exact iSup_congr fun e => by rw [φ.mapComm, φ.comapComm]; rfl
theorem hom_growth_and_degree : (𝔟.hom φ).growthRate = 𝔟.growthRate ∧ ((𝔟.hom φ).HasFiniteDegree ↔
    𝔟.HasFiniteDegree) ∧ (𝔟.hom φ).degree4 = 𝔟.degree4 :=
  PolynomialTruncation.invariants_eq_of_values_eq fun e => PolynomialTruncation.dim_app_eq φ hφ (𝔟.b e)
end
theorem eval_change_coordinates (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.changeCoordinates γ).eval2 p = 𝔟.eval2 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => (SubmoduleModel.Sub.map_map2 _ _ _).trans (by rw [evalRow_mul_symPowMatrix])
theorem jets_change_coordinates (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.changeCoordinates γ).jets (g * γ) q = 𝔟.jets g q := by
  refine iSup_congr fun e => congrArg (SubmoduleModel.Sub.map _) ?_
  rw [symPowMatrix_mul, ← SubmoduleModel.Sub.comap_comap2]
  exact congrArg (SubmoduleModel.Sub.comap2 _) (PolynomialTruncation.comap_map_of_det_ne_zero
      (det_symPowMatrix_ne_zero γ.det_ne_zero e) _)
theorem change_coordinates_growth_and_degree (γ : GL (Fin 2) K) :
    (𝔟.changeCoordinates γ).growthRate = 𝔟.growthRate ∧ ((𝔟.changeCoordinates γ).HasFiniteDegree ↔
        𝔟.HasFiniteDegree) ∧ (𝔟.changeCoordinates γ).degree4 = 𝔟.degree4 :=
  PolynomialTruncation.invariants_eq_of_values_eq fun e => PolynomialTruncation.dim_map_of_comap_bot
      (PolynomialTruncation.comap_bot_of_det_ne_zero (det_symPowMatrix_ne_zero γ.det_ne_zero e)) _
theorem eval_pull (Λ : FrobeniusData K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).eval2 p = 𝔟.eval2 (Λ.φ p.1, Λ.φ p.2) :=
  PolynomialTruncation.generic_fiber_pull 𝔟 Λ hp
theorem pull_growth_and_degree (Λ : FrobeniusData K) :
    (𝔟.pull Λ).growthRate = 𝔟.growthRate ∧ ((𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree) ∧ (𝔟.pull Λ).degree4 = Λ.q * 𝔟.degree4 :=
  ⟨PolynomialTruncation.growthRate_pull 𝔟 Λ, PolynomialTruncation.hasFiniteDegree_pull_iff 𝔟 Λ,
      PolynomialTruncation.degree_pull 𝔟 Λ⟩
theorem jets_pull_chart (Λ : FrobeniusData K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).jets (chartMatrix s) n = GradedSubspaceFamily.pull Λ.q (𝔟.jets (chartMatrix (Λ.up 1 s))) n := by
  rw [PolynomialTruncation.chartMatrix_up_one, PolynomialTruncation.jets_pull_chart 𝔟 Λ (by simp [det_chartMatrix])]
end SaturatedFamily
end LocalModels
end AuxiliaryTheory
