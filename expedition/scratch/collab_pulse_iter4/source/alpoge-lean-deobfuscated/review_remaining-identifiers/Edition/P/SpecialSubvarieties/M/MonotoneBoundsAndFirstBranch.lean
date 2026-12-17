/- Reading edition
Proves that coefficient tests, Jacobi data, bounded representations and form families are
monotone in the bound, then assembles the first branch reduction.
-/

import P.SpecialSubvarieties.E.EquivariantWeightedFunctionAlgebra
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialSubvarieties.F.FactorialLevelDivisibility

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.EmbeddingCompatibility MixedShimura3.MixedDatum MvPolynomial
open MixedShimura2 (co hSignSq PreservesUpper)
open GrowthBounds (E Le ScaleAtLeast65536 le_E_succ_of_Le le_E_of_le)
open PureShimuraBounds2.B (tracedHeight)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem ModularFormData.mono {g r M a : ℕ} (h : ModularFormData g r M a b) : ModularFormData g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.tagCoordMap T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.cusp_of_orders_11223 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem coefficientSpace.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : coefficientSpace D t Λ a j b 𝒥) : coefficientSpace D t Λ a j b' 𝒥 :=
  ⟨h.holomorphic, h.law, h.low, fun y m => (h.cusp_of_orders_11223 y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem boundedWeightRepresentation.mono {e : CoordinateRankEmbedding D μ₀ r B 𝔲} (h : boundedWeightRepresentation e b) : boundedWeightRepresentation e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => PureShimuraBounds2.B.heightAtMost_mono (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem forms_mono {Γ} : formsLe2 D μ₀ Γ b ⊆ formsLe2 D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => PureShimuraBounds2.B.heightAtMost_mono ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem E_le_of_ground_relation {F k R} (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (l : k ≤ 999) : E k R ≤ F R := iterate_bound_step (m := 0) g b le_rfl l
theorem first_branch_reduction_holds (b1 : MixedShimura2.hBOne) (hOptimal8 : MixedShimura2.ProductCompatibilityStatement) : FirstBranchReduction := by
  rintro fs sc sr up F placeLabel n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hIsFormula cs ignoreExtra q0 ratMatrixToRealHom bal hBounds Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have hBoundSum : ScaleAtLeast65536 (R + M) := hBounds.large_level.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (hBounds.mono le_rfl le_self_add) ⟨GrowthBounds.E_mono 95 le_add_self, le_E_of_le 95 (hIsFormula.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hIsFormula cs ignoreExtra q0 ratMatrixToRealHom bal hBounds
  rw [GrowthBounds.E_comp] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (hBoundSum.E _) p (GrowthBounds.up p') (GrowthBounds.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R hIsFormula).mono (GrowthBounds.up (GrowthBounds.E_mono 3 le_self_add))) fs (sc.mono (GrowthBounds.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (b1 g' 0).2 g r M
  have hMemMap : ∀ μ ∈ hermitianDomain2 D μ₀, (show Siegel2.CoordinateFamily (g' + 0) from τ (e.σ μ).2) ∈ MixedShimura2.siegelBlockMatrices g' 0 := fun μ m =>
    ⟨(ms _ (point2 e m).2.1).1, ms _ (point2 e m).2.1⟩
  have ev : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ P, eval (stateAt (co M) (fun y => Siegel2.thetaConstantAtLevel M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (signMatrix e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : PreservesUpper g' 0 M, co M (show Siegel2.CoordinateFamily (g' + 0) from τ (e.σ μ).2) k = Siegel2.thetaConstantAtLevel M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((b1 g' 0).1 _ (hMemMap μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (point2 e m).1 _ (hMemMap μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have hMono := hBoundSum.mono (show _ ≤ δ + R + M by omega)
    exact (GrowthBounds.E_mono 2 (le_E_succ_of_Le (k := 1 + 95) hMono (.add (.pairSub (le_E_of_le _ (by omega))) (.pairSub (GrowthBounds.E_mono _ (by omega)))))).trans
      ((GrowthBounds.E_comp _ _ _).trans_le (E_le_of_ground_relation placeLabel hMono (by norm_num)))
  refine cut_out_of_separating_forms (D := D.trivialValue2) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (signMatrix e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((hOptimal8 g r g' 0).1 _ _).1.2 ⟨(point2 e m).1, hMemMap μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, forms_mono le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end ShimuraComponentBounds.IsProductDecomp
