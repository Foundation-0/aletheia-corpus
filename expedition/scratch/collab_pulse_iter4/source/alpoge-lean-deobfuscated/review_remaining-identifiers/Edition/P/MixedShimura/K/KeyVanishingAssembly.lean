/- Reading edition
Combines the analytic toolkit, bound, lifting, uniformity and height lower bound
hypotheses to prove the key vanishing statement.
-/

import P.MixedShimura.D.DimensionCoordinatesOfSubvarieties
import P.MixedShimura.P.ProductCoordinatesAndAdmissibility
import P.MixedShimura.E.EliminationForProductLoci
import P.MixedShimura.C.ChainOfNormalSubalgebras

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual Le le_E_succ_of_Le le_E_one_of_Le le_E E_mono_index E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] MixedShimura2.co GrowthBounds.E
theorem keyVanishing (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hRelation3 : BoundedRelationPrimeExtension) (p1 : FrobeniusProjectiveFiltration.hMulBound6) (fx : GrowthBounds.IsTrivialOn) (bl' : CoordinateProductAndLevelCompatibility) (up : DimensionUltraproduct) (al : TranscendenceDegreeCompatibility)
    (low : DuplicationModelHeightLowerBound) : KeyVanishingStatement := by
  intro g r j M M' e R ω V L hWeightConst L' dimBound coordWeight hRAuxiliary hj a1 a2 a3 hIterAck4 hIterAck5 hIterAck6 eq a7 sV hVDep hPartition
  classical
  have hM := L'.good.grading_rep.1
  obtain ⟨⟨𝒯, hFamilySpec⟩, -⟩ := b.hDefMatrix g r M _ _ L.good
  obtain ⟨⟨hGood, hGoodAux2⟩, -⟩ := b.hDefMatrix (g * j) (r * j) M' _ _ (dimBound j le_rfl).good
  have hBlock := b.hMLeB2 g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM coordWeight
  obtain ⟨family, c₀, I, ind, hf⟩ := exists_chart_with_degree_bounds G hFamilySpec sV hVDep
  choose f f1 f2 hEval32 using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := boundedDegree_prod_nonzero (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).sub2 fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := MixedShimura2.ProjectiveTransfer.closed_subset_ambient sV.1
  have ex : ∃ n, ∃ 𝔩 τ, TorsionMatrixCompatibility 𝔩 τ ∧ V ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 τ) ∧ hFinMod 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.hMatrixInput g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.left_combined_of_linear_input l, fun y hy => mem_orbit_hull _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, hFindSpec, sampleDegrees⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.hBinaryInput _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, hkAddTwo, hKSpec, -, -, hKBound⟩ := exists_countable_closed_field s
  obtain ⟨A1, A2, hFirstBound, hSecondBound, hThirdBound⟩ := auxiliary_bounds_le_tower hRAuxiliary (μ := segmentProfile (Fintype.card (PreservesUpper g r M)) e) (by omega) a1 (family.trans hIterAck4) hIterAck5 a2 a3
  obtain ⟨layerSet, orthoSet, topGram, hLayerSpec⟩ := hPartition (segmentProfile (Fintype.card (PreservesUpper g r M)) e + j * complexDimension2 M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have hRMono := hRAuxiliary.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (le_E i ω)
  have hE1Iter := hLogHouseBound (hRMono.E 1) (u 1 hIterAck4)
  have hE1Ack := hLogHouseBound (hRMono.E 1) (u 1 hIterAck6)
  obtain ⟨C1, hC1Spec, hC1Bound⟩ := quadratic_bounds_le_tower ((hRMono.E 1).E 1) ((u 1 a1).trans (le_E 1 _)) ((u 1 (family.trans hIterAck4)).trans (le_E 1 _))
    ((u 1 hIterAck5).trans (le_E 1 _))
  have hEIter : E 1 R ≤ E 1 (E 1 (E 1 ω)) := GrowthBounds.E_mono 1 ((u 1 le_rfl).trans (le_E 1 _))
  have hFx := ZilberPink3.A.degree_bound_mono (ZilberPink3.A.hShiftPartition fx hFamilySpec sV (ω := ω + 2) (by omega) (ZilberPink3.A.CoordinateRelationDegreeBound.mono hVDep (by omega)))
    (hLogHouseBound hRMono (hIterAck4.trans a7)).1
  choose! Φ phiPrime hPeriodic using fun W (h : W ∈ orthoSet.toFinset.filter fun W => logDetDefect M' W + complexDimension2 M' W < (j * hFinMod 𝔩 τ₀ : ℕ)) =>
    have o := orthoSet.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim hRelation3 G.f.hAdmissibleChoice p1 (((hRMono.E 1).E 1).E 1) hM hBlock (eq.mono ((le_E 1 R).trans hEIter)) (A1.trans hEIter) hπ hι (c₀ := c₀) (I := I) hFx
      (ZilberPink3.A.degree_bound_mono (ZilberPink3.A.hShiftPartition fx hGoodAux2 o.1 (ω := ω + 2) (by omega) (ZilberPink3.A.CoordinateRelationDegreeBound.mono (hLayerSpec W o) (by omega)))
        (hLogHouseBound hRMono (hIterAck6.trans a7)).1) hE1Iter.2.1 hE1Iter.2.2 hE1Ack.2.2 C1 hC1Spec hC1Bound K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L hWeightConst L' dimBound coordWeight sV hKSpec hkAddTwo (closed_of_coeff_set_subset (Subfield.closure_le.2 hKBound) hs)
        (fun level τ x y => sampleDegrees.le.trans (Nat.find_min' ex ⟨level, τ, x, y, rfl⟩)) hp hi
      have scaled_C_zero_add_beta_le_C_zero_aux := sd_le_defect_add_dim G l (dimBound j le_rfl) (MixedShimura2.ProjectiveTransfer.closed_subset_ambient o.1.1) hW
      have cubic_constant_bound_le_n := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨hFilterSpec, hFilterBound⟩ := boundedDegree_prod_nonzero _ phiPrime
  have D1 := hErr ((((hRMono.E 1).E 1).E 1).E 2) (le_E 2 _) (c := (orthoSet.toFinset.filter
      fun W => logDetDefect M' W + complexDimension2 M' W < (j * hFinMod 𝔩 τ₀ : ℕ)).card) (by
      rw [E_comp, E_comp, E_comp]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ orthoSet).ge).trans topGram).trans (le_E _ _))
    (n := Fintype.card (PreservesUpper g r M)) (by rw [E_comp, E_comp, E_comp]; exact u _ hIterAck4) (e := e) (by rw [E_comp, E_comp, E_comp]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [E_comp, E_comp, E_comp, E_comp]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at hFilterSpec D1
  by_contra hn
  obtain ⟨p, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := chain_of_normal G l k b bl' al L L' dimBound hι n1 hFindSpec K (y := fun T i => F.embed2 (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.embed2 (co M) c₀ T (I i)) ≠ 0)
    (fun φ y1 y2 => by
      obtain ⟨hCubeAux, hDeltaFourth⟩ := boundedDegree_prod_nonzero (d := Fintype.card (PreservesUpper g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨y1.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at hCubeAux hDeltaFourth
      obtain ⟨Θ, t1, t2⟩ := (hCubeAux.sub2 fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, hTSub, hTCard, hTSpec⟩ := ind _ _ hCubeAux hDeltaFourth
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, hTSub, fun z => hTSpec ((t2 _).1 z hTCard)⟩, fun W hWidthBound periodVector3 cube_apply_eq_zero T' hScaleLe4 =>
        by_contra fun z => hc ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero, Θ, _, t1, ⟨T', hScaleLe4, z⟩, fun T z => ?_⟩⟩
      obtain ⟨hPremise, hNotConcl⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨hPremise, left_ne_zero_of_mul hNotConcl⟩, right_ne_zero_of_mul hNotConcl⟩) j le_rfl _ hFilterSpec hFilterBound
  have hStep := shiftedVertexProduct_mem_blockTest hRelation3 G.f.hAdmissibleChoice p1 (hRAuxiliary.E 1) hM hBlock (eq.mono (le_E 1 R)) A1 hπ hι (al.1 g r M M' L L' coordWeight) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ family))) _) A2 hFirstBound hSecondBound hThirdBound
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨hEval32 c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [E_comp] at hStep
  obtain ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero⟩ := exists_algebraic_specialization G k b (dimBound j le_rfl) K layerSet hStep
  have hScaleLe4 := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have hWMem : W ∈ orthoSet.toFinset.filter fun W => logDetDefect M' W + complexDimension2 M' W < (j * hFinMod 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨orthoSet.mem_toFinset.2 hWidthBound, by
      rw [Nat.mul_succ] at cubic_constant_bound_le_n
      generalize j * complexDimension2 M V = a at *
      generalize j * hFinMod 𝔩 τ₀ = c at *
      omega⟩
  exact scaled_C_zero_add_beta_le_C_zero_aux (Finset.prod_eq_zero hWMem (hPeriodic W hWMem p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) periodVector3))
end MixedShimura2.periodMatrix3
