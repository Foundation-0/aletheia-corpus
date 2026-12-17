/- Reading edition
Establishes closure properties of centered elements and the norm triangle inequality, then
combines stability and admissibility hypotheses to bound relative Busemann values of box
sums along two-step forward closures.
-/

module

public import P.Zeta.S.StablePointExistenceByPotential

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace BusemannSystem

variable (S : BusemannSystem 𝔏 X) {IsAdmissibleExtension : Set (Filtration2 𝔏)} {Y : Finset (Filtration2 𝔏)} {P : Finset (Filtration2 𝔏 × Filtration2 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem isCentered_boxAdd {y z : Filtration2 𝔏} (hy : HasZeroFirstMoment y) (hz : HasZeroFirstMoment z) : HasZeroFirstMoment (y ⊞₂ z) := by
  unfold HasZeroFirstMoment at *
  rw [Filtration2.degree_box, hy, hz, add_zero]

theorem isCentered_zero : HasZeroFirstMoment (0 : Filtration2 𝔏) := by
  unfold HasZeroFirstMoment
  have h : (0 : Filtration2 𝔏) = (0 : ℝ≥0) • (0 : Filtration2 𝔏) := (MetricCone.zero_smul2 _).symm
  rw [h, Filtration2.degree_smul, NNReal.coe_zero, zero_mul]

theorem dist_zero_eq_norm3 (y : Filtration2 𝔏) : dist 0 y = norm2 y := by
  have h := MetricCone.dist_self_box (0 : Filtration2 𝔏) y
  rwa [MetricCone.zero_box] at h

theorem norm_boxAdd_le (y z : Filtration2 𝔏) : norm2 (y ⊞₂ z) ≤ norm2 y + norm2 z := by
  calc norm2 (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (dist_zero_eq_norm3 _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = norm2 y + norm2 z := by rw [dist_zero_eq_norm3, MetricCone.dist_self_box]

theorem abs_sub_b_le_norm_mul_dist2 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Filtration2 𝔏} (hy : HasZeroFirstMoment y) :
    |S.b y m - S.b y m'| ≤ norm2 y * dist m m' := by
  have h := S.mixed_difference_bound m hm m' hm' y 0 hy isCentered_zero
  rwa [S.b_zero m hm, S.b_zero m' hm', sub_zero, sub_zero, dist_comm,
    dist_zero_eq_norm3] at h

theorem R_mem_forwardClosure_two {z : Filtration2 𝔏} (hz : z ∈ IsAdmissibleExtension) : S.R Λ z ∈ S.reachableWithin IsAdmissibleExtension Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem R_R_mem_forwardClosure_two {w z : Filtration2 𝔏} (hw : w ∈ IsAdmissibleExtension) (hz : z ∈ IsAdmissibleExtension) :
    S.R (S.R Λ w) z ∈ S.reachableWithin IsAdmissibleExtension Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem BoundedTensorSublattice.dist_R_add_le_sqrt (hΛ : Λ ∈ S.baseSubmodule) (hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) (hL : IsBoundedTestFamily Y P r)
    (hRadiusCondition : AdmissibleSteps Y r' κ IsAdmissibleExtension) {A : ℝ≥0} {y u w : Filtration2 𝔏} (hp : (y, A • u) ∈ P)
    (hUpper4 : A • w ∈ IsAdmissibleExtension) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have hScaledMemY : A • u ∈ Y := (hL.2 _ hp).2.1
  have hScaledProperty : HasZeroFirstMoment (A • u) := (hL.1 _ hScaledMemY).1
  obtain ⟨uVec2, hScaledWitness, -, hip⟩ := hRadiusCondition _ hUpper4
  have h1 : S.busemannDifference Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.extensionBound _ (S.R_mem_forwardClosure_two hUpper4) _ hScaledMemY
  have h2 := hip _ hScaledMemY
  have h3 := neg_abs_le (pairing2 (A • u) (A • w))
  have hd : S.sectionMassDefect Λ (A • u) (A • w) ≤ e + κ := by
    unfold sectionMassDefect
    linarith
  have h4 := S.dist_sq_ray_box_le_two_mul_defect hΛ hScaledProperty uVec2 hScaledWitness
  rw [MetricCone.smul_box]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem BoundedTensorSublattice.sup2 (hΛ : Λ ∈ S.baseSubmodule) (hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) (hL : IsBoundedTestFamily Y P r)
    (hRadiusCondition : AdmissibleSteps Y r' κ IsAdmissibleExtension) {y z : Filtration2 𝔏} (hy : y ∈ Y) (hz : HasZeroFirstMoment z) (hzb : IsBoundedStep2 z)
    {t : ℝ≥0} (ht : 0 < t) (hTZAdmissible : t • z ∈ IsAdmissibleExtension) {m : X} (hm : m ∈ S.Z) :
    S.busemannDifference Λ y m + S.busemannDifference Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.busemannDifference Λ (y ⊞₂ z) m := by
  have hyc : HasZeroFirstMoment y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := hRadiusCondition _ hTZAdmissible
  have h := S.increment_box_ge_sub_defect hΛ hyc hz hzb hm ht
  have hg : S.busemannDifference Λ y (S.R Λ (t • z)) ≤ e := hst.extensionBound _ (S.R_mem_forwardClosure_two hTZAdmissible) y hy
  have hi := neg_abs_le (pairing2 y (t • z))
  have hInnerAtY := hip y hy
  have hDefectLe2 : S.sectionMassDefect Λ y (t • z) ≤ e + κ := by
    unfold sectionMassDefect
    linarith
  linarith

theorem BoundedTensorSublattice.abs_sub_le_of_box_perturbation (hΛ : Λ ∈ S.baseSubmodule) (hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) (hL : IsBoundedTestFamily Y P r)
    (hRadiusCondition : AdmissibleSteps Y r' κ IsAdmissibleExtension) {A : ℝ≥0} {y u w : Filtration2 𝔏} (hp : (y, A • u) ∈ P) (hu : HasZeroFirstMoment u)
    (hw : HasZeroFirstMoment w) (hUpper4 : A • w ∈ IsAdmissibleExtension) (hκ : 0 ≤ κ) :
    |S.busemannDifference Λ y (S.R Λ (A • (u ⊞₂ w))) - S.busemannDifference Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have hYMem12 : y ∈ Y := (hL.2 _ hp).1
  have hScaledMemY : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ hYMem12
  have hScaledProperty : HasZeroFirstMoment (A • u) := (hL.1 _ hScaledMemY).1
  obtain ⟨uVec2, ⟨a, ha⟩, -, -⟩ := hRadiusCondition _ hUpper4
  have hμ : S.R Λ (A • w) ∈ S.baseSubmodule := S.hRMemIndex Λ hΛ _ uVec2 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.hRMemZ Λ hΛ _ (isCentered_smul (isCentered_boxAdd hu hw) A)
  have hDoubleRMemZ2 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.hRMemZ _ hμ _ hScaledProperty
  have hd := hst.dist_R_add_le_sqrt S hΛ hL hRadiusCondition hp hUpper4
  have hlip := S.abs_sub_b_le_norm_mul_dist2 hn hDoubleRMemZ2 hyc
  have hr : 0 ≤ r := (MetricCone.normOf_nonneg _).trans hyr
  have hm : norm2 y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.hVariationBound _ (S.R_mem_forwardClosure_two hUpper4) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold busemannDifference
  rw [abs_le]
  constructor <;> linarith

theorem BoundedTensorSublattice.sub2 (hΛ : Λ ∈ S.baseSubmodule) (hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) (hL : IsBoundedTestFamily Y P r)
    (hRadiusCondition : AdmissibleSteps Y r' κ IsAdmissibleExtension) {A : ℝ≥0} {ρ : ℝ} {y u z w : Filtration2 𝔏} (hp : (y, A • u) ∈ P)
    (hu : HasZeroFirstMoment u) (hz : HasZeroFirstMoment z) (hzb : IsBoundedStep2 z) (hzρ : norm2 z ≤ ρ) (hw : HasZeroFirstMoment w)
    (hNormLeRho : norm2 w ≤ ρ) (hUpper4 : A • w ∈ IsAdmissibleExtension) {t : ℝ≥0} (ht : 0 < t) (hTZAdmissible : t • z ∈ IsAdmissibleExtension)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.busemannDifference Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.busemannDifference Λ y (S.R Λ (A • u)) + S.busemannDifference Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have hYMem12 : y ∈ Y := (hL.2 _ hp).1
  have hScaledMemY : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : IsBoundedStep2 (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ hYMem12
  obtain ⟨hScaledProperty, hScaledAux2⟩ := hL.1 _ hScaledMemY
  obtain ⟨uVec2, ⟨a, ha⟩, -, hInnerEstimate⟩ := hRadiusCondition _ hUpper4
  obtain ⟨hStableProperty, ⟨c, hc⟩, hStableAux, hStableConclusion⟩ := hRadiusCondition _ hTZAdmissible
  have hμ : S.R Λ (A • w) ∈ S.baseSubmodule := S.hRMemIndex Λ hΛ _ uVec2 a ha
  have hDoubleRMemSubset : S.R (S.R Λ (A • w)) (A • u) ∈ S.baseSubmodule := S.hRMemIndex _ hμ _ hScaledProperty a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.baseSubmodule := S.hRMemIndex _ hμ _ hStableProperty c hc
  have hLambdaMemZ : Λ ∈ S.Z := S.hIndexSubset hΛ
  have hDoubleRMemZ : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.hIndexSubset hDoubleRMemSubset
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.hRMemZ Λ hΛ _ (isCentered_smul (isCentered_boxAdd hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.hRMemZ _ hμ₂ _ hScaledProperty
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.hRMemZ _ hDoubleRMemSubset _ hStableProperty
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.hVariationBound _ (S.R_mem_forwardClosure_two hUpper4) _ hp)
  have hr : 0 ≤ r := (MetricCone.normOf_nonneg _).trans hyr
  have hr' : 0 ≤ r' := (MetricCone.normOf_nonneg _).trans hStableAux
  have hρ : 0 ≤ ρ := (MetricCone.normOf_nonneg _).trans hzρ
  have h1 := S.increment_box_ge_sub_defect hDoubleRMemSubset hyc hz hzb hLambdaMemZ ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = norm2 (A • u) + A * norm2 w := by
          rw [S.hDistREqNorm _ hμ _ hScaledProperty, S.hDistREqNorm Λ hΛ _ uVec2, MetricCone.normOf_smul A w]
      _ ≤ r + A * ρ := add_le_add hScaledAux2 (mul_le_mul_of_nonneg_left hNormLeRho A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have hNestedBoundLeEAddKappa : S.busemannDifference (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.busemannDifference Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.extensionBound _ (S.R_R_mem_forwardClosure_two hUpper4 hTZAdmissible) _ hScaledMemY
    have g2 := S.hGramAddLe Λ hΛ (A • u) (A • w) hScaledProperty uVec2
    have hScaledMemEstimate := hInnerEstimate _ hScaledMemY
    have hNegAbsLeGramUW := neg_abs_le (pairing2 (A • u) (A • w))
    unfold busemannDifference at g1 ⊢
    linarith
  have hNestedComparison := S.dist_rays_commute_le hμ hScaledProperty hStableProperty ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (hStableConclusion _ hScaledMemY) hNestedBoundLeEAddKappa (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at hNestedComparison
  have hDefectLe2 : S.sectionMassDefect (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.abs_sub_b_le_norm_mul_dist2 hq₂ hq₁ hyc)
    have hNormYDistTripleR : norm2 y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc norm2 y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr hNestedComparison dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have hAbsBDiffLeEpsilon : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.hVariationBound _ (S.R_R_mem_forwardClosure_two hUpper4 hTZAdmissible) _ hp
    have hDiffLeEps : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.hVariationBound _ (S.R_mem_forwardClosure_two hUpper4) _ hp
    have hNegAbsLeGramYZ := neg_abs_le (pairing2 y (t • z))
    have hStableAtFilter := hStableConclusion _ hYMem12
    have hBDiffBounds := abs_le.mp hAbsBDiffLeEpsilon
    have hCostBounds := abs_le.mp hDiffLeEps
    unfold sectionMassDefect busemannDifference
    linarith
  have hd := hst.dist_R_add_le_sqrt S hΛ hL hRadiusCondition hp hUpper4
  have m1 := abs_le.mp (S.abs_sub_b_le_norm_mul_dist2 hn hDoubleRMemZ (isCentered_boxAdd hyc hz))
  have hDoubleRBounds := abs_le.mp (S.abs_sub_b_le_norm_mul_dist2 hn hDoubleRMemZ hz)
  have hNormSumDistBound : norm2 (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((norm_boxAdd_le y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have hNormZDistBound : norm2 z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have hCombineSqrtTerms : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have hDiffLeEps : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.hVariationBound _ (S.R_mem_forwardClosure_two hUpper4) _ hp
  have hCostBounds := abs_le.mp hDiffLeEps
  unfold busemannDifference at h1 ⊢
  linarith

end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
