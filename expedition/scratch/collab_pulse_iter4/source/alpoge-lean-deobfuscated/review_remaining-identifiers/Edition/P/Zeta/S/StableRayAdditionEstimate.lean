/- Reading edition
Uses two-step stability and small Gram pairings to bound the change in a Busemann
increment when a scaled test filtration is added to a ray direction.
-/

module

public import P.Zeta.S.StablePointSubadditivityEstimates

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace BusemannSystem

variable (S : BusemannSystem 𝔏 X) {IsAdmissibleExtension : Set (Filtration2 𝔏)} {Y : Finset (Filtration2 𝔏)} {P : Finset (Filtration2 𝔏 × Filtration2 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem BoundedTensorSublattice.drop (hΛ : Λ ∈ S.baseSubmodule) (hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) (hL : IsBoundedTestFamily Y P r)
    (hRadiusCondition : AdmissibleSteps Y r' κ IsAdmissibleExtension) {A : ℝ≥0} {u z w : Filtration2 𝔏} (hAAux2 : A • u ∈ Y) (hu : HasZeroFirstMoment u)
    (hz : z ∈ IsAdmissibleExtension) (hw : HasZeroFirstMoment w) (hUpper4 : A • w ∈ IsAdmissibleExtension) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.busemannDifference Λ z (S.R Λ (A • (u ⊞₂ w))) - S.busemannDifference Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : Filtration2 𝔏, HasZeroFirstMoment p → HasZeroFirstMoment q → HasZeroFirstMoment (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := MetricCone.inner_box_left_of_compatible (Filtration2.const (1 : ℝ) : Filtration2 𝔏) p q
    have h2 := MetricCone.inner_box_left_of_compatible (Filtration2.const (-1 : ℝ) : Filtration2 𝔏) p q
    simp only [Filtration2.inner_const_left] at h1 h2
    unfold HasZeroFirstMoment at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨hScaling, -⟩ := hL
  obtain ⟨hScaledProperty, -⟩ := hScaling _ hAAux2
  obtain ⟨zVec, -, hzr, hZBound⟩ := hRadiusCondition z hz
  obtain ⟨uVec2, hUProperty, -, hUBound4⟩ := hRadiusCondition _ hUpper4
  have hr' : 0 ≤ r' := (MetricCone.normOf_nonneg z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.reachableWithin IsAdmissibleExtension Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, hUpper4, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.reachableWithin IsAdmissibleExtension Λ 2 := Or.inl hn1
  have hDoubleRMem : S.R (S.R Λ (A • w)) z ∈ S.reachableWithin IsAdmissibleExtension Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := hUProperty
  have hnB : S.R Λ (A • w) ∈ S.baseSubmodule := S.hRMemIndex Λ hΛ _ uVec2 a ha
  have hLower12 := (abs_le.mp (hUBound4 _ hAAux2)).1
  have hAbsGramLe2 : |pairing2 (A • u) z| ≤ κ := hZBound _ hAAux2
  have hg1 : S.busemannDifference (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.extensionBound _ hDoubleRMem _ hAAux2
    have h2 := S.hGramAddLe Λ hΛ (A • u) (A • w) hScaledProperty uVec2
    unfold busemannDifference at h1 ⊢
    linarith
  have hswap := S.reverse_increment_le_sqrt hnB hScaledProperty zVec hAbsGramLe2 hg1 (by linarith)
    (by linarith : norm2 z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have hAddKappaTwice : e + κ + κ = e + 2 * κ := by ring
  rw [hAddKappaTwice] at hswap
  have hGramEstimate := S.hGramAddLe _ hnB z (A • u) zVec hScaledProperty
  have hNegKappaLe : -κ ≤ pairing2 z (A • u) := by
    rw [MetricCone.inner_comm]
    exact (abs_le.mp hAbsGramLe2).1
  have hSmulAdd : A • (u ⊞₂ w) = A • u ⊞₂ A • w := MetricCone.smul_box A u w
  have hScaledPairLe : S.sectionMassDefect Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.extensionBound _ hn2 _ hAAux2
    unfold sectionMassDefect
    linarith
  have hScaledEstimate := S.dist_sq_ray_box_le_two_mul_defect hΛ hScaledProperty uVec2 ⟨a, ha⟩
  rw [← hSmulAdd] at hScaledEstimate
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.hRMemZ Λ hΛ
    rw [hSmulAdd]
    exact hcb _ _ hScaledProperty uVec2
  have hDoubleRMemZ : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.hRMemZ _ hnB _ hScaledProperty
  have hlip := S.mixed_difference_bound _ hm1 _ hDoubleRMemZ z 0 zVec Filtration2.first_moment_eq_zero2
  rw [S.b_zero _ hm1, S.b_zero _ hDoubleRMemZ, sub_zero, sub_zero] at hlip
  have hBAbsSubLe : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold busemannDifference at hswap ⊢
  rw [abs_le] at hBAbsSubLe ⊢
  constructor <;> linarith [hBAbsSubLe.1, hBAbsSubLe.2]

end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
