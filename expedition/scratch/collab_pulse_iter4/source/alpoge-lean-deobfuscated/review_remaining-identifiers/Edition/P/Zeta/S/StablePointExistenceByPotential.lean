/- Reading edition
Defines admissible step sets and a weighted potential, shows every unstable point has a
two-step successor raising the potential, and iterates this to find a stable point with
polynomial step bounds.
-/

module

public import P.Analytic.T.ThreeModulePublicReexport
public import P.Zeta.F.ForwardClosureStepLemmas
public import P.Zeta.N.NumericalConditionsForIteration

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

def IsBoundedTestFamily (Y : Finset (Filtration2 𝔏)) (P : Finset (Filtration2 𝔏 × Filtration2 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, HasZeroFirstMoment y ∧ norm2 y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ IsBoundedStep2 p.2

def AdmissibleSteps (Y : Finset (Filtration2 𝔏)) (r' κ : ℝ) (IsAdmissibleExtension : Set (Filtration2 𝔏)) : Prop :=
  ∀ z ∈ IsAdmissibleExtension, HasZeroFirstMoment z ∧ IsBoundedStep2 z ∧ norm2 z ≤ r' ∧ ∀ y ∈ Y, |pairing2 y z| ≤ κ

namespace BusemannSystem

structure BoundedTensorSublattice (S : BusemannSystem 𝔏 X) (IsAdmissibleExtension : Set (Filtration2 𝔏)) (Y : Finset (Filtration2 𝔏))
    (P : Finset (Filtration2 𝔏 × Filtration2 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  extensionBound : ∀ μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2, ∀ y ∈ Y, S.busemannDifference Λ y μ ≤ e
  hVariationBound : ∀ μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open ZetaTheory.ScalarExtensionEquiv.BusemannSystem.ForwardClosureLemmas

variable (S : BusemannSystem 𝔏 X)

variable {Y : Finset (Filtration2 𝔏)} {P : Finset (Filtration2 𝔏 × Filtration2 𝔏)} {IsAdmissibleExtension : Set (Filtration2 𝔏)} {r r' κ : ℝ}

theorem neg_kappa_le_relBusemann_step (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) {n : X} (hn : n ∈ S.baseSubmodule) {y : Filtration2 𝔏} (hy : y ∈ Y)
    (hyc : HasZeroFirstMoment y) {z : Filtration2 𝔏} (hz : z ∈ IsAdmissibleExtension) : -κ ≤ S.busemannDifference n y (S.R n z) := by
  obtain ⟨hzDom, -, -, hzSpec14⟩ := hA z hz
  have h1 := S.hGramAddLe n hn y z hyc hzDom
  have h2 := (abs_le.mp (hzSpec14 y hy)).1
  simp only [busemannDifference]
  linarith

theorem neg_two_kappa_le_relBusemann_closure (hL : IsBoundedTestFamily Y P r) (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.baseSubmodule) {μ : X} (hμ : μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2) {y : Filtration2 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.busemannDifference Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases mem_forwardClosure_two S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [busemannDifference, sub_self]
    linarith
  · linarith [neg_kappa_le_relBusemann_step S hA hΛ hy hyc hz]
  · obtain ⟨hzDom, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.baseSubmodule := S.hRMemIndex Λ hΛ z hzDom a ha
    have h1 := neg_kappa_le_relBusemann_step S hA hΛ hy hyc hz
    have h2 := neg_kappa_le_relBusemann_step S hA hn1 hy hyc hw
    simp only [busemannDifference] at h1 h2 ⊢
    linarith

theorem dist_closure_le_two_r (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.baseSubmodule)
    {μ : X} (hμ : μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases mem_forwardClosure_two S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨hzDom, -, hzr, -⟩ := hA z hz
    rw [S.hDistREqNorm Λ hΛ z hzDom]
    linarith
  · obtain ⟨hzDom, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.baseSubmodule := S.hRMemIndex Λ hΛ z hzDom a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.hDistREqNorm _ hn1 w hwc, S.hDistREqNorm Λ hΛ z hzDom] at h
    linarith

theorem abs_pair_b_closure_sub_le (hL : IsBoundedTestFamily Y P r) (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.baseSubmodule) {μ : X} (hμ : μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2) {p : Filtration2 𝔏 × Filtration2 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have hBounds7 : ∀ z ∈ IsAdmissibleExtension, HasZeroFirstMoment z ∧ IsBoundedStep2 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.forwardClosure_subset_basepoints hBounds7 hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := abs_sub_b_le_norm_mul_dist2 S (S.hRMemZ μ hμB _ huc) (S.hRMemZ Λ hΛ _ huc) hyc
  have hd := (S.hNonexpansiveLeft μ hμB Λ hΛ _ huc).trans (dist_closure_le_two_r S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem b_ray_sub_error_le_b_iterated_ray (hL : IsBoundedTestFamily Y P r) (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.baseSubmodule) {p : Filtration2 𝔏 × Filtration2 𝔏} (hp : p ∈ P) {z : Filtration2 𝔏} (hz : z ∈ IsAdmissibleExtension) {e' : ℝ}
    (hOneLeE4 : S.busemannDifference n p.2 (S.R n z) ≤ e') (hEstimateAux5 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, hPointRelation⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨hzDom, hzb, hzr, hzSpec14⟩ := hA z hz
  have hnz : S.R n z ∈ S.baseSubmodule := by
    obtain ⟨a, ha⟩ := hzb
    exact S.hRMemIndex n hn z hzDom a ha
  have hRMem : S.R n p.2 ∈ S.baseSubmodule := by
    obtain ⟨a, ha⟩ := hPointRelation
    exact S.hRMemIndex n hn _ huc a ha
  have hd := S.dist_rays_commute_le hn huc hzDom hPointRelation hzb (hzSpec14 _ hu) hOneLeE4 hEstimateAux5 hzr hr'
  have hl := abs_sub_b_le_norm_mul_dist2 S (S.hRMemZ _ hnz _ huc) (S.hRMemZ _ hRMem _ hzDom) hyc
  have hPointEstimate := S.hGramAddLe _ hRMem p.1 z hyc hzDom
  have hip := (abs_le.mp (hzSpec14 _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem pair_b_closure_lower_bound (hL : IsBoundedTestFamily Y P r) (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (hTwoPowKappaLeW : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.baseSubmodule)
    (hS1 : ∀ μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2, ∀ y ∈ Y, S.busemannDifference Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2)
    {p : Filtration2 𝔏 × Filtration2 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have hBLower : ∀ z ∈ IsAdmissibleExtension, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.reachableWithin IsAdmissibleExtension Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := b_ray_sub_error_le_b_iterated_ray S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases mem_forwardClosure_two S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [hBLower z hz]
  · obtain ⟨hzDom, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.baseSubmodule := S.hRMemIndex Λ hΛ z hzDom a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := neg_kappa_le_relBusemann_step S hA hΛ hu huc hz
    have hg : S.busemannDifference (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [busemannDifference] at h1 h2 ⊢
      linarith
    have h3 := b_ray_sub_error_le_b_iterated_ray S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [hBLower z hz]

def weightedPotential (Y : Finset (Filtration2 𝔏)) (P : Finset (Filtration2 𝔏 × Filtration2 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem potential_le_bound (hL : IsBoundedTestFamily Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.baseSubmodule) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    weightedPotential S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, hFactorLe7⟩ := hL.1 _ hu
          have hl := abs_sub_b_le_norm_mul_dist2 S (S.hRMemZ n hn _ huc) (S.hIndexSubset hn) hyc
          rw [S.hDistREqNorm n hn _ huc] at hl
          have hm := mul_le_mul hyr hFactorLe7 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have hBAtY := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [weightedPotential]
  linarith

theorem potential_at_origin_lower (hL : IsBoundedTestFamily Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.baseSubmodule) (hbZero2 : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ weightedPotential S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero hbZero2
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, hFactorLe7⟩ := hL.1 _ hu
    have hl := abs_sub_b_le_norm_mul_dist2 S (S.hRMemZ o ho _ huc) (S.hIndexSubset ho) hyc
    rw [S.hDistREqNorm o ho _ huc, hbZero2 _ hy] at hl
    have hm := mul_le_mul hyr hFactorLe7 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [weightedPotential]
  rw [h1, mul_zero, zero_add]
  linarith

theorem exists_closure_potential_increase (hL : IsBoundedTestFamily Y P r) (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (hTwoPowKappaLeW : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.baseSubmodule) (hns : ¬ S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) :
    ∃ μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2, weightedPotential S Y P a Λ + ε / 2 ≤ weightedPotential S Y P a μ := by
  have hdiff : ∀ μ, weightedPotential S Y P a μ - weightedPotential S Y P a Λ =
      a * ∑ y ∈ Y, S.busemannDifference Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [weightedPotential, busemannDifference, Finset.sum_sub_distrib]
    ring
  have hYMulTwoKappa := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have hTwoKappaNaNonneg : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2, ∀ y ∈ Y, S.busemannDifference Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.reachableWithin IsAdmissibleExtension Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have hChoice6 := fun p (hp : p ∈ P) => pair_b_closure_lower_bound S hL hA hr hr' hκ he hTwoPowKappaLeW hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have hTwoCLeTwoNC : 2 * c ≤ 2 * N * c := by nlinarith
    have hEventually17 : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := hChoice6 p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := hChoice6 p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have hSumLower : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.busemannDifference Λ y μ :=
      Finset.sum_le_sum fun y hy => neg_two_kappa_le_relBusemann_closure S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at hSumLower
    have hScaled10 := mul_le_mul_of_nonneg_left hSumLower ha
    have hScaledByA := mul_le_mul_of_nonneg_left hYMulTwoKappa ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, yZero, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.busemannDifference Λ y μ + 2 * κ)
      (fun y hy => by have := neg_two_kappa_le_relBusemann_closure S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (abs_pair_b_closure_sub_le S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have hPMulTwoRRPrime := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.busemannDifference Λ y μ := by linarith
    have hScaled10 := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem exists_stable_point_in_closure (S : BusemannSystem 𝔏 X) (o : X) (Y : Finset (Filtration2 𝔏)) (P : Finset (Filtration2 𝔏 × Filtration2 𝔏))
    (IsAdmissibleExtension : Set (Filtration2 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.baseSubmodule) (hL : IsBoundedTestFamily Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : AdmissibleSteps Y r' κ IsAdmissibleExtension) (hH : ∀ n ∈ S.reachableWithin IsAdmissibleExtension o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (hbZero2 : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (hHNonneg : 0 ≤ H)
    (hε : 0 < ε) (hEpsLeOne2 : ε ≤ 1) (he : 0 < e) (hErrorLe4 : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.reachableWithin IsAdmissibleExtension o (2 * K), S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ := by
  obtain ⟨hTwoPowKappaLeW, h1, h2, hEventually17⟩ := IterationParameters.iteration_parameter_bounds2 hN hr hr' hHNonneg hε hEpsLeOne2 he hErrorLe4 hκ hK1 hK2
  have hBounds7 : ∀ z ∈ IsAdmissibleExtension, HasZeroFirstMoment z ∧ IsBoundedStep2 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have hChoiceInduction : ∀ k ≤ K, (∃ Λ ∈ S.reachableWithin IsAdmissibleExtension o (2 * K), S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) ∨
      ∃ Λ ∈ S.reachableWithin IsAdmissibleExtension o (2 * k), Choice.weightedPotential S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.weightedPotential S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ
        · exact Or.inl ⟨Λ, ForwardClosureLemmas.reachable_within_mono S IsAdmissibleExtension o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, hChoiceBound⟩ := Choice.exists_closure_potential_increase S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 hTwoPowKappaLeW h1 h2 (S.forwardClosure_subset_basepoints hBounds7 ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := ForwardClosureLemmas.forwardClosure_trans S IsAdmissibleExtension hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases hChoiceInduction K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have hChoiceStep := Choice.potential_le_bound S hL hY hP hHNonneg ha0 hr0 (S.forwardClosure_subset_basepoints hBounds7 ho _ hΛ) (hH Λ hΛ)
    have hChoice6 := Choice.potential_at_origin_lower S hL (a := 8 * N * r * r' / e) hP hr0 ho hbZero2
    linarith

theorem exists_reachable_bounded_tensor_sublattice : ∃ C : ℝ, 0 < C ∧
    ∀ (S : BusemannSystem 𝔏 X) (o : X) (Y : Finset (Filtration2 𝔏)) (P : Finset (Filtration2 𝔏 × Filtration2 𝔏))
      (IsAdmissibleExtension : Set (Filtration2 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.baseSubmodule →
      IsBoundedTestFamily Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → AdmissibleSteps Y r' κ IsAdmissibleExtension →
      (∀ n ∈ S.reachableWithin IsAdmissibleExtension o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.reachableWithin IsAdmissibleExtension o (2 * K), S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P IsAdmissibleExtension N r r' H ε e κ K ho hL hY hP hA hH hbZero2 hN hr hr' hHNonneg hε hEpsLeOne2 he
    hErrorLe4 hκ hK1 hK2 => exists_stable_point_in_closure S o Y P IsAdmissibleExtension N r r' H ε e κ K ho hL hY hP hA hH hbZero2 hN hr hr' hHNonneg
    hε hEpsLeOne2 he hErrorLe4 hκ hK1 hK2⟩


end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
