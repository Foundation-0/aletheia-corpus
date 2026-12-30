module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxMaps
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.UltraproductClass
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepwiseInequalities

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.HarderNarasimhan
open HCone
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteLengthSystem.{0} K} {M' : FiniteLengthSystem.{0} K}
  {U : FiniteLengthSystem.IsUltra 𝒰 M M'} {C : ℝ}

theorem isLim_iff {x : ∀ i, (M i).F} {y : M'.F} :
    IsLim U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => PP.famPi fun i => (x i).step b) fun _ _ => PP.mem_famPi, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => PP.famPi (M := fun i => (M i).toPP) fun i => (x i).step b :=
    funext fun b => PP.Sub.ext fun w => (hA b w).trans PP.mem_famPi.symm
  exact h a

theorem IsLim.unique {x : ∀ i, (M i).F} {y y' : M'.F} (h : IsLim U x y) (h' : IsLim U x y') : y = y' :=
  Fil.ext (funext fun a => (isLim_iff.1 h a).trans (isLim_iff.1 h' a).symm)

theorem uniformIntegrable_of_within {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).Within R) : UniformlySquareIntegrableFamily 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).clip_eq_self, dist_self]; exact hε.le⟩

theorem exists_clip_of_uniformIntegrable {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, UniformlySquareIntegrableFamily 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).clip A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [Fil.dist_clip_le_two_mul_dist_clip (x j i) (Finset.le_sup (f := A) hj)]

theorem UniformlySquareIntegrableFamily.pair {x y : ∀ i, (M i).F} (hx : UniformlySquareIntegrableFamily 𝒰 x) (hy : UniformlySquareIntegrableFamily 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).clip A) ≤ ε ∧ dist (y i) ((y i).clip A) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_clip_of_uniformIntegrable Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem UniformlySquareIntegrableFamily.nrm_le (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : UniformlySquareIntegrableFamily 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), nrm (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).clip A) _).trans (add_le_add hi ?_)⟩
  exact ((Fil.within_clip_self (x i) A).nrm_le_sqrt A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem UniformlySquareIntegrableFamily.exists_isLim (U : FiniteLengthSystem.IsUltra 𝒰 M M') (hC : ∀ i, (M i).mass ≤ C) {x : ∀ i, (M i).F} (hx : UniformlySquareIntegrableFamily 𝒰 x) :
    ∃ y, IsLim U x y := by
  obtain ⟨lim, h⟩ := (U.rkUltra hC).exists_fil C hC
  exact ⟨lim x, isLim_iff.2 (h x x (hx.pair hx)).2.2⟩

theorem IsLim.tendsto_inner_of_isLim (hC : ∀ i, (M i).mass ≤ C) {x x' : ∀ i, (M i).F} (hx : UniformlySquareIntegrableFamily 𝒰 x) (hx' : UniformlySquareIntegrableFamily 𝒰 x')
    {y y' : M'.F} (h : IsLim U x y) (h' : IsLim U x' y') :
    Tendsto (fun i => ip (x i) (x' i)) 𝒰 (𝓝 (ip y y')) := by
  obtain ⟨lim, hlim⟩ := (U.rkUltra hC).exists_fil C hC
  rw [h.unique (isLim_iff.2 (hlim x x (hx.pair hx)).2.2), h'.unique (isLim_iff.2 (hlim x' x' (hx'.pair hx')).2.2),
    (hlim x x' (hx.pair hx')).1]
  obtain ⟨B, hB⟩ := hx.nrm_le hC
  obtain ⟨B', hB'⟩ := hx'.nrm_le hC
  refine tendsto_ultralimit_of_bounded 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (abs_coneInner_le _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (nrm_nonneg _) ((nrm_nonneg _).trans hi.1)

theorem IsLim.dist_le (hC : ∀ i, (M i).mass ≤ C) {x x' : ∀ i, (M i).F} (hx : UniformlySquareIntegrableFamily 𝒰 x) (hx' : UniformlySquareIntegrableFamily 𝒰 x')
    {y y' : M'.F} (h : IsLim U x y) (h' : IsLim U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendsto_inner_of_isLim hC hx hx h).add (h'.tendsto_inner_of_isLim hC hx' hx' h')).sub
    ((h.tendsto_inner_of_isLim hC hx hx' h').const_mul 2)).sqrt
  simp only [coneInner_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem IsLim.smul {x : ∀ i, (M i).F} {y : M'.F} (h : IsLim U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    IsLim U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine isLim_iff.2 fun a => ?_
  simp only [Fil.smul_step hc]
  rw [isLim_iff.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem isLim_of_cls {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.cls fun i => (x i).step a) = y.step a) :
    IsLim U x y := isLim_iff.2 fun a => by simpa only [h] using y.left a

theorem IsLim.cls_step {x : ∀ i, (M i).F} {y : M'.F} (h : IsLim U x y) {R : ℕ} (hx : ∀ i, IsIntegerLabel (x i) R) (a : ℝ) :
    (U.cls fun i => (x i).step a) = y.step a := by
  rw [isLim_iff.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.cls_mono fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.cls_mono fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem IsLim.intLab {x : ∀ i, (M i).F} {y : M'.F} (h : IsLim U x y) {R : ℕ} (hx : ∀ i, IsIntegerLabel (x i) R) :
    IsIntegerLabel y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.cls_step hx, ← h.cls_step hx]
    exact congrArg U.cls (funext fun i => (hx i).1 a)
  · rw [← h.cls_step hx, ← U.cls_top]
    exact congrArg U.cls (funext fun i => (hx i).2.1)
  · rw [← h.cls_step hx, ← U.cls_bot]
    exact congrArg U.cls (funext fun i => (hx i).2.2)

section Words
variable {k : ℕ} {D : ∀ i, Data (M i) k} {D' : Data M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.cls fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem class_directSum {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.cls fun i => directSumSub fun j => A j i) = directSumSub fun j => U.cls (A j) := by
  simp only [directSumSub, U.cls_iInf]
  exact iInf_congr fun j => U.cls_comap _ (A j)

include hg hR hz
theorem cls_Gam (e : ℕ) : (U.cls fun i => (D i).Gam e) = D'.Gam e := by
  simp only [Data.Gam, hg, hR, U.cls_iInf, U.cls_map, class_directSum, hz]
theorem cls_GamJ (e e' : ℕ) : (U.cls fun i => (D i).GeneratedSections e e') = D'.GeneratedSections e e' := by
  simp only [Data.GeneratedSections, U.cls_iSup, U.cls_map, cls_Gam hg hR hz]
theorem cls_hFam (e e' : ℕ) : (U.cls fun i => (D i).hFam e e') = D'.hFam e e' := by
  have key : ∀ i, (D i).hFam e e' = ((D i).GeneratedSections (min e (2 * D'.RR + 1)) (e' + 2 * D'.RR)).comap
      (mulBy D'.linearFormProduct e' (e' + 2 * D'.RR)) := fun i => by
    have h₁ : (D i).RR = D'.RR := by rw [Data.RR, hR, Data.RR]
    have h₂ : (D i).linearFormProduct = D'.linearFormProduct := by rw [Data.linearFormProduct, hg, hR, Data.linearFormProduct]
    rw [Data.hFam, h₂, h₁]
  simp only [key, U.cls_comap, cls_GamJ hg hR hz]
  rfl
theorem cls_fib [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.cls fun i => ((D i).hn.fib p).step a) = (D'.hn.fib p).step a := by
  have idx : ∀ i, (D i).idx a = D'.idx a := fun i => by rw [Data.idx, Data.RR, hR, Data.idx, Data.RR]
  simp only [Data.hnCurve_fiber_step, idx, Data.labelWordSubbundle_fib _ _ hp, U.cls_map, cls_hFam hg hR hz]
end Words

end AbcFoundations.HarderNarasimhan
