module

public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Defs
import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Estimate

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone LeaveOne
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem leaveOneOutDegree_nonneg (σ) : 0 ≤ leaveOneOutDegree hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [leaveOneOutDegree_good hM h]
    exact mul_nonneg (sq_nonneg _) (curve_degree_nonneg _)
  · rw [leaveOneOutDegree_bad hM h]
omit [Nonempty ι] in
theorem loFib_range (σ s) : InRange (loFib hM ν ϑ r z σ s) (r * ϑ) := inRange_loFib hM σ s
omit [Nonempty ι] in
theorem loFib_nrm (σ s s') : nrm (loFib hM ν ϑ r z σ s) = nrm (loFib hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)]
    simp only [nrm_loFib_sq hM h, mean_loFib hM h, hnCurve_fib_norm_sq]
  · rw [loFib_bad hM h, loFib_bad hM h]
omit [Nonempty ι] in
theorem loFib_pos (hϑ : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : OnMesh z₀ ϑ (r * ϑ)) (hu : ∀ i a, ip (Fil.ind ((z i).step a)) u = ip (Fil.ind (z₀.step a)) u) (s : K) :
    ip z₀ u ≤ ip (loFib hM ν ϑ r z σ s) u := by
  have pos := HarderNarasimhan.pos (indData _ h (lab ϑ r z σ)) _ (pt_ne_zero s) u
  rw [inner_eq_of_onMesh hϑ h₀, coneInner_comm (loFib hM ν ϑ r z σ s), inner_leaveOneOutFiber hM h, coneInner_comm u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem loFib_mean (hϑ : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : OnMesh z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (loFib hM ν ϑ r z σ s).mean = z₀.mean := by
  have hm : mass (M.Sub Unit) = 1 := hM
  have mesh := inner_eq_of_onMesh hϑ h₀ (Fil.const 1)
  simp only [Fil.mean_const, coneInner_comm _ (Fil.const 1), Fil.inner_const_left, Fil.mean_ind, hm, one_mul, mul_one] at mesh
  rw [mean_loFib hM h, mesh]
  simp only [lab, loStep, hu]
  rfl

private theorem cost_collision_term_le {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem pow_mul_le {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem lo_exchange (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (nrm (loFib hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, ip (z i) (loFib hM ν ϑ r z σ (ν i))) + leaveOneOutDegree hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expect_excess_le hM hϑ hν hz).trans (cost_collision_term_le (by norm_num) (spread_nonneg hν) hπ)
theorem lo_near (L : CurveLat M hM) (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ)) {ξ : Fil L.S} (hξ : L.IsMin ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (loFib hM ν ϑ r z σ s) (L.evF s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := spread_nonneg hν
  have hπ₁ := pow_mul_le one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := exists_err hϑ hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (cost_collision_term_le (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : FiniteLengthSystem.{0} K} (hN : N.mass = 1) (φ : M.toPP.Hom N.toPP)
  (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)

omit [Infinite K] in
private theorem dist_mapFil_eq (x y : M.F) : dist (FiniteLengthSystem.mapFiltration₂ φ hφ x) (FiniteLengthSystem.mapFiltration₂ φ hφ y) = dist x y :=
  Fil.dist_mapVal _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem leaveOneOutFiber_mapFil (hϑ : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    loFib hN ν ϑ r (fun i => FiniteLengthSystem.mapFiltration₂ φ hφ (z i)) σ s = FiniteLengthSystem.mapFiltration₂ φ hφ (loFib hM ν ϑ r z σ s) := by
  have hom := HarderNarasimhan.hnCurve_fiber_hom φ hφ (indData _ h (lab ϑ r z σ))
    (indData _ h (lab ϑ r (fun i => FiniteLengthSystem.mapFiltration₂ φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [loFib_good hN h, loFib_good hM h, hom]
    ext1
    funext a
    simp only [FiniteLengthSystem.mapFiltration₂, Fil.addConst_step, Fil.smul_step hϑ.ne', Fil.mapVal_step]
  · ext1
    funext a
    change (Fil.ind (φ.app Unit (lab ϑ r z σ v))).step a = φ.app Unit ((Fil.ind (lab ϑ r z σ v)).step a)
    simp only [Fil.ind_step]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem exists_good (hν : Spread ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := pow_mul_le two_ne_zero (by norm_num) (spread_nonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * bad ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, bad ν σ) ≤ 1 / 4 := (expect_bad hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [bad, h] using hσ⟩
  · simp only [bad, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem compare_mesh (L : CurveLat M hM) (L' : CurveLat N hN) (hϑ : 0 < ϑ) (hν : Spread ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ))
    (hz' : ∀ i, OnMesh (FiniteLengthSystem.mapFiltration₂ φ hφ (z i)) ϑ (r * ϑ)) {ξ : Fil L.S} {ξ' : Fil L'.S} (hξ : L.IsMin ν ϑ z ξ)
    (hξ' : L'.IsMin ν ϑ (fun i => FiniteLengthSystem.mapFiltration₂ φ hφ (z i)) ξ') (s : K) :
    dist (FiniteLengthSystem.mapFiltration₂ φ hφ (L.evF s ξ)) (L'.evF s ξ') ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := lo_near hM L hϑ hν hπ hz hξ
  obtain ⟨e', e₀', e₁', e₂'⟩ := lo_near hN L' hϑ hν hπ hz' hξ'
  obtain ⟨σ, h, hσ⟩ := exists_good hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (e₀' σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← dist_mapFil_eq φ hφ] at h₁
  rw [leaveOneOutFiber_mapFil hM hN φ hφ hϑ h] at h₂
  refine (dist_triangle_left _ _ (FiniteLengthSystem.mapFiltration₂ φ hφ (loFib hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FiniteLengthSystem.mapFiltration₂ φ hφ (loFib hM ν ϑ r z σ s)) (FiniteLengthSystem.mapFiltration₂ φ hφ (L.evF s ξ)) -
    dist (FiniteLengthSystem.mapFiltration₂ φ hφ (loFib hM ν ϑ r z σ s)) (L'.evF s ξ'))]
end Compare

omit hM in
private theorem exists_min_round {hM : M.mass = 1} (L : CurveLat M hM) (hϑ : (0 : ℝ) < ϑ) (hν : Spread ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, InRange (z i) R) {ξ : Fil L.S}
    (hξ : L.IsMin ν ϑ z ξ) : ∃ ζ, L.IsMin ν ϑ (fun i => (z i).round ϑ 0 hϑ) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : mass (M.Sub Unit) = 1 := hM
  have hπ₀ := spread_nonneg hν
  have hπ₁ := pow_mul_le one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exists_min hν hϑ (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (onMesh_round hϑ (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.lip hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using Fil.dist_round (θ := 0) hϑ (z i)

theorem lo_compare {N : FiniteLengthSystem.{0} K} (hN : N.mass = 1) (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (L : CurveLat M hM) (L' : CurveLat N hN)
    (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, InRange (z i) R) {ξ : Fil L.S} {ξ' : Fil L'.S} (hξ : L.IsMin ν ϑ z ξ)
    (hξ' : L'.IsMin ν ϑ (fun i => FiniteLengthSystem.mapFiltration₂ φ hφ (z i)) ξ') (s : K) :
    dist (FiniteLengthSystem.mapFiltration₂ φ hφ (L.evF s ξ)) (L'.evF s ξ') ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hϑ
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, InRange (FiniteLengthSystem.mapFiltration₂ φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := exists_min_round L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := exists_min_round L' pos hν hπ hr' hz' hξ'
  have mesh := compare_mesh hM hN φ hφ L L' hϑ hν hπ (by exact_mod_cast hr₁)
    (fun i => onMesh_round pos (hz i) hr') (fun i => onMesh_round pos (hz' i) hr') hζ hζ' s
  have h₁ := (dist_mapFil_eq φ hφ _ _).trans_le ((L.lipschitz_dist_evalFil_le s ξ ζ).trans d)
  have h₂ := (L'.lipschitz_dist_evalFil_le s ξ' ζ').trans d'
  have h₃ := dist_triangle4_right (FiniteLengthSystem.mapFiltration₂ φ hφ (L.evF s ξ)) (L'.evF s ξ') (FiniteLengthSystem.mapFiltration₂ φ hφ (L.evF s ζ)) (L'.evF s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end AbcFoundations.JetTheory
