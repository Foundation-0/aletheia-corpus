import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma
import AbcConjecture.NumberFields.Effective.FiltrationSteps.IndexBounds
import AbcConjecture.Foundations.Places.TruncationLimits.Basic
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone ValLat
open AbcFoundations.Heights.Setup (supp)

theorem windowLengthAtPrime_le_windowLengthAtPrime {A : Arith} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : WindowLength.windowLengthAtPrime ℓ φ U U' ≤ WindowLength.windowLengthAtPrime ℓ φ' U U' :=
  ENNReal.toReal_mono (WindowLength.rel_window_ne_top₂ (A.bar_pure ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.rel_anti_right _ (WindowLimits.window_anti₂ h _))

theorem not_mem_supp {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ supp m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem sum_supDef_le_iotaOff {A : Arith} (d : Degree A) (q : Nat.Primes) {U U' : A.M.Sub Unit} (hU : A.Word U)
    (hU' : A.Word U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.supDef ℓ U U' ≤ iotaOff A q U U' := by
  have h : Real.log q * A.supDef q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.supDef ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ U U' := by
    have h' := (WindowLength.summable_supDef d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold iotaOff Steps.iotaAt
  linarith

theorem log_mul_rel_sub_lenAt_le {A : Arith} (d : Degree A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) {U U' : A.M.Sub Unit}
    (hU : A.Word U) (hU' : A.Word U') :
    Real.log m * φ * rel U U' - Steps.lenAt A m φ U U' ≤ ∑ ℓ ∈ supp m, Real.log ℓ * A.supDef ℓ U U' := by
  rw [sub_le_iff_le_add', Steps.PIndex.log_mul_eq_sum]
  simp only [Steps.lenAt, ← Finset.sum_add_distrib, ← mul_add]
  exact Steps.PIndex.sum_log_le fun ℓ =>
    WindowLength.mul_rel_le ℓ d (Steps.PIndex.exponent_nonneg hφ ℓ) hU hU'

theorem lenAt_laws_off_prime : T6 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold Steps.lenAt
    exact Steps.PIndex.sum_log_le fun ℓ => windowLengthAtPrime_le_windowLengthAtPrime ℓ (Steps.PIndex.exponent_nonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := sum_supDef_le_iotaOff d q hU hU' (not_mem_supp hq)
    have hsup : Steps.lenAt A m φ (U ⊔ U') V ≤
        Steps.lenAt A m φ U V + Steps.lenAt A m φ U' V + ∑ ℓ ∈ supp m, Real.log ℓ * A.supDef ℓ U U' := by
      simp only [Steps.lenAt, ← Finset.sum_add_distrib, ← mul_add]
      exact Steps.PIndex.sum_log_le fun ℓ =>
        WindowLength.windowLengthAtPrime_sup ℓ d (Steps.PIndex.exponent_nonneg hφ ℓ) hU hU' V
    have hinf : Steps.lenAt A m φ V (U ⊓ U') ≤
        Steps.lenAt A m φ V U + Steps.lenAt A m φ V U' + ∑ ℓ ∈ supp m, Real.log ℓ * A.supDef ℓ U U' := by
      simp only [Steps.lenAt, ← Finset.sum_add_distrib, ← mul_add]
      exact Steps.PIndex.sum_log_le fun ℓ =>
        WindowLength.windowLengthAtPrime_inf ℓ d (Steps.PIndex.exponent_nonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => supp (m f) := fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hℓ' => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hℓ')
    have hq' : q ∉ Finset.univ.biUnion fun f => supp (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => not_mem_supp (hq f)
    refine (Finset.sum_le_sum fun f _ => log_mul_rel_sub_lenAt_le d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disj]
    exact sum_supDef_le_iotaOff d q hU hU' hq'

end AbcNumberFields.E.Exact
