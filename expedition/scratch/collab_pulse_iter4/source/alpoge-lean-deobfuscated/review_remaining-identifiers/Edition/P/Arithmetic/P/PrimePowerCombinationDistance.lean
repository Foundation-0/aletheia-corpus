/- Reading edition
Reduces combinations supported on one coordinate to singleton families and sums the
resulting distance estimates over all coordinates of two nondegenerate families.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.PrimePowerCombinationBounds
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem nondegenerate_component {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod q}
    (h : PrimeCoordinates.Uniform2 (fun ω α => E α ω)) (β : σ) : PrimeCoordinates.Uniform2 (E β) :=
  h.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}

theorem zeta_single_coordinate_eq (hz : PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : PrimeCoordinates.Uniform2 (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem dist_zeta_single_coordinate_le (hz : PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : PrimeCoordinates.Uniform2 (fun ω α => E α ω)) (hRenamed : PrimeCoordinates.Uniform2 (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(PrimeCoordinates.H fun ω => E β ω - E' β ω) := by
  rw [zeta_single_coordinate_eq hz E a β hE, zeta_single_coordinate_eq hz E' a β hRenamed]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (nondegenerate_component hE β) (nondegenerate_component hRenamed β)

theorem dist_zeta_le_sum (hz : PrimePowerCombinationLaws ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : PrimeCoordinates.Uniform2 (fun ω α => E α ω)) (hRenamed : PrimeCoordinates.Uniform2 (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(PrimeCoordinates.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(PrimeCoordinates.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hRenamed hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have hInsertIndicatorEq : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hInsertIndicatorEq, hz.add E _ _ hE, hz.add E' _ _ hRenamed, Finset.sum_insert hβ]
      exact (dist_box_le_add_dist _ _ _ _).trans (add_le_add (dist_zeta_single_coordinate_le hz E E' a β hE hRenamed) ih)
  simpa using hsplit Finset.univ

end

theorem combination_bound_of_extension : CombinationBoundsReduction := by
  intro hV hAuxInput
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVComponent, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hRenamed hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hMeasureLePAlt⟩ := hRenamed
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hPAltNonneg : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hMeasureLePAlt
  have hLogPowLe : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.logP2 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, PrimeCoordinates.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.logP2) := by
    intro α
    have h1 := hVComponent _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hMeasureLePAlt⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left hLogPowLe (add_nonneg hp0 hPAltNonneg)
    linarith
  refine (dist_zeta_le_sum (S.scheme_tensor_admissible P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(PrimeCoordinates.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.logP2)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.entropyErrorBound (p + p') := by
        rw [PrimePowerApproximationData.entropyErrorBound, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.PrimePowerCombinationBounds
