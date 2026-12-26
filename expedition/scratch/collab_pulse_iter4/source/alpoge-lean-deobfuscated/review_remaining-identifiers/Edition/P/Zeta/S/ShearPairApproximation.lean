/- Reading edition
Develops symmetry, transitivity and congruence for controlled approximations of graded
families, then bounds shear-pair transfers through factorisations, prefix chains,
reweightings and paired families using mismatch-count estimates.
-/

module

public import P.Zeta.S.ShearedPairTransforms
public import P.Zeta.C.ChainedFilterApproximation
public import P.Zeta.A.ActionShiftDistanceBound
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.ShearPairBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.BlockIndex3.ChainApproximation
  ZetaTheory.GradedFlag.ShearedPairTransforms

variable {w : ZeroEstimates.Setup2}

section ControlledApprox

variable {Γ : Type} [Fintype Γ]

theorem controlled_approx_symm {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) : ControlledApprox y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem controlled_trans {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e) (h' : ControlledApprox y' y'' e') :
    ControlledApprox y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem controlled_approx_of_eq {y y' : StructuralData w Γ} (h : ∀ X, Uniform2 X → y.Y X = y'.Y X) : ControlledApprox y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem chain_controlled_zero {t t' : ℕ → StructuralData w Γ} (h : ∀ i, ControlledApprox (t i) (t' i) 0) (n : ℕ) :
    ControlledApprox (chainPartialSum t n) (chainPartialSum t' n) 0 := by
  induction n with
  | zero => exact controlled_approx_of_eq fun _ _ => rfl
  | succ n ih =>
    have := ControlledApprox.add ih (h n)
    rw [add_zero] at this
    exact this

end ControlledApprox

theorem partitionElement_eq_of_refines {Γ Δ Δ' : Type} (X : SampleDomain → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    partitionValue w.A.toEquivariantModel (fun o => f (X o)) = partitionValue w.A.toEquivariantModel (fun o => f' (X o)) := by
  unfold partitionValue
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem binomial_matrix_zero_apply {m : ℕ} (Z : Fin (m + 1) → ℤ) : binomialMatrix (0 : ℤ) Z = Z := by
  funext i
  simp only [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section GaussianRayAgreement

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem shearPair_le_of_factor (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {targetType : Type} (ψ : Γ → targetType) (g : targetType → ι → ℤ) (hg : ∀ γ j, transformRows v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (hSmallTermBound : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        transformedCarry v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        transformedCarry v T p.1 p.2).card) ≤ H) :
    Le (shearPair v T) (fibreReweight 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (fibreReweight 1 ψ : StructuralData w Γ) (2 * hKBound6 τ H) := by
  refine ⟨shearPair_bijective v T, fun A X hAX => ?_⟩
  simp only [fibreReweight_Y, one_smul]
  exact ZetaTheory.BlockIndex3.ActionShift.dist_action_shift_le (shearPair_bijective v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (transformedCarry v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [shearPair, addLift, transformedCarry, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) hSmallTermBound hτ hH A X hAX

def TransformedCarryBounds (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        transformedCarry v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        transformedCarry v T p.1 p.2).card) ≤ H

theorem shearPair_le_prefix_chain (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, prefixRows v i x = g i (h i x)) {τ H : ℝ} (hR : TransformedCarryBounds v T q q' τ H) :
    Le (shearPair v T)
      (chainPartialSum (fun i => fibreReweight 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => prefixRestrict i p.2) r)
      (chainPartialSum (fun i => fibreReweight 1 fun γ => h i (T γ)) r : StructuralData w Γ) (r * (2 * hKBound6 τ H)) := by
  have := le_compose_of_mostly_eq (shearPair_bijective v T) r fun i _ =>
    shearPair_le_of_factor (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem shearPair_le_reweight (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : TransformedCarryBounds v T q q' τ H) :
    Le (shearPair v T) (fibreReweight ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (fibreReweight ρ₀ T : StructuralData w Γ) (ρ₀ * (2 * hKBound6 τ H)) := by
  have h1 := le_smul (shearPair_le_of_factor (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => transformRows v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := le_of_close_right (le_of_close_left h1 (controlled_approx_of_eq (y' := fibreReweight ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [StructuralData.smul, fibreReweight_Y, one_smul]))
    (controlled_approx_of_eq (y' := fibreReweight ρ₀ T) fun X _ => by simp only [StructuralData.smul, fibreReweight_Y, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem prefixRestrict_eq_iff_prefixRows (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    prefixRestrict i A = prefixRestrict i B ↔ prefixRows (some 0) i (lift A) = prefixRows (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), prefixRows (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change binomialMatrix (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [binomial_matrix_zero_apply]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem shearPair_le_pairedFamily (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, prefixRows v i x = g i (h i x))
    {τ H : ℝ} (hR : TransformedCarryBounds v T q q' τ H) :
    Le (shearPair v T) (pairedFamily (q' := q') v ρ₀ Y)
      (add (chainPartialSum (fun i => fibreReweight 1 fun γ => h i (T γ)) r) (fibreReweight ρ₀ T) : StructuralData w Γ)
      ((r + ρ₀) * (2 * hKBound6 τ H)) := by
  have hApproxSnd : ∀ i, ControlledApprox (w := w)
      (fibreReweight 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => prefixRestrict i p.2)
      (fibreReweight 1 fun p => prefixRows (some 0) i (lift p.2)) 0 := fun i => controlled_approx_of_eq fun X _ => by
    simp only [fibreReweight_Y]
    rw [partitionElement_eq_of_refines X _ _ fun a a' => prefixRestrict_eq_iff_prefixRows i a.2 a'.2]
  have hC := controlled_trans (chain_controlled_zero hApproxSnd r)
    (controlled_approx_symm (filterFamily_controlled_by_chain r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have hApproxAdd := ControlledApprox.add (controlled_approx_of_eq (y := basePullback2 (q' := q') v Y) fun _ _ => rfl)
    (ControlledApprox.add hC (controlled_approx_of_eq (y := fibreReweight ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : ControlledApprox (add (basePullback2 (q' := q') v Y) (add (filterFamily r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (fibreReweight ρ₀ fun p => p.2)))
      (pairedFamily v ρ₀ Y) 0 := controlled_approx_of_eq fun X _ => by
    simp only [add, StructuralData.addFamily, basePullback2, StructuralData.comap2, base_proof, pairedFamily, pushedEval, filterFamily, filterSum, fibreReweight_Y]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact partitionElement_eq_of_refines X _ _ fun a a' => (prefixRestrict_eq_iff_prefixRows i a.2 a'.2).symm
  have hApproxTotal : ControlledApprox (add (topPath : StructuralData w Γ) (add (chainPartialSum (fun i => fibreReweight 1 fun γ => h i (T γ)) r) (fibreReweight ρ₀ T)))
      (add (chainPartialSum (fun i => fibreReweight 1 fun γ => h i (T γ)) r) (fibreReweight ρ₀ T)) 0 :=
    controlled_approx_of_eq fun X _ => by simp [add, StructuralData.addFamily, topPath]
  have hle := add_le_two_pow (shearPair_le_basePullback v T Y) (add_le_two_pow (shearPair_le_prefix_chain v T h g hg hR) (shearPair_le_reweight v T ρ₀ hR))
  have := le_of_close_right (le_of_close_left hle (controlled_trans hApproxAdd hL2)) hApproxTotal
  exact le_mono_error2 this (le_of_eq (by ring))

end GaussianRayAgreement

end ZetaTheory.GradedFlag.ShearPairBounds
