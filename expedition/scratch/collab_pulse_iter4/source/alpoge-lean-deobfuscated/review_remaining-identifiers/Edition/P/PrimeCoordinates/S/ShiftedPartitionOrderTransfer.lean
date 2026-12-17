/- Reading edition
If X is uniform and independent of Z, adding a shift determined by Z keeps X
uniform and independent of Z. The proof then uses displacement bounds to obtain
approximate order against scaled partition elements.
-/

module

public import P.PrimeCoordinates.M.MinimizerDisplacementTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : SampleDomain → ZMod q} {Z : SampleDomain → Θ}

theorem shift_nondegenerate_indep (hX : Uniform2 X) (hi : Indep X Z) (f : Θ → ℤ) :
    Uniform2 (shift2 X fun ω => f (Z ω)) ∧ Indep (shift2 X fun ω => f (Z ω)) Z :=
  hi.uniform_and_indep_fiberwise_equiv hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem shift_determined_by_pair (f : Θ → ℤ) : determinedBy (shift2 X fun ω => f (Z ω)) (pair2 X Z) := fun _ _ e => by
  simp only [shift2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem fst_factors_through_pair {A : SampleDomain → Γ} : determinedBy A (pair2 A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem snd_factors_through_pair {A : SampleDomain → Γ} : determinedBy Z (pair2 A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem factors_through_self : determinedBy Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} {Θ : Type} {X : SampleDomain → ZMod q} {Z : SampleDomain → Θ}

theorem shifted_partition_displacement_le (h : TowerApproxBounds T j δ yo) (hX : Uniform2 X) (hi : Indep X Z) {X' : SampleDomain → ZMod q} (hX' : Uniform2 X')
    (hi' : Indep X' (pair2 X Z)) {g : RenamingGroup} (hRenameShift : rename2 g X = fun ω => X ω + X' ω) (hRenameXPrime : rename2 g X' = X') (hRenameZ : rename2 g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : Invariant2 Z y) :
    dist (g • (upperScaleNN η lam • partitionValue W X' ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ y)))
      (upperScaleNN η lam • partitionValue W X' ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := shift_nondegenerate_indep hX hi f
  have hScaledFix : Invariant2 X' (upperScaleNN η lam • partitionValue W X') := fixed_smul (partitionElement_fixedByStabilizer hX'.1) _
  have hRenameShifted : rename2 g (shift2 X fun ω => f (Z ω)) = fun ω => (shift2 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun hRenameShift ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun hRenameZ ω
    simp only [shift2, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist_box_and_assoc_of_indep hi' ((polar_partitionElement hX'.1).smul _) hScaledFix ((h.eqv.invariant_of_uniform hV).mono (shift_determined_by_pair f)) (hy.mono snd_factors_through_pair)).2,
    smul_box2, smul_box2, hScaledFix g hRenameXPrime, hy g hRenameZ, h.eqv g _ hV, hRenameShifted]
  refine (dist_box_le_add_dist _ _ _ _).trans ?_
  rw [dist_self, add_zero, box_comm, box_comm _ (yo (shift2 _ _))]
  exact h.up _ _ (uniform_pair_iff.2 ⟨hV, hX', (hi'.mono factors_through_self (shift_determined_by_pair f)).symm⟩)

theorem approx_le_partition_of_transfer (h : TowerApproxBounds T j δ yo) (hX : Uniform2 X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : Invariant2 Z y) {L : EvaluationTransfer W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : Invariant2 (pair2 X Z) u) (hs : IsSplitAlong L ν ϑ R τ D (pair2 X Z) (fun i => yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (upperScaleNN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : SampleDomain → ZMod q, Uniform2 X' → upperScaleNN η lam * dist (partitionValue W X') ((partitionValue W X').truncate2 a) ≤ τ) :
    ApproxLe (δ + 2 * τ + D) (orbitExtension X (stabilizerProj X u)) fun X => upperScaleNN η lam • partitionValue W X := by
  obtain ⟨X', hX', hi'⟩ := exists_uniform_indep (ZMod q) (hX.1.pair2 hi.2.1)
  obtain ⟨g, hRenameShift, hRenameXPrimeZ⟩ := exists_renaming_conditional_perm hX (hi'.pair_reassoc hi).2 fun c => Equiv.addRight c.1
  have hRenameXPrime : rename2 g X' = X' := congrArg (Prod.fst ∘ ·) hRenameXPrimeZ
  set x := upperScaleNN η lam • partitionValue W X'
  set scaledPoint := upperScaleNN η lam • (partitionValue W X').truncate2 a
  have hXProperty : InFixedPolar x := (polar_partitionElement hX'.1).smul _
  have fix : Invariant2 X' x := fixed_smul (partitionElement_fixedByStabilizer hX'.1) _
  have range : IsBoundedBy scaledPoint R := ((isBoundedBy_truncate a _).smul _).mono ha
  have hDistLeTau : dist scaledPoint x ≤ τ := by rw [MetricCone.dist_smul_smul, dist_comm]; exact clip X' hX'
  have hDisp := hs X' (fun _ => x) (fun _ => scaledPoint) x (L.constantFiltration scaledPoint) g (δ + 2 * τ) hX' hi' (fun _ => ⟨hXProperty, fix, range, hDistLeTau⟩)
    hXProperty fix ((L.evalAt_bounded_iff 0).1 (by rwa [L.evalAt_constantFiltration])) (by simp [L.totalDegree_constantFiltration]) (by simp [L.totalDegree_constantFiltration])
    (fun _ => by rw [L.evalAt_constantFiltration]; linarith) (by rw [L.evalAt_constantFiltration]; linarith) fun i => by
      have hDistComparison := dist_box_le_add_dist scaledPoint (yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y) x (yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at hDistComparison
      linarith [displacement_le_add_two_mul_dist g (scaledPoint ⊞₂ (yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y)),
        shifted_partition_displacement_le h hX hi hX' hi' hRenameShift hRenameXPrime (congrArg (Prod.snd ∘ ·) hRenameXPrimeZ) (f i) hy]
  have hPairAddEq : rename2 g (pair2 X' X) = pair2 X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun hRenameXPrime ω) (congrFun hRenameShift ω)
  have proj := (stabilizer_proj_displacement_le (g := g) (Z := pair2 X' X) (hPairAddEq ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (hPairAddEq ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans hDisp
  obtain ⟨eqv, self⟩ := orbit_extension_eqv_and_base hX (fixed_proj X u)
  rw [pair_proj_box_of_indep hi' fst_factors_through_pair hXProperty fix hu, smul_box2, fix g hRenameXPrime, ← self, eqv g X hX, hRenameShift, box_comm, box_comm x] at proj
  exact approx_le_of_one_uniform_pair eqv (fun g E hE => by rw [smul_comm, smul_partitionElement g hE.1])
    (uniform_pair_iff.2 ⟨hX, hX', (hi'.mono factors_through_self fst_factors_through_pair).symm⟩) proj

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
