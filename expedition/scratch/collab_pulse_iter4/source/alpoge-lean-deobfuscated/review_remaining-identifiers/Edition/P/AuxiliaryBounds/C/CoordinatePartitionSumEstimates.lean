/- Reading edition
Splits a combined partition sum into coordinate contributions, computes its squared norm,
and bounds its displacement under renamings satisfying the shift hypotheses.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.D.DigitQuotientCoordinate
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.I.IndependentCenteredBoxSums
public import P.AuxiliaryBounds.M.MixedRowSumsAndSquaredDistance
public import P.ZeroEstimates.O.OrthogonalBoxSumsUnderReduction
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.CoordinatePartitionSums
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates

def coordinateColumn {σ : Type} {P n : ℕ} (colors : SampleDomain → Fin n → σ → ZMod P) (α : σ) : SampleDomain → Fin n → ZMod P :=
  fun ω k => colors ω k α

def coordinatePartitionTerm (w : Setup2) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, SampleDomain → ZMod (q α)) (colors : SampleDomain → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ⊞₂
    partitionValue w.A.toEquivariantModel (coordinateColumn colors α)


theorem fixed_by_stabilizer_box {Y : Type} [MulAction (↥RenamingGroup) Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
    [IsIsometricSMul (↥RenamingGroup) Y] [SMulCommClass (↥RenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {x y : Y}
    (hx : PrimeCoordinates.Invariant2 Z x) (hy : PrimeCoordinates.Invariant2 Z y) : PrimeCoordinates.Invariant2 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box2, hx g hg, hy g hg]

theorem fixed_by_stabilizer_smul {Y : Type} [MulAction (↥RenamingGroup) Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
    [IsIsometricSMul (↥RenamingGroup) Y] [SMulCommClass (↥RenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {x : Y} (c : ℝ≥0)
    (hx : PrimeCoordinates.Invariant2 Z x) : PrimeCoordinates.Invariant2 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem determined_by_comp {Γ Δ : Type} (Z : SampleDomain → Γ) (f : Γ → Δ) : determinedBy (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem determined_by_pair_left {Γ Δ : Type} (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem determined_by_pair_right {Γ Δ : Type} (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem determined_by_family {σ : Type} {Γ : σ → Type} (Z : ∀ α, SampleDomain → Γ α) (α : σ) :
    determinedBy (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem smul_finset_box_sum5 {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • coneSum s u = coneSum s fun i => c • u i := by
  unfold coneSum
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box, ih]

theorem nondegenerate_coordinate_columns {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P}
    (hW : Uniform2 colors) : Uniform2 fun ω α => coordinateColumn colors α ω := by
  have := hW.comp (uniform_fibers_equiv (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem first_moment_partition_element_eq_zero {K : Type} [Field K] (W : EquivariantModel K) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) :
    (partitionValue W Z).mean2 = 0 := (W.degree_norm_embed (partitionPath_isAdapted h)).1

variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem splitPowerCoordinates (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P]
    {colors : SampleDomain → Fin n → σ → ZMod P} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) :
    (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)) ⊞₂ partitionValue w.A.toEquivariantModel colors =
      coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors) := by
  classical
  obtain ⟨hNondeg23, hNondegSecond, hI⟩ := nondegenerate_pair_iff.mp hPairNondegenerate4
  obtain ⟨hCoordNondeg8, hXI⟩ := nondegenerate_family_iff.mp hNondeg23
  have hB := mutuallyIndep_coordinate_noise_pairs hPairNondegenerate4
  have hLocX5 : ∀ α, Loc (X α) := hXI.1
  have hQuotDetermined : ∀ α, determinedBy (digitQuotient (Ω α) (v α) (X α)) (X α) := fun α =>
    determined_by_comp (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hLocDigit : ∀ α, Loc (digitQuotient (Ω α) (v α) (X α)) := fun α =>
    (hLocX5 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hFamilyProp : mutuallyIndep fun α => digitQuotient (Ω α) (v α) (X α) :=
    mutuallyIndep_comp hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨hNondegFirst, hNondegCoordB⟩ := nondegenerate_family_iff.mp (nondegenerate_coordinate_columns hNondegSecond)
  have hPartitionEq : partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω) =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)) := by
    rw [← mix_rows_one_eq_partition_element w.A.toEquivariantModel hFamilyProp hLocDigit]
    simp only [mixRows, Pi.one_apply, one_smul]
  have hPartitionSum : partitionValue w.A.toEquivariantModel colors = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (coordinateColumn colors α) := by
    have h := mix_rows_one_eq_partition_element w.A.toEquivariantModel hNondegCoordB hNondegCoordB.1
    simp only [mixRows, Pi.one_apply, one_smul] at h
    rw [h]
    refine partitionElement_eq_of_refines ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [hPartitionEq, hPartitionSum, smul_finset_box_sum5]
  have hFixedS : ∀ α, PrimeCoordinates.Invariant2 (X α) (S α (X α)) := fun α => (hS α).perm_apply_eq_of_fixes_torsion (hCoordNondeg8 α)
  have hFixedScaled2 : ∀ α, PrimeCoordinates.Invariant2 (X α) ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) :=
    fun α => fixed_by_stabilizer_smul _ ((partitionElement_fixedByStabilizer (hLocDigit α)).mono (hQuotDetermined α))
  have h1 := (independent_boxSum_identities w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
    (fun α => ⟨hFixedS α, hS0 α _ (hCoordNondeg8 α)⟩)
    (fun α => ⟨hFixedScaled2 α, by rw [Filtration2.degree_smul, first_moment_partition_element_eq_zero _ (hLocDigit α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (independent_boxSum_identities w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
    (x' := fun α => partitionValue w.A.toEquivariantModel (coordinateColumn colors α))
    (fun α => ⟨(fixed_by_stabilizer_box (hFixedS α) (hFixedScaled2 α)).mono (determined_by_pair_left _ _), by
      rw [Filtration2.degree_box, hS0 α _ (hCoordNondeg8 α), Filtration2.degree_smul, first_moment_partition_element_eq_zero _ (hLocDigit α)]; simp⟩)
    (fun α => ⟨(partitionElement_fixedByStabilizer (hNondegCoordB.1 α)).mono (determined_by_pair_right _ _), first_moment_partition_element_eq_zero _ (hNondegCoordB.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem coordinate_sum_norm_sq (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P]
    {colors : SampleDomain → Fin n → σ → ZMod P} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) :
    norm2 (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)) ^ 2 = ∑ α, (norm2 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨hNondeg23, hNondegSecond, hI⟩ := nondegenerate_pair_iff.mp hPairNondegenerate4
  obtain ⟨hCoordNondeg8, hXI⟩ := nondegenerate_family_iff.mp hNondeg23
  have hB := mutuallyIndep_coordinate_noise_pairs hPairNondegenerate4
  have hLocX5 : ∀ α, Loc (X α) := hXI.1
  have hQuotDetermined : ∀ α, determinedBy (digitQuotient (Ω α) (v α) (X α)) (X α) := fun α =>
    determined_by_comp (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hLocDigit : ∀ α, Loc (digitQuotient (Ω α) (v α) (X α)) := fun α =>
    (hLocX5 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨hNondegFirst, hNondegCoordB⟩ := nondegenerate_family_iff.mp (nondegenerate_coordinate_columns hNondegSecond)
  have hDetermined17 : ∀ α, determinedBy (coordinateColumn colors α) colors := fun α ω ω' h => by
    funext k
    simp only [coordinateColumn, h]
  have hIndepX : ∀ α, Indep (X α) (coordinateColumn colors α) := fun α => hI.mono (determined_by_family X α) (hDetermined17 α)
  have hFixedS : ∀ α, PrimeCoordinates.Invariant2 (X α) (S α (X α)) := fun α => (hS α).perm_apply_eq_of_fixes_torsion (hCoordNondeg8 α)
  have hFixedScaled2 : ∀ α, PrimeCoordinates.Invariant2 (X α) ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) :=
    fun α => fixed_by_stabilizer_smul _ ((partitionElement_fixedByStabilizer (hLocDigit α)).mono (hQuotDetermined α))
  have hFixedAll : ∀ α, PrimeCoordinates.Invariant2 (pair2 (X α) (coordinateColumn colors α)) (coordinatePartitionTerm w Ω v S X colors α) ∧
      (coordinatePartitionTerm w Ω v S X colors α).mean2 = 0 := fun α =>
    ⟨fixed_by_stabilizer_box ((fixed_by_stabilizer_box (hFixedS α) (hFixedScaled2 α)).mono (determined_by_pair_left _ _))
      ((partitionElement_fixedByStabilizer (hNondegCoordB.1 α)).mono (determined_by_pair_right _ _)), by
      unfold coordinatePartitionTerm
      rw [Filtration2.degree_box, Filtration2.degree_box, hS0 α _ (hCoordNondeg8 α), Filtration2.degree_smul, first_moment_partition_element_eq_zero _ (hLocDigit α),
        first_moment_partition_element_eq_zero _ (hNondegCoordB.1 α)]
      simp⟩
  have h := (independent_boxSum_identities w.A hB hFixedAll hFixedAll).2.1
  rw [← inner_self, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_self]
  unfold coordinatePartitionTerm
  have h0 := (gram_partition_pair_of_indep (W := w.A.toEquivariantModel) (hIndepX α) (fixed_by_stabilizer_box (hFixedS α) (hFixedScaled2 α))).2
  have e1 : norm2 (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [normFromZero_partitionElement_sq (hLocDigit α), Uniform2.H (quotient_digit_nondegenerate (hq α) (hCoordNondeg8 α)), ZMod.card]
  have e2 : norm2 (partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) ^ 2 = n * Real.log P := by
    rw [normFromZero_partitionElement_sq (hNondegCoordB.1 α), Uniform2.H (hNondegFirst α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [normOf_box_sq, normOf_box_sq, h0, normOf_smul, inner_smul_right2]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem coordinate_sum_shift_dist_le (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {colors : SampleDomain → Fin n → σ → ZMod (P : ℕ)} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (hTauLe18 : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : SampleDomain → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (shift2 (X α) (κ ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ σ₀)
    (k : Fin n) (g : ↥RenamingGroup) (hg : (∀ α, rename2 g (X α) = shift2 (X α) fun ω => ((colors ω k α).val : ℤ)) ∧ rename2 g colors = colors) :
    dist (g • coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)) (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * entropyScale (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨hNondeg23, hNondegSecond, hI⟩ := nondegenerate_pair_iff.mp hPairNondegenerate4
  obtain ⟨hCoordNondeg8, hXI⟩ := nondegenerate_family_iff.mp hNondeg23
  have hB := mutuallyIndep_coordinate_noise_pairs hPairNondegenerate4
  have hLocX5 : ∀ α, Loc (X α) := hXI.1
  have hQuotDetermined : ∀ α, determinedBy (digitQuotient (Ω α) (v α) (X α)) (X α) := fun α =>
    determined_by_comp (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hLocDigit : ∀ α, Loc (digitQuotient (Ω α) (v α) (X α)) := fun α =>
    (hLocX5 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨hNondegFirst, hNondegCoordB⟩ := nondegenerate_family_iff.mp (nondegenerate_coordinate_columns hNondegSecond)
  have hDetermined17 : ∀ α, determinedBy (coordinateColumn colors α) colors := fun α ω ω' h => by
    funext k
    simp only [coordinateColumn, h]
  have hIndepX : ∀ α, Indep (X α) (coordinateColumn colors α) := fun α => hI.mono (determined_by_family X α) (hDetermined17 α)
  have hFixedS : ∀ α, PrimeCoordinates.Invariant2 (X α) (S α (X α)) := fun α => (hS α).perm_apply_eq_of_fixes_torsion (hCoordNondeg8 α)
  have hFixedScaled2 : ∀ α, PrimeCoordinates.Invariant2 (X α) ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) :=
    fun α => fixed_by_stabilizer_smul _ ((partitionElement_fixedByStabilizer (hLocDigit α)).mono (hQuotDetermined α))
  have hFixedAll : ∀ α, PrimeCoordinates.Invariant2 (pair2 (X α) (coordinateColumn colors α)) (coordinatePartitionTerm w Ω v S X colors α) ∧
      (coordinatePartitionTerm w Ω v S X colors α).mean2 = 0 := fun α =>
    ⟨fixed_by_stabilizer_box ((fixed_by_stabilizer_box (hFixedS α) (hFixedScaled2 α)).mono (determined_by_pair_left _ _))
      ((partitionElement_fixedByStabilizer (hNondegCoordB.1 α)).mono (determined_by_pair_right _ _)), by
      unfold coordinatePartitionTerm
      rw [Filtration2.degree_box, Filtration2.degree_box, hS0 α _ (hCoordNondeg8 α), Filtration2.degree_smul, first_moment_partition_element_eq_zero _ (hLocDigit α),
        first_moment_partition_element_eq_zero _ (hNondegCoordB.1 α)]
      simp⟩
  set shifted : σ → SampleDomain → ℤ := fun α ω => ((colors ω k α).val : ℤ) with hWProduct
  set c : ℝ := σ₀ + n * (2 * entropyScale (2 * τ) T) with hc
  have hRenameFix : ∀ α, rename2 g (coordinateColumn colors α) = coordinateColumn colors α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [rename2, coordinateColumn, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have hIndepShift : ∀ α, Indep (X α) (shifted α) := fun α =>
    (hIndepX α).mono (fun _ _ h => h) (determined_by_comp (coordinateColumn colors α) fun c => ((c k).val : ℤ))
  have hShiftNondeg : ∀ α, Uniform2 (shift2 (X α) (shifted α)) := fun α =>
    (Indep.shearMatrix (hCoordNondeg8 α) (hIndepX α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have hShiftDetermined : ∀ α, determinedBy (shift2 (X α) (shifted α)) (pair2 (X α) (coordinateColumn colors α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [shift2, shifted] at h1 h2 ⊢
    rw [h1, show colors ω k α = colors ω' k α from congrFun h2 k]
  have hDeterminedShift : ∀ α, determinedBy (digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α))) (shift2 (X α) (shifted α)) := fun α =>
    determined_by_comp _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hLocShift : ∀ α, Loc (shift2 (X α) (shifted α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have hLocMapShift : ∀ α, Loc (digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α))) := fun α =>
    (hLocShift α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, coordinatePartitionTerm w Ω v S X colors α = (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) ⊞₂
      (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)) := fun α => by
    unfold coordinatePartitionTerm
    have h := (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) (hIndepX α).symm (polar_partitionElement (hNondegCoordB.1 α)) (partitionElement_fixedByStabilizer (hNondegCoordB.1 α))
      (hFixedS α) (hFixedScaled2 α)).2
    rw [box_comm, h, box_comm (partitionValue _ _)]
  have hActionEq : ∀ α, g • coordinatePartitionTerm w Ω v S X colors α = (S α (shift2 (X α) (shifted α)) ⊞₂ partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) ⊞₂
      (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α))) := fun α => by
    have hRenameComm : rename2 g (digitQuotient (Ω α) (v α) (X α)) = digitQuotient (Ω α) (v α) (rename2 g (X α)) := rfl
    rw [hswap, smul_box2, smul_box2, smul_comm, smul_partitionElement g (hNondegCoordB.1 α), smul_partitionElement g (hLocDigit α), hRenameFix, hS α g (X α) (hCoordNondeg8 α), hRenameComm,
      hg.1 α]
  have hActionProps : ∀ α, PrimeCoordinates.Invariant2 (pair2 (X α) (coordinateColumn colors α)) (g • coordinatePartitionTerm w Ω v S X colors α) ∧
      (g • coordinatePartitionTerm w Ω v S X colors α).mean2 = 0 := fun α => by
    rw [hActionEq]
    refine ⟨fixed_by_stabilizer_box (fixed_by_stabilizer_box (((hS α).perm_apply_eq_of_fixes_torsion (hShiftNondeg α)).mono (hShiftDetermined α))
      ((partitionElement_fixedByStabilizer (hNondegCoordB.1 α)).mono (determined_by_pair_right _ _))) (fixed_by_stabilizer_smul _ (((partitionElement_fixedByStabilizer (hLocMapShift α)).mono (hDeterminedShift α)).mono
      (hShiftDetermined α))), ?_⟩
    rw [Filtration2.degree_box, Filtration2.degree_box, hS0 α _ (hShiftNondeg α), Filtration2.degree_smul, first_moment_partition_element_eq_zero _ (hLocMapShift α),
      first_moment_partition_element_eq_zero _ (hNondegCoordB.1 α)]
    simp
  have hDistAction : ∀ α, dist (g • coordinatePartitionTerm w Ω v S X colors α) (coordinatePartitionTerm w Ω v S X colors α) ≤ c := fun α => by
    rw [hActionEq, hswap]
    have h1 : dist (S α (shift2 (X α) (shifted α)) ⊞₂ partitionValue w.A.toEquivariantModel (coordinateColumn colors α))
        (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (coordinateColumn colors α) (fun c => ((c k).val : ℤ)) (hIndepX α) (hNondegCoordB.1 α)
        (le_of_eq (by rw [Uniform2.H (hNondegFirst α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : prob (fun ω => digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α)) ω ≠ digitQuotient (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (prob_shift_quotient_ne_le (hq α) (hCoordNondeg8 α) (hIndepShift α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [shifted, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have hOneLeOmega : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have hVLe : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ hOneLeOmega
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have hVPos : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hTauNonneg : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have hTNonneg : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have hLogCardLe : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log hVPos hVLe) (hT α)
    have h2 : dist (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α))))
        (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ≤ 2 * entropyScale τ T :=
      partition_dist_le_of_disagreement w.A.toEquivariantModel (hLocMapShift α) (hLocDigit α) hpr (by linarith) hLogCardLe
    have hmono : entropyScale τ T ≤ entropyScale (2 * τ) T := by
      unfold entropyScale
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨hTauNonneg, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (shift2 (X α) (shifted α)) ⊞₂ partitionValue w.A.toEquivariantModel (coordinateColumn colors α))
          (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) +
          dist ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α))))
            ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) := dist_box_eq_of_compatible _ _ _ _
      _ ≤ c := by
        rw [MetricCone.dist_smul_smul, NNReal.coe_natCast]
        have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * entropyScale τ T ≤ 2 * entropyScale (2 * τ) T)) hNNonneg
        linarith
  have hd := (independent_boxSum_identities w.A hB hActionProps hFixedAll).1
  rw [smul_finset_box_sum]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (coneSum Finset.univ fun α => g • coordinatePartitionTerm w Ω v S X colors α) (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (coneSum Finset.univ fun α => g • coordinatePartitionTerm w Ω v S X colors α) (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (hDistAction α₀)
    have hsq : dist (coneSum Finset.univ fun α => g • coordinatePartitionTerm w Ω v S X colors α) (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • coordinatePartitionTerm w Ω v S X colors α) (coordinatePartitionTerm w Ω v S X colors α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hDistAction α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end ZeroEstimates.CoordinatePartitionSums
