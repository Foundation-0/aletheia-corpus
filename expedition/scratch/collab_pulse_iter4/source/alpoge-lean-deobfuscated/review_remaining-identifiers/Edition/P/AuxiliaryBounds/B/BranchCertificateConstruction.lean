/- Reading edition
Builds a branch test family from shear matrices with bounded house, replacing noninjective
index maps by a default family, and links the growth property to injectivity of orbit
points.
-/

module
public import P.AuxiliaryBounds.B.BalancedLatticeSampling
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.G.GeneralPositionOrbitData
public import P.AuxiliaryBounds.I.InjectiveBranchSampleConstruction
public import P.AuxiliaryBounds.P.PartitionNormLogBounds
public import P.AuxiliaryBounds.B.BranchBoxHouseAndNonvanishing
public import P.AuxiliaryBounds.M.ModularBranchGrowthCriterion

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)
variable {H' k : ℕ} {G : Subgroup RenamingGroup} [Fintype G]

def constIndexMap (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def defaultIndexFamily (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.constIndexMap hk i), 1)

theorem house_shear_entry_le {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have hHouseOne : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have hHouseZero : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [hHouseOne, hHouseZero, hneg] <;> push_cast <;> linarith

end Setup2

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)
variable {H' k : ℕ} {G : Subgroup RenamingGroup} [Fintype G]

open Classical in
def injectiveOrDefault (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.branchSpace (w.decodeTaggedCoefficients β (x i).1)) then x else w.defaultIndexFamily hk

theorem injectiveOrDefault_injective (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.branchSpace (w.decodeTaggedCoefficients β (T.injectiveOrDefault β hk x i).1)) := by
  unfold injectiveOrDefault
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.galoisConjugateBasis β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.galoisConjugateBasis β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.hMZeroPos2.ne'
    simp only [defaultIndexFamily, constIndexMap, decodeTaggedCoefficients, positiveBoxLift, BranchCertificate.branchSpace, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem loc_isogenyPartition (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.affineBranchValue β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.branch_lift_local β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.branch_lift_local β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [BranchCertificate.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [BranchCertificate.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold BranchCertificate.affineBranchValue BranchCertificate.scaledDifferenceQuotient
  rw [e0, e2]

theorem norm_isogenyPartition_le (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    norm2 (w.W.F (PartitionPath.F (Setoid.ker (T.affineBranchValue β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact ZeroEstimates.Field.Quantitative2.PartitionNormBounds.norm_kernel_partition_le T β hY hN l

theorem norm_moved_scaled_partition_le {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : RenamingGroup) :
    norm2 (w.W.F (((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).rescaleTime θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact ZeroEstimates.Field.Quantitative2.PartitionNormBounds.norm_moved_partition_le w hY hN hθ hθ₁ g

theorem moved_scaled_partition_adapted {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : RenamingGroup) :
    (((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).rescaleTime θ).move g.1).IsFinitelyAdapted := by
  exact ZeroEstimates.BranchSampleConstruction.moved_scaled_neg_step_adapted Y (w.cosetFiberSize Y N') hθ g

def branchTestFamily (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hHouseLeYSq : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hBranchNeZero : ∀ b : Bool × (w.D → Fin H'), T.branchSpace (w.decodeTaggedCoefficients β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    ModularBranchData w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  mappedLift i := !![1, -T.branchSpace (w.decodeTaggedCoefficients β (T.injectiveOrDefault β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  pairwise_first_rows_independent i j hij h := hij (T.injectiveOrDefault_injective β hD hk x (by simpa [eq_comm] using h))
  houseBound3 v i j := Setup2.house_shear_entry_le (L := L) (by omega) (hHouseLeYSq _) i j
  pathIdentity := rfl
  scaledPartitionFamily i := PartitionPath.F (Setoid.ker (T.affineBranchValue β N' (w.decodeTaggedCoefficients β (T.injectiveOrDefault β hk x i).1)))
  secondPath i := ((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).rescaleTime θ).move ((T.injectiveOrDefault β hk x i).2 : RenamingGroup).1
  plus i := ⟨partitionPath_isAdapted (T.loc_isogenyPartition β _), BranchCertificate.moved_scaled_partition_adapted (w := w) (Y := Y) (N' := N') hθ _⟩
  norm_le_of_boundedBy i := ⟨T.norm_isogenyPartition_le β hY hN _, BranchCertificate.norm_moved_scaled_partition_le (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using hBranchNeZero _

theorem house_branch_le_sq (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supportedSet) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ≤ w.rootScale Y)
    (h2 : 2 * w.supportedSet * w.rootScale Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.branchBoxWidth Y S))) :
    NumberField.house ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact ZeroEstimates.Field.Quantitative2.BranchSampleConstruction.house_branch_value_le_sq T β hc1 hd hζ hS h3 h2 b

theorem branch_ne_zero (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.supportedSet) (hd : (Fintype.card w.D : ℝ) ≤ w.supportedSet)
    (hS : 100 ≤ S) (hc : w.supportedSet ^ 10 ≤ S) (h3 : 3 * w.supportedSet ^ 2 * w.branchBoxWidth Y S ≤ w.rootScale Y)
    (b : Bool × (w.D → Fin (w.branchBoxWidth Y S))) :
    T.branchSpace (w.decodeTaggedCoefficients β b) ≠ 0 := by
  exact ZeroEstimates.Field.Quantitative2.BranchSampleConstruction.branch_value_ne_zero T β hc1 hd hS hc h3 b

theorem growth_iff_injective_orbit (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hHouseLeYSq : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hBranchNeZero : ∀ b : Bool × (w.D → Fin H'), T.branchSpace (w.decodeTaggedCoefficients β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.Support2 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.branchTestFamily β N' t θ hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x).Good P ↔
      IsInjectiveInSet (GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G) (GeneralPosition2.excludedProjectivePoints (P : ℕ) N'') (T.injectiveOrDefault β hk x) := by
  exact ZeroEstimates.Field.Quantitative2.ModularBranchGrowth.isGrowthFunction_iff_orbit_injective (G := G) T β (T.branchTestFamily β N' t θ hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x)
    (T.injectiveOrDefault β hk x) (fun _ => rfl) hIn hP hn hoff

theorem injectiveOrDefault_eq_self (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : IsInjectiveInSet (GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G) (GeneralPosition2.excludedProjectivePoints (P : ℕ) N'') x) :
    T.injectiveOrDefault β hk x = x := by
  unfold injectiveOrDefault
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, GeneralPosition2.orbitPoint5, BranchCertificate.normalizedBranchResidue, hij]

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
