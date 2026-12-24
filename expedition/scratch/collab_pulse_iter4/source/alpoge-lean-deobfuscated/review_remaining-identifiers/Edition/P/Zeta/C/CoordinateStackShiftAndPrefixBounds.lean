/- Reading edition
Develops flat-subcone box-sum properties and coordinate-splitting equivalences to
telescope modular shift perturbations across finite coordinate sets, and relates linearly
weighted stacked families to chains of prefix stacks.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.Zeta.C.ChainedFilterApproximation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Bounds5

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.BlockIndex3.ChainApproximation

variable {w : ZeroEstimates.Setup2}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def splitCoordEquiv2 (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem finsetBoxSum_univ_eq_box_erase {𝒦 : Set w.A.M.F} (hCone5 : FlatSubcone 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : coneSum Finset.univ u = u α ⊞₂ coneSum (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [finset_box_sum_insert_of_flat hCone5 (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem fixedByStabilizer_finsetBoxSum3 {𝒦 : Set w.A.M.F} (hCone5 : FlatSubcone 𝒦) {Δ : Type} {Z : SampleDomain → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, Invariant2 Z (u β)) : Invariant2 Z (coneSum s u) := by
  induction s using Finset.induction_on with
  | empty => rw [finsetBoxSum_empty]; exact ImportedChain.fixedByStabilizer_zero Z
  | insert a s ha ih =>
    rw [finset_box_sum_insert_of_flat hCone5 ha (fun i _ => hu i)]
    exact TowerApproximation.fixed_box (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem inFixedPolar_finsetBoxSum3 {𝒦 : Set w.A.M.F} (hCone5 : FlatSubcone 𝒦) (hN : ∀ y ∈ 𝒦, InFixedPolar y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : InFixedPolar (coneSum s u) :=
  hN _ (FlatSubcone.finsetBoxSum_mem hCone5 fun i _ => hu i)

theorem dist_shifted_family_le_entropy_error (K : ∀ α, StructuralData w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : SampleDomain → ∀ β, ZMod (q β)} {X : SampleDomain → Γ} (hUX : Uniform2 (pair2 U X)) (hUPrimeX : Uniform2 (pair2 U' X))
    (hAgreeOffAlpha : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (hPairErrorBound : prob (fun o => lift2 (fun o => U' o α) o ≠
      lift2 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (hPairCondition : prob (fun o => lift2 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + lift2 (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((StructuralData.stack K).Y U ⊞₂ partitionValue w.A.toEquivariantModel (fun o => c (X o)))
      ((StructuralData.stack K).Y U' ⊞₂ partitionValue w.A.toEquivariantModel (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : SampleDomain → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with hVDef
  set F : w.A.M.F := partitionValue w.A.toEquivariantModel (fun o => c (X o)) with hFEq5
  obtain ⟨hU, hX, hUIndepX⟩ := nondegenerate_pair_iff.1 hUX
  obtain ⟨hU', -, -⟩ := nondegenerate_pair_iff.1 hUPrimeX
  obtain ⟨hUc, hUIndep⟩ := (nondegenerate_family_iff (E := fun β o => U o β)).1 hU
  obtain ⟨hUPrimeCoordNondeg, hUPrimeFamilyIndep⟩ := (nondegenerate_family_iff (E := fun β o => U' o β)).1 hU'
  have hUCoordXNondeg : Uniform2 (pair2 (fun o => U o α) X) :=
    nondegenerate_pair_iff.2 ⟨hUc α, hX, hUIndepX.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : Uniform2 V := Uniform2.toPaired (Uniform2.pair_add_function_of_snd hUCoordXNondeg (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : SampleDomain → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with blockMatrix
  set Z' : SampleDomain → ZMod (q α) × Γ := pair2 (fun o => U o α) X with hYDef2
  have hZIndepZAlt : Indep Z Z' := by
    have h := Uniform2.comp hUX (uniform_fibers_equiv (splitCoordEquiv2 (q := q) (Γ := Γ) α))
    exact (nondegenerate_pair_iff.1 h).2.2
  have hCXLoc : Loc fun o => c (X o) := Loc.comp hX.1 c
  have hZAltFixesF : Invariant2 Z' F := Invariant2.mono (partitionElement_fixedByStabilizer hCXLoc) (fun o o' h => by
    simp only [hYDef2, pair2, Prod.mk.injEq] at h; simp only [h.2])
  have hZAltFixesYU : Invariant2 Z' (J.Y fun o => U o α) := Invariant2.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [hYDef2, pair2, Prod.mk.injEq] at h; exact h.1)
  have hZAltFixesYV : Invariant2 Z' (J.Y V) := Invariant2.mono (J.fix _ hV) (fun o o' h => by
    simp only [hYDef2, pair2, Prod.mk.injEq] at h; simp only [hVDef, h.1, h.2])
  obtain ⟨𝒦, hCone5, hmem, hN⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hUIndep
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨polar_of_firstMoment_eq_zero ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨flatSpace, hSecondSet, hModelAux, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hUPrimeFamilyIndep
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨polar_of_firstMoment_eq_zero ((K β).mean _ (hUPrimeCoordNondeg β)), (K β).fix _ (hUPrimeCoordNondeg β)⟩
  set restSum : w.A.M.F := coneSum (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with hRest
  have hUpdatedRestSumEq : coneSum (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = restSum := by
    refine finsetBoxSum_congr fun β hβ => ?_
    have hBetaNeAlpha : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [hAgreeOffAlpha _ β hBetaNeAlpha]
  have hMemFixedPolar : InFixedPolar restSum := inFixedPolar_finsetBoxSum3 hCone5 hN _ _ hmem
  have hFixedByZ : Invariant2 Z restSum := fixedByStabilizer_finsetBoxSum3 hCone5 _ _ hmem fun β hβ =>
    Invariant2.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [blockMatrix] using this)
  have hStackUSplit : (StructuralData.stack K).Y U = (J.Y fun o => U o α) ⊞₂ restSum := by
    show coneSum Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [finsetBoxSum_univ_eq_box_erase hCone5 α _ hmem, hK]
  have hStackUpdatedUSplit : (StructuralData.stack K).Y U' = (J.Y fun o => U' o α) ⊞₂ restSum := by
    show coneSum Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [finsetBoxSum_univ_eq_box_erase hSecondSet α _ hModelAux, hK, hUpdatedRestSumEq]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine ZetaTheory.SelectedCoordinatePairs.dist_partition_sums_of_affine_relation w J J (degreeVec := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hCXLoc hcard (hUc α) ?_ κ hV ?_
    · exact (hUIndepX.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using hPairCondition
  have hDistUpdatedYUToYV : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T :=
    Setup2.VanishingWeights.dist_le_of_disagreement w J J (hUPrimeCoordNondeg α) hV hp hPairErrorBound
  have hA := (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hZIndepZAlt hMemFixedPolar hFixedByZ hZAltFixesYU hZAltFixesF).2
  have hB := (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hZIndepZAlt hMemFixedPolar hFixedByZ hZAltFixesYV hZAltFixesF).2
  have hC := (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hZIndepZAlt hMemFixedPolar hFixedByZ (TowerApproximation.fixed_box hZAltFixesYV hZAltFixesF)
    (TowerApproximation.fixed_box hZAltFixesYU hZAltFixesF)).1
  rw [hStackUSplit, hStackUpdatedUSplit]
  calc dist ((J.Y fun o => U o α) ⊞₂ restSum ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ restSum ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ restSum ⊞₂ F) (J.Y V ⊞₂ restSum ⊞₂ F) +
        dist (J.Y V ⊞₂ restSum ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ restSum ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [box_comm (J.Y fun o => U o α), box_comm (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact hDistUpdatedYUToYV

end Step

section FixedPolar

variable {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ targetType : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def partialActCoord (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem comap_stack_le_of_shifts (f : Γ₀ → ∀ α, ZMod (q' α)) (hMapCondition2 : isBalancedMap f) (hLogCardLeT : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, StructuralData w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = TransferCertificate.topPath)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.VanishingWeights sc (q' α) (a α)) (hYAgreeOn : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → targetType) (c : Γ → Θ) (hSameFibers : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => partialActCoord f act S a x)
    (hPairErrorBound : ∀ (A : SampleDomain → Γ₀) (X : SampleDomain → Γ), Uniform2 (pair2 A X) → ∀ α ∈ L,
      prob (fun o => lift2 (fun o => f (act (A o) (X o)) α) o ≠
        lift2 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (hPairCondition : ∀ (A : SampleDomain → Γ₀) (X : SampleDomain → Γ), Uniform2 (pair2 A X) → ∀ α ∈ L,
      prob (fun o => lift2 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + lift2 (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (TransferCertificate.comap2 f hMapCondition2 (StructuralData.stack K)) (fibreReweight 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X hAX => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have hPartitionGEqC : partitionValue w.A.toEquivariantModel (fun o => g (X o)) = partitionValue w.A.toEquivariantModel (fun o => c (X o)) :=
    partitionElement_eq_of_refines (fun o o' h => (hSameFibers _ _).2 h) (fun o o' h => (hSameFibers _ _).1 h)
  have hYGPartitionEq : (fibreReweight (w := w) 1 g).Y X = partitionValue w.A.toEquivariantModel (fun o => c (X o)) := by
    rw [fibreReweight_Y, one_smul, hPartitionGEqC]
  have hUpdatedPairNondeg : ∀ S : Finset σ, Uniform2 (pair2 (fun o => partialActCoord f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (partialActCoord f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (partialActCoord f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, hLogCardLeT]
    exact Uniform2.comp hAX (uniform_fibers_equiv (Equiv.ofBijective _ hb))
  have hDistBoundOnSubsets : ∀ S ⊆ L, dist ((StructuralData.stack K).Y (fun o => partialActCoord f act ∅ (A o) (X o)) ⊞₂
      partitionValue w.A.toEquivariantModel (fun o => c (X o)))
      ((StructuralData.stack K).Y (fun o => partialActCoord f act S (A o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro hInsertSubsetL
      have hAlphaMemL : α ∈ L := hInsertSubsetL (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => hInsertSubsetL (Finset.mem_insert_of_mem hβ))
      have h2 := dist_shifted_family_le_entropy_error (sc := sc) K α (J α) (hYAgreeOn α hAlphaMemL) c hcard (κ α) (hUpdatedPairNondeg S) (hUpdatedPairNondeg (insert α S))
        (fun o β hβ => by simp [partialActCoord, Finset.mem_insert, hβ]) hp
        (by
          have := hPairErrorBound A X hAX α hAlphaMemL
          simpa [partialActCoord, hα] using this)
        (by
          have := hPairCondition A X hAX α hAlphaMemL
          simpa [partialActCoord, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => partialActCoord f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [partialActCoord]
  have hL : (StructuralData.stack K).Y (fun o => partialActCoord f act L (A o) (X o)) = (StructuralData.stack K).Y (fun o => f (act (A o) (X o))) := by
    show coneSum Finset.univ _ = coneSum Finset.univ _
    refine finsetBoxSum_congr fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [partialActCoord, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have hDistBoundAtL := hDistBoundOnSubsets L le_rfl
  rw [h0, hL] at hDistBoundAtL
  show dist ((StructuralData.stack K).Y (fun o => f (A o)) ⊞₂ (fibreReweight (w := w) 1 g).Y X)
    ((StructuralData.stack K).Y (fun o => f (act (A o) (X o))) ⊞₂ (fibreReweight (w := w) 1 g).Y X) ≤ _
  rw [hYGPartitionEq]
  exact hDistBoundAtL

end FixedPolar

section AuxiliaryLemmas8

theorem eq_of_gram_eq_on {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (hWitness : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, pairing2 z u = pairing2 z v) : u = v := by
  have h1 := h u hu
  have h2 := h v hWitness
  have hd := dist_sq_eq_norm_sq_sub_inner u v
  rw [← inner_self, ← inner_self] at hd
  have hc : pairing2 v u = pairing2 u v := inner_comm v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def prefixStack (K : ∀ α : Fin κ × Fin (m + 1), StructuralData w (ZMod (q α))) (i' : ℕ) : StructuralData w (∀ α, ZMod (q α)) :=
  StructuralData.stack fun α => if (α.2 : ℕ) ≤ i' then K α else TransferCertificate.topPath

theorem chain_of_normal_eq_finsetBoxSum {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (hCone5 : FlatSubcone 𝒦) (t : ℕ → StructuralData w Γ)
    (X : SampleDomain → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (chainPartialSum t n).Y X = coneSum (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, finsetBoxSum_empty]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, finset_box_sum_insert_of_flat hCone5 (by simp) hmem]
    show (chainPartialSum t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), box_comm]

theorem weighted_stack_approx_prefix_chain (K : ∀ α : Fin κ × Fin (m + 1), StructuralData w (ZMod (q α))) :
    TransferCertificate.ControlledApprox (StructuralData.stack fun α => StructuralData.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (chainPartialSum (prefixStack K) m) 0 := by
  classical
  intro X hX
  obtain ⟨hXCoordNondeg2, hXFamilyIndep⟩ := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, hCone5, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hXFamilyIndep
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨polar_of_firstMoment_eq_zero ((K α).mean _ (hXCoordNondeg2 α)), (K α).fix _ (hXCoordNondeg2 α)⟩
  have hConditionalYEval : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else TransferCertificate.topPath).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have hTruncatedTermMem : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact hCone5.zero
  have hpi : ∀ i', (prefixStack K i').Y X =
      coneSum Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show coneSum Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else TransferCertificate.topPath).Y fun o => X o α) = _
    exact finsetBoxSum_congr fun α _ => hConditionalYEval i' α
  have hTruncatedSumMem : ∀ i', (prefixStack K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact FlatSubcone.finsetBoxSum_mem hCone5 fun α _ => hTruncatedTermMem i' α
  rw [chain_of_normal_eq_finsetBoxSum hCone5 _ X m fun i _ => hTruncatedSumMem i]
  have hL : (StructuralData.stack fun α => StructuralData.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      coneSum Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have hWeightedSumMem : (coneSum Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    FlatSubcone.finsetBoxSum_mem hCone5 fun α _ => hCone5.smul _ _ (hmem α)
  have hRangeSumMem : (coneSum (Finset.range m) fun i => (prefixStack K i).Y X) ∈ 𝒦 :=
    FlatSubcone.finsetBoxSum_mem hCone5 fun i _ => hTruncatedSumMem i
  rw [eq_of_gram_eq_on hWeightedSumMem hRangeSumMem ?_, dist_self]
  intro z hz
  rw [DigitPartitionGeometry.gram_finset_box_sum hCone5 hz (fun α _ => hCone5.smul _ _ (hmem α)),
    DigitPartitionGeometry.gram_finset_box_sum hCone5 hz (fun i _ => hTruncatedSumMem i)]
  simp_rw [hpi, DigitPartitionGeometry.gram_finset_box_sum hCone5 hz (fun α _ => hTruncatedTermMem _ α), inner_smul_right2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hGramSumEq : ∑ i ∈ Finset.range m, pairing2 z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * pairing2 z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hGramSumEq]
  have hFilterRangeEqIco : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [hFilterRangeEqIco, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end AuxiliaryLemmas8

end ZetaTheory.Bounds5
