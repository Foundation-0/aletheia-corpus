/- Reading edition
Splits modular boxes bijectively into pairs and single coordinates, proves compatibility
with sheared graded families, and establishes filtration bounds for the resulting
components.
-/

module
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.B.BalancedStackFilteredShift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

section ScaledLevelEstimates

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ)

def SplitFactor (q : σ → ℕ) : Pl ⊕ Rest → Type
  | Sum.inl π => Box fun i : Fin 2 => q (pairCoord3 e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance SplitFactor.instFintypeSplitFactor (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (SplitFactor e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, SplitFactor e q x
  | Sum.inl π => fun i => X (pairCoord3 e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem split_injective (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (pairCoord3 e π i)) = fun i => X' (pairCoord3 e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem card_split_factor (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ Rest) :
    Fintype.card (SplitFactor e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (pairCoord3 e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (pairCoord3 e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem split_bijective [Fintype σ] [Fintype Pl] [Fintype Rest] [DecidableEq (Pl ⊕ Rest)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨split_injective e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [card_split_factor, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem nondegenerate_split_family [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype Rest] [DecidableEq (Pl ⊕ Rest)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : SampleDomain → Box q} (hX : Uniform2 X) : Uniform2 fun o => split e q (X o) :=
  AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX (Equiv.ofBijective _ (split_bijective e q))

end ScaledLevelEstimates

section AuxiliaryLemmas8

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ)

private theorem eq_of_gram_equalities {w : ZeroEstimates.Setup2} {A B : w.A.M.F} (hA : pairing2 A A = pairing2 A B) (hB : pairing2 B A = pairing2 B B) :
    A = B := by
  have h1 : pairing2 A B = pairing2 B A := by unfold pairing2; rw [dist_comm]; ring
  have hGramAA : pairing2 A A = norm2 A ^ 2 := by unfold pairing2; simp
  have hGramBB : pairing2 B B = norm2 B ^ 2 := by unfold pairing2; simp
  have hAB : pairing2 A B = (norm2 A ^ 2 + norm2 B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem finset_box_sum_mem {w : ZeroEstimates.Setup2} {K : Set w.A.M.F} (hK : FlatSubcone K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : coneSum s u ∈ K := by
  unfold coneSum
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem pair_shear_eq_global_shear {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (singlePairEquiv.shearMatrix u (fun i => Y (pairCoord3 e π i)) i : ZMod (Q (pairCoord3 e π i))) =
      e.shearMatrix u Y (pairCoord3 e π i) := by
  show singlePairEquiv.shear5 u (fun i => Y (pairCoord3 e π i)) i = e.shear5 u Y (e (Sum.inl (π, i)))
  unfold PairDecomposition.shear5
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem rest_not_paired (i : Rest) : ¬ e.IsUpperIndex (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end AuxiliaryLemmas8

section LiftApproximation


variable {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ Rest)] (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def rounding_balance_identity (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) : ∀ x, StructuralData w (SplitFactor e Q x)
  | Sum.inl π => shearedFamily singlePairEquiv (fun i => J (pairCoord3 e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem sheared_stack_eq_split_stack (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) (X : SampleDomain → Box Q) (hX : Uniform2 X) :
    (shearedFamily e J u).Y X = (StructuralData.stack (rounding_balance_identity e J u)).Y fun o => split e Q (X o) := by
  set S : SampleDomain → Box Q := fun o => e.shearMatrix u (X o) with hSEq3
  have hS : Uniform2 S := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) X hX
  have hSc := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with hxDef
  have hN : ∀ α, InFixedPolar (x α) ∧ Invariant2 (fun o => S o α) (x α) := fun α =>
    ⟨polar_of_firstMoment_eq_zero ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_flatSubcone_of_indep hSc.2 hN
  set g : Pl ⊕ Rest → w.A.M.F :=
    Sum.elim (fun π => coneSum Finset.univ fun i : Fin 2 => x (pairCoord3 e π i)) (fun i => x (e (Sum.inr i)))
    with hgDef
  have hL : (shearedFamily e J u).Y X = coneSum Finset.univ x := rfl
  have hR : (StructuralData.stack (rounding_balance_identity e J u)).Y (fun o => split e Q (X o)) = coneSum Finset.univ g := by
    show coneSum _ _ = coneSum _ _
    apply AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_congr
    intro y _
    rcases y with π | i
    · show coneSum Finset.univ (fun i : Fin 2 =>
          (J (pairCoord3 e π i)).Y fun o => singlePairEquiv.shearMatrix u (fun i => X o (pairCoord3 e π i)) i) = _
      apply AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_congr
      intro i _
      show (J (pairCoord3 e π i)).Y _ = (J (pairCoord3 e π i)).Y _
      congr 1
      funext o
      exact pair_shear_eq_global_shear e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.shear_matrix_of_not_upper u (X o) _ (rest_not_paired e i)).symm
  rw [hL, hR]
  have hGMemK : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact finset_box_sum_mem hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : coneSum Finset.univ x ∈ K := finset_box_sum_mem hK _ _ fun i _ => hxK i
  have hBK : coneSum Finset.univ g ∈ K := finset_box_sum_mem hK _ _ fun y _ => hGMemK y
  have key : ∀ z ∈ K, pairing2 z (coneSum Finset.univ x) = pairing2 z (coneSum Finset.univ g) := by
    intro z hz
    rw [AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.gram_finset_box_sum hK hz (fun i _ => hxK i),
      AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.gram_finset_box_sum hK hz (fun y _ => hGMemK y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = pairing2 z (coneSum Finset.univ fun i : Fin 2 => x (pairCoord3 e π i))
    rw [AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.gram_finset_box_sum hK hz (fun i _ => hxK _)]
    rfl
  exact eq_of_gram_equalities (key _ hAK) (key _ hBK)

theorem saturated_shear_eq_split_stack {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, StructuralData w (ZMod (Q α))) (X : SampleDomain → Box Q) (hX : Uniform2 X) :
    (TransferCertificate.averagedStructuralData hν pt t R fun v => shearedFamily e J (ν v)).Y X =
      (TransferCertificate.averagedStructuralData hν pt t R fun v => StructuralData.stack (rounding_balance_identity e J (ν v))).Y fun o => split e Q (X o) := by
  show TransferCertificate.averagedFiberValue hν pt t R _ X = TransferCertificate.averagedFiberValue hν pt t R _ _
  unfold TransferCertificate.averagedFiberValue TransferCertificate.truncatedChartData
  simp only [sheared_stack_eq_split_stack e J _ X hX]

theorem split_family_witt_filtered_shifted {sc : InfiniteDepthScaling} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ Rest) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    TransferCertificate.HasUniformBoundedApproximation (rounding_balance_identity e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.tPowInvPos.le
  rcases x with π | i
  · have h := ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift.balanced_comap_stack_filtered_shift (fun i : Fin 2 => J (pairCoord3 e π i))
      (singlePairEquiv.shearMatrix u) (singlePairEquiv.shear_matrix_balanced u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.hundred_le_T, sc.threshold_le_half])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : isBalancedMap g := TransferCertificate.uniform_fibers_equiv (Equiv.funUnique Unit _).symm
    have h := ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift.balanced_comap_stack_filtered_shift (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, hVCond, hd⟩ := h X hX
    refine ⟨v, hVCond, ?_⟩
    have hY : (TransferCertificate.comap2 g hg (StructuralData.stack fun _ : Unit => (J (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData)).Y X =
        (J (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y X := by
      show coneSum Finset.univ _ = _
      rw [Finset.univ_unique, AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_singleton]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end LiftApproximation

end ZetaTheory.GradedFamilyTransfer
