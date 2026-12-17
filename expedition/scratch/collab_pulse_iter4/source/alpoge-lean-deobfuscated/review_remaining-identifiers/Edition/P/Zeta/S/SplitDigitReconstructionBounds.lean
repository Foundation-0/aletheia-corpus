/- Reading edition
Combines probability bounds, additive frame maps and integer lift coordinates to control
residue mismatches, shifted reconstruction errors and distances between partition
elements.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.J.JointResidueDecomposition
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.ProfileSplitting.DigitReconstruction

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem prob_mono10 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

theorem prob_or_le_add2 (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem prob_exists_le_sum8 {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem frame_map_add {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    evalBasisCoords b ρ (x + y) = evalBasisCoords b ρ x + evalBasisCoords b ρ y := by
  funext τ
  simp only [evalBasisCoords, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem repr_integer_lift_apply {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : ResidueVector D n) (j : D) : b.repr (ZeroEstimates.Field.lift2 b x) j = ((x j).val : ℤ) := by
  unfold ZeroEstimates.Field.lift2
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem max_coord_abs_integer_lift_le {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : ResidueVector D n) : maxCoordAbs b (ZeroEstimates.Field.lift2 b x) ≤ n := by
  unfold maxCoordAbs
  refine Finset.sup_le fun j _ => ?_
  rw [repr_integer_lift_apply, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def rho2 (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem frame_mismatch_le_decode_error (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → ResidueVector w.D ((P : ℕ) ^ n) × Θ α → ResidueVector w.D (q α)}
    (hDiffAnti : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : SampleDomain → (α : σ) → ResidueVector w.D (q α)} {F : SampleDomain → σ → ResidueVector w.D ((P : ℕ) ^ n)} {Q : SampleDomain → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F o α) τ' ≠ w.evalOrZero P n (τ' • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (Z o α))) ≤
      prob (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine prob_mono10 fun o ho heq => ho ?_
  rw [heq, gather_lift_eq_realFrame w hP n _ (F o α) (hDiffAnti α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem bounds_sum_elim_integer_lift (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ targetType : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (targetType α)] {dec : (α : σ) → ResidueVector w.D ((P : ℕ) ^ n) × Θ α → ResidueVector w.D (q α)}
    {decodeAux : (α : σ) → ResidueVector w.D ((P : ℕ) ^ n) × targetType α → ResidueVector w.D (q' α)}
    (hDiffAnti : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (hDecodeLift : ∀ α e θ j, (((decodeAux α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : SampleDomain → (α : σ) → ResidueVector w.D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector w.D (q' α)}
    {F F' : SampleDomain → σ → ResidueVector w.D ((P : ℕ) ^ n)} {Q : SampleDomain → (α : σ) → Θ α} {Q' : SampleDomain → (α : σ) → targetType α}
    (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q'))) {t : ℝ}
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, prob (fun o => X' o α ≠ decodeAux α (F' o α, Q' o α)) ≤ t) :
    w.Bounds5 P n t (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (scaledComponent w fun γ o => Split2.pairFamily Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨hPairFQ, hSecondNondeg3, hI⟩ := nondegenerate_pair_iff.1 hU
  have hP2 : Uniform2 (pair2 F F') := nondegenerate_pair_iff.2 ⟨Locality.nondegenerate_fst_of_pair hPairFQ, Locality.nondegenerate_fst_of_pair hSecondNondeg3,
    hI.mono (Locality.fst_factors_through_pair F Q) (Locality.fst_factors_through_pair F' Q')⟩
  let copySumEquiv2 : ResidueVector w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.conjugate_reduction_bijective hP n)
  let e : (σ → ResidueVector w.D ((P : ℕ) ^ n)) × (σ → ResidueVector w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) copySumEquiv2).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert Locality.nondegenerate_comp_equiv hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (frame_mismatch_le_decode_error w hP hDiffAnti (Q := Q) γ τ').trans (hDataZ γ)
    · exact (frame_mismatch_le_decode_error w hP hDecodeLift (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem shifted_frame_mismatch_le (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ targetType : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (targetType α)] {dec : (α : σ) → ResidueVector w.D ((P : ℕ) ^ n) × Θ α → ResidueVector w.D (q α)}
    {decodeAux : (α : σ) → ResidueVector w.D ((P : ℕ) ^ n) × targetType α → ResidueVector w.D (q' α)}
    (hDiffAnti : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (hDecodeLift : ∀ α e θ j, (((decodeAux α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : SampleDomain → (α : σ) → ResidueVector w.D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector w.D (q' α)} (hPairZXPrime : Uniform2 (pair2 Z X'))
    {F F' : SampleDomain → σ → ResidueVector w.D ((P : ℕ) ^ n)} {Q : SampleDomain → (α : σ) → Θ α} {Q' : SampleDomain → (α : σ) → targetType α}
    (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q'))) {s s' : σ → ℝ}
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, prob (fun o => X' o α ≠ decodeAux α (F' o α, Q' o α)) ≤ s' α) :
    (Uniform2 fun o (i : σ × (L ≃ₐ[ℚ] L)) => evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F o i.1) i.2 +
        evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F o α) τ' +
          evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F' o α) τ' ≠
            w.evalOrZero P n (τ' • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (shiftByElement (w.galoisConjugateBasis 1) (Z o α) (ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨hPairFQ, hSecondNondeg3, hI⟩ := nondegenerate_pair_iff.1 hU
  have hIndepF : Indep F' F :=
    (hI.mono (Locality.fst_factors_through_pair F Q) (Locality.fst_factors_through_pair F' Q')).symm
  have hsum : Uniform2 fun o α => F o α + F' o α := by
    convert (Indep.shearMatrix (Locality.nondegenerate_fst_of_pair hSecondNondeg3) hIndepF fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let copySumEquiv2 : ResidueVector w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.conjugate_reduction_bijective hP n)
    let e : (σ → ResidueVector w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) copySumEquiv2).trans (Equiv.curry _ _ _).symm
    convert Locality.nondegenerate_comp_equiv hsum e using 1
    funext o i
    exact (congrFun (frame_map_add (w.galoisConjugateBasis 1) (rho2 w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨hZNondeg2, -, hPairIndep⟩ := nondegenerate_pair_iff.1 hPairZXPrime
  have hZCoordNondeg : Uniform2 fun o => Z o α := ((nondegenerate_family_iff (E := fun α o => Z o α)).1 hZNondeg2).1 α
  have hZLiftXIndep : Indep (fun o => Z o α) (fun o => ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α)) :=
    hPairIndep.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) hZCoordNondeg hZLiftXIndep (B := q' α) fun o => max_coord_abs_integer_lift_le (w.galoisConjugateBasis 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = decodeAux α (F' o α, Q' o α) →
      ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (shiftByElement (w.galoisConjugateBasis 1) (Z o α) (ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α))) =
        ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (Z o α) + ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α) →
      evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F o α) τ' + evalBasisCoords (w.galoisConjugateBasis 1) (rho2 w P hP n) (F' o α) τ' =
        w.evalOrZero P n (τ' • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (shiftByElement (w.galoisConjugateBasis 1) (Z o α) (ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, gather_lift_eq_realFrame w hP n _ (F o α) (hDiffAnti α _ _) τ',
      gather_lift_eq_realFrame w hP n _ (F' o α) (hDecodeLift α _ _) τ']
    rfl
  calc _ ≤ prob (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ decodeAux α (F' o α, Q' o α)) ∨
          ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (shiftByElement (w.galoisConjugateBasis 1) (Z o α) (ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α))) ≠
            ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (Z o α) + ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α)) :=
        prob_mono10 fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := prob_or_le_add2 _ _
    _ ≤ _ := add_le_add (prob_or_le_add2 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hDataZ α) (hX α)) hw

theorem dist_partition_element_pair_le {K : Type} [Field K] (W : EquivariantModel K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (evalBasisCoords b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : SampleDomain → (α : σ) → ResidueVector D (q α)} (hZNondeg : Uniform2 Z)
    {dec : (α : σ) → ResidueVector D m × Θ α → ResidueVector D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : SampleDomain → σ → ResidueVector D m} {Q : SampleDomain → (α : σ) → Θ α} (hPairFQ : Uniform2 (pair2 F Q)) {s : σ → ℝ}
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (partitionValue W Z) (partitionValue W (pair2 (fun o (i : σ × T) => evalBasisCoords b ρ (F o i.1) i.2) Q)) ≤
      2 * hKBound6 (∑ α, s α) (Real.log (Fintype.card ((α : σ) → ResidueVector D (q α)))) := by
  have hPairPartitionEq : partitionValue W (pair2 (fun o (i : σ × T) => evalBasisCoords b ρ (F o i.1) i.2) Q) = partitionValue W (pair2 F Q) := by
    refine partitionElement_eq_of_refines (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => evalBasisCoords b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => evalBasisCoords b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
  set G : SampleDomain → (α : σ) → ResidueVector D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have hKerPairEqKerG : Setoid.ker (pair2 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have hPartitionEq : partitionValue W (pair2 F Q) = partitionValue W G := by unfold partitionValue; rw [hKerPairEqKerG]
  rw [hPairPartitionEq, hPartitionEq]
  have hGLoc : Loc G := hPairFQ.1.comp fun x : (σ → ResidueVector D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : SampleDomain → (α : σ) → ResidueVector D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ResidueVector D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (hDataZ α)
  refine dist_partitionElement_le_of_prob_ne W hZNondeg.1 hGLoc (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (prob_mono10 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((prob_exists_le_sum8 _).trans (Finset.sum_le_sum fun α _ => hDataZ α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end ZetaTheory.GridApproximation.ProfileSplitting.DigitReconstruction
