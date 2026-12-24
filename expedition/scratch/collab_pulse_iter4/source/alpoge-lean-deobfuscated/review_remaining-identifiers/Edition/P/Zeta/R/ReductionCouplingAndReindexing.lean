/- Reading edition
Constructs reductions of nondegenerate residue families to smaller moduli that stay
independent of side data and rarely disagree with the integer reduction, plus reindexing,
swapping and dropping lemmas for approximation predicates.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.W.WeightFamilySizeConditions
public import P.ZeroEstimates.W.WeightCalculusForApproximations
public import P.ZeroEstimates.R.RealizationComponentDropAndExtraction
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.B.BalancedSplittingIntoResiduesAndQuotients
public import P.ZeroEstimates.C.ConeStabilizerProjectionAndScaleBounds
public import P.Zeta.S.SplitProfileShiftChains

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ReductionCoupling

theorem nondegenerate_comp_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (hE : Uniform2 E) (e : Γ ≃ Δ) :
    Uniform2 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem exists_reduction_close_indep {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → SampleDomain → ZMod (q k)} (hX : Uniform2 fun o k => X k o) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → SampleDomain → ZMod m, Uniform2 (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, prob (fun o => E k o ≠ project2 m (lift2 (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, hENondeg2, hind, hpr⟩ := ZeroEstimates.exists_independent_residue_decoder hX hDataZ hXZ hm
  refine ⟨E, nondeg_of_pair_nondeg hENondeg2, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => lift_mismatch_le_of_mod (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem exists_indep_conjugates_near_residues (w : Setup2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.SubFamily)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : Uniform2 fun o α => X α o) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.galoisIntegerLift 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let coordModulus : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (coordModulus k) := fun k => inferInstanceAs (NeZero (q k.1))
  let coordX : (k : ν × w.D) → SampleDomain → ZMod (coordModulus k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → ResidueVector w.D (q α)) ≃ ((k : ν × w.D) → ZMod (coordModulus k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCoordNondeg : Uniform2 fun o k => coordX k o := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX e
  have hFamilyIndepZ : Indep (fun o k => coordX k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨events, hENondeg, hEIndep, hPair⟩ := exists_reduction_close_indep (q := coordModulus) (X := coordX) hCoordNondeg hDataZ hFamilyIndepZ (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → ResidueVector w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : SampleDomain → ν → ResidueVector w.D m := fun o => e' fun k => events k o
  have hY : Uniform2 Y := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hENondeg e'
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  refine ⟨fun i o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hb hY
  · have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.evalOrZero, dif_pos hP]; rfl
    have hsub : ∀ o, evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (Y o α) τ' ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X α) o) →
        ∃ j : w.D, events (α, j) o ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.lift2 (coordX (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have hYCoordEq : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [hYCoordEq, hrd]
      simp only [evalBasisCoords, reductionMap, Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (Y o α) τ' ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X α) o))
        ≤ prob (fun o => ∃ j : w.D, events (α, j) o ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.lift2 (coordX (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, prob (fun o => events (α, j) o ≠ project2 m (AuxiliaryTheory.PrimeCoordinates.lift2 (coordX (α, j))) o) :=
          ConjugateApproximation.prob_exists_finset_le_sum _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (hPair (α, j)).trans ?_
          have hQPos15 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hQPos15 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine hEIndep.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (e' (fun k => events k o) i.1) i.2 = evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (e' (fun k => events k o') i.1) i.2
    rw [h.2]

theorem shiftChain_reindex {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → SampleDomain → 𝓞 L}
    (h : w.ShiftChainCondition ω S n a V) (eq : ι ≃ κ) : w.ShiftChainCondition ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      Uniform2.reindex3 hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem prime_pow_le_modulus {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.SizeParams ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have hPPowPos := pow_pos hP0 n
  have hOneLeSPowTwenty : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end ReductionCoupling

open Classical in
theorem HasUniformApprox.swap {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : HasUniformProfileBounds ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : HasUniformApprox w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    HasUniformApprox w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let swapSumEquiv : ((γ : σ' ⊕ σ) → ResidueVector w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → ResidueVector w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → SampleDomain → ResidueVector w.D (Sum.elim q q' γ) := fun γ o => swapSumEquiv (fun δ => X δ o) γ
  have hY : Uniform2 fun o γ => Y γ o := ReductionCoupling.nondegenerate_comp_equiv hX swapSumEquiv
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := Setup2.HasWeightedApprox.reindex3 hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : scaledComponent w X = scaledComponent w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem HasUniformApprox.drop {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : HasUniformProfileBounds ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.SizeParams ω S n (Sum.elim q q'))
    (hEventually17 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : HasUniformApprox w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    HasUniformApprox w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := exists_nondegenerate_indep ((α : σ') → ResidueVector w.D (q' α)) hX.1
  let Y' : (α : σ') → SampleDomain → ResidueVector w.D (q' α) := fun α o => Y o α
  let combinedMap : (γ : σ ⊕ σ') → SampleDomain → ResidueVector w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => SampleDomain → ResidueVector w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : Uniform2 fun o α => X α o := by convert hX
  have hU : Uniform2 fun o γ => combinedMap γ o := by
    have := Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => ResidueVector w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have hPPowLeModulus : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := ReductionCoupling.prime_pow_le_modulus hS1 hq
  have hProductCardLeS : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have hLeftConditions : HasUniformProfileBounds ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      hProductCardLeS, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (scaledComponent w X) (scaledComponent w Y') = scaledComponent w combinedMap ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have hCombinedShift : w.HasWeightedApprox ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (scaledComponent w X) (scaledComponent w Y')) B e := by
    rw [e1, e2]; exact Setup2.HasWeightedApprox.reindex3 hs (h combinedMap (by convert hU)) eq
  have htJ : w.ShiftChainCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (scaledComponent w X) (scaledComponent w Y')) := by
    rw [e1, e2]
    exact ReductionCoupling.shiftChain_reindex (ProfileSplitting.shift_chain_of_modulus_bounds hS1 hreg.2.1 hs hPPowLeModulus hEventually17 (by convert hU)) eq
  have htA : w.ShiftChainCondition ω S n a (scaledComponent w X) :=
    ProfileSplitting.shift_chain_of_modulus_bounds hS1 hreg.2.1 hLeftConditions (fun α => hPPowLeModulus (Sum.inl α)) (fun α => hEventually17 (Sum.inl α)) hX
  refine Setup2.HasWeightedApprox.drop hreg htJ htA ?_ hB he hCombinedShift
  intro P hP
  have hSp : P ∈ w.SubFamily := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with hQEq5
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (hPPowLeModulus γ P hP) (Nat.ceil_le.2 (hEventually17 γ P hP))
  have hQPos15 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have hCardPPowSPowLeQ : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hCardPPowDivQLe : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ tau2 S := by
    rw [div_le_iff₀ hQPos15, ZeroEstimates.tau2, inv_pow]
    have hSPowTwentyPos : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left hCardPPowSPowLeQ (inv_nonneg.2 hSPowTwentyPos.le)
  obtain ⟨E, hE, hiX⟩ := ReductionCoupling.exists_indep_conjugates_near_residues w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', hEPrime, hEPrimeRelation⟩ := ReductionCoupling.exists_indep_conjugates_near_residues w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have hEIndepEPrime : Indep (fun o i => E i o) (fun o i => E' i o) :=
    hEPrimeRelation.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨nondeg_sum_elim_of_indep hE.1 hEPrime.1 hEIndepEPrime, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans hCardPPowDivQLe
    · exact (hEPrime.2 α τ).trans hCardPPowDivQLe
  · refine hEPrimeRelation.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => scaledComponent w X i o, fun i => E i o) = (fun i => scaledComponent w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • lift2 (w.galoisConjugateBasis 1) (X i.1 o) = i.2 • lift2 (w.galoisConjugateBasis 1) (X i.1 o')
    rw [hx]

end ZetaTheory.GridApproximation
