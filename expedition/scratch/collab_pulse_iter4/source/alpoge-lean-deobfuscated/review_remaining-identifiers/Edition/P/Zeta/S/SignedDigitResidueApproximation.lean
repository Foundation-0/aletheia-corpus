/- Reading edition
Bounds the distance between a signed digit correction of a transformed residue cone sum
and the original cone sum by 6(r + 1)S⁻¹³.
-/

module

public import P.Zeta.I.IteratedContractionDistance
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.Zeta.N.NondegenerateResidueQuotientSplit
public import P.Zeta.C.ChainContractionOfTwistedCones
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.Zeta.S.SignedDigitCorrectionTransport

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dist_signed_digit_correction_le (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → SampleDomain → ResidueVector w.D q₁) {T : SampleDomain → Θ} (hU : Uniform2 (pair2 (fun o x => X x o) T))
    (hH : H (pair2 (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → SignedDigitExpansion)
    (hB : ∀ l, (B l).Is (pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).isLocalOffBlock fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → SampleDomain → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.galoisIntegerLift 1 (X x)) ∧
      Uniform2 (pair2 (pair2 (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, IsDecreasingProfile n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (contractChain (w.A.res P) B ϱ (w.toBase5.coneSum2 P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.toBase5.coneSum2 P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have hmLeQOne : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) hOneLeSPow
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, hFZeroQ, hX⟩ := exists_nondegenerate_digit_split (ι := Fin (r + 1) × ν) (D := w.D) (m := m) hmLeQOne hU
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  let galEquiv : ResidueVector w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => galEquiv (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hb hFZeroQ.toPaired.toPaired using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.evalOrZero, dif_pos hP]; rfl
    have hsub : ∀ o, galEquiv (F₀ α o) τ' ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have hFZeroEq : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F₀ α o) τ' = _
      rw [hFZeroEq, hrd]
      simp only [evalBasisCoords, reductionMap, Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc prob (fun o => galEquiv (F₀ α o) τ' ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (X α) o))
        ≤ prob (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, prob (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := ConjugateApproximation.prob_exists_finset_le_sum _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let curryEquiv : (Fin (r + 1) × ν → ResidueVector w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => galEquiv).trans (Equiv.curry _ _ _).symm
    have h := Locality.nondegenerate_comp_equiv hFZeroQ ((curryEquiv.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ hRhoCond hRhoAux u φ hφ
    have hForAllE : ∀ E : SampleDomain → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.toBase5.coneSum2 P n A (fun i o => E o i) = (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n A E) := by
      intro E
      simp only [ZeroEstimates.Setup2.coneSum2, ZeroEstimates.Cone.coneSum2, ZeroEstimates.shift_finsetBoxSum]
      congr 1
      funext i
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → ResidueVector w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := hForAllE fun o i =>
      (u i : ZMod m) * galEquiv (F₀ i.1 o) i.2 + φ i (T o) (fun j => galEquiv (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := hForAllE fun o i => galEquiv (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← SignedDigitTransport.map_iterated_digit_correction (w.toBase5.core P) B hB hL, (w.toBase5.core P).isometry_pushforward.dist_eq]
    exact dist_contractChain_twisted_cone_le (w.toBase5.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q hFZeroQ hX galEquiv A hA ϱ hRhoCond hRhoAux u φ hφ

end ZetaTheory.GridApproximation
