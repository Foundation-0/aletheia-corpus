/- Reading edition
Constructs nondegenerate prime power residues and finite auxiliary data with an injective
decoder, bounding both conjugate approximation errors and reconstruction failures.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.V.VanishingApproximantGramBounds
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.PrimePowerResidueDecoding
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_quotient_cast_injective {m q : ℕ} [NeZero m] {v₁ v₂ : ZMod m} {θ₁ θ₂ : Fin (q / m)}
    (h : ((v₁.val + m * (θ₁ : ℕ) : ℕ) : ZMod q) = ((v₂.val + m * (θ₂ : ℕ) : ℕ) : ZMod q)) :
    v₁ = v₂ ∧ θ₁ = θ₂ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ (v : ZMod m) (θ : Fin (q / m)), v.val + m * (θ : ℕ) < q := fun v θ => by
    have hValLt := ZMod.val_lt v
    have hθ : (θ : ℕ) + 1 ≤ q / m := θ.2
    calc v.val + m * (θ : ℕ) < m + m * (θ : ℕ) := by omega
      _ = m * ((θ : ℕ) + 1) := by ring
      _ ≤ m * (q / m) := Nat.mul_le_mul_left _ hθ
      _ ≤ q := Nat.mul_div_le q m
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (hlt _ _), ZMod.val_cast_of_lt (hlt _ _)] at h2
  have hv1 := ZMod.val_lt v₁
  have hVTwoValLt := ZMod.val_lt v₂
  have e1 : v₁.val = v₂.val := by
    have h3 := congrArg (· % m) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hVTwoValLt] at h3
    exact h3
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  have h4 : m * (θ₁ : ℕ) = m * (θ₂ : ℕ) := by omega
  exact Nat.eq_of_mul_eq_mul_left hm0 h4

theorem basis_repr_sum_smul {D O : Type} [Fintype D] [DecidableEq D] [CommRing O] (b : Module.Basis D ℤ O)
    (c : D → ℤ) (j : D) : b.repr (∑ i, c i • b i) j = c j := by
  rw [← b.equivFun_symm_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

open Classical in
theorem exists_residue_decoder (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
      (Q : SampleDomain → Θ) (dec : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) × Θ → ResidueVector w.D q),
      Function.Injective dec ∧ Uniform2 (pair2 (fun o i => E i o) Q) ∧
        w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.galoisIntegerLift 1 X) ∧
        prob (fun o => X o ≠ dec ((fun i => E i o), Q o)) ≤
          (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  set m := (P : ℕ) ^ n with hmEq2
  let constX : Unit → SampleDomain → ResidueVector w.D q := fun _ => X
  have hConstXNondeg : Uniform2 fun o (α : Unit) => constX α o :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX (Equiv.funUnique Unit (ResidueVector w.D q)).symm
  obtain ⟨F, Q', hFProp, -, hFRel⟩ := exists_digit_split_family (m := m) (fun _ : Unit => w.galoisConjugateBasis 1) (q := fun _ => q) hConstXNondeg
    (Z := fun _ : SampleDomain => ()) (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.loc_const ()) (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.indep_const_unit hConstXNondeg.1)
    (fun _ => hm)
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  let bijEquiv := Equiv.ofBijective _ hb
  have hinv : ∀ x, bijEquiv.symm (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap x) = x := fun x => bijEquiv.symm_apply_apply x
  let G : (Unit → ResidueVector w.D m × (w.D → Fin (q / m))) ≃
      ((Unit × (L ≃ₐ[ℚ] L) → ZMod m) × (w.D → Fin (q / m))) :=
    { toFun := fun f => (fun i => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (f ()).1 i.2, (f ()).2)
      invFun := fun g _ => (bijEquiv.symm fun τ => g.1 ((), τ), g.2)
      left_inv := fun f => by
        funext u
        cases u
        simp only [hinv]
      right_inv := fun g => by
        refine Prod.ext ?_ rfl
        funext i
        obtain ⟨u, τ⟩ := i
        cases u
        exact congrFun (bijEquiv.apply_symm_apply fun τ => g.1 ((), τ)) τ }
  have hPairNondeg : Uniform2 (pair2 (fun o (i : Unit × (L ≃ₐ[ℚ] L)) => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F () o) i.2)
      fun o => Q' () o) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hFProp G
  have hLiftDecomp : ∀ o, lift2 (w.galoisConjugateBasis 1) (X o) = lift2 (w.galoisConjugateBasis 1) (F () o) +
      (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j →
      ∀ j, (((X o j).val : ℕ) : ℤ) = (((F () o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q' () o j : ℕ) : ℤ) := by
    intro o ho j
    have h1 := congrArg (fun x => (w.galoisConjugateBasis 1).repr x j) ho
    simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, repr_integerLift, basis_repr_sum_smul,
      smul_eq_mul] at h1
    exact h1
  have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by
    unfold Setup2.evalOrZero
    split_ifs
    rfl
  refine ⟨w.D → Fin (q / m), inferInstance, inferInstance,
    fun i o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F () o) i.2, fun o => Q' () o,
    fun p j => (((bijEquiv.symm fun τ => p.1 ((), τ)) j).val + m * ((p.2 j : Fin (q / m)) : ℕ) : ℕ),
    ?_, ?_, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · intro p₁ p₂ h12
    have hj : ∀ j, (bijEquiv.symm fun τ => p₁.1 ((), τ)) j = (bijEquiv.symm fun τ => p₂.1 ((), τ)) j ∧ p₁.2 j = p₂.2 j :=
      fun j => residue_quotient_cast_injective (congrFun h12 j)
    have h1 : (bijEquiv.symm fun τ => p₁.1 ((), τ)) = bijEquiv.symm fun τ => p₂.1 ((), τ) := funext fun j => (hj j).1
    have hInjEq := bijEquiv.symm.injective h1
    refine Prod.ext (funext fun i => ?_) (funext fun j => (hj j).2)
    obtain ⟨u, τ⟩ := i
    cases u
    exact congrFun hInjEq τ
  · convert hPairNondeg using 1
  · convert AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hPairNondeg using 1
  · have hsub : ∀ o, evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F () o) τ' ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 X o) →
        lift2 (w.galoisConjugateBasis 1) (X o) ≠ lift2 (w.galoisConjugateBasis 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j := by
      intro o ho heq
      apply ho
      rw [hrd]
      show _ = (w.reduction_exists P hP n) (τ' • lift2 (w.galoisConjugateBasis 1) (X o))
      rw [heq]
      change _ = reductionMap τ' (lift2 (w.galoisConjugateBasis 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j)
      rw [map_add, map_zsmul, zsmul_eq_mul]
      simp only [Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [residue_integerLift_eq_sum]
      simp only [evalBasisCoords, ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (hFRel ())
  · have hsub : ∀ o, X o ≠ (fun j => ((((bijEquiv.symm fun τ => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F () o) τ) j).val +
        m * ((Q' () o j : Fin (q / m)) : ℕ) : ℕ) : ZMod q)) →
        lift2 (w.galoisConjugateBasis 1) (X o) ≠ lift2 (w.galoisConjugateBasis 1) (F () o) + (m : ℤ) • ∑ j, ((Q' () o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j := by
      intro o ho heq
      apply ho
      funext j
      have h1 := hLiftDecomp o heq j
      have h2 : (X o j).val = (F () o j).val + m * (Q' () o j : ℕ) := by exact_mod_cast h1
      rw [show (bijEquiv.symm fun τ => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F () o) τ) = F () o from hinv _, ← h2,
        ZMod.natCast_zmod_val]
    exact (measureReal_mono fun o ho => hsub o ho).trans (hFRel ())

end ZetaTheory.RealizationSystem.PrimePowerResidueDecoding
