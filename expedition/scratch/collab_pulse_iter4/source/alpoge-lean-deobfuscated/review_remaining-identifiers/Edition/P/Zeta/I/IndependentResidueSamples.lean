/- Reading edition
For a nondegenerate X independent of Z, constructs residues modulo Pⁿ that stay close to
the conjugated lifts of X, with error |D|·Pⁿ/q, and remain independent of Z.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.V.VanishingWeightFamilies
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.M.ModularResidueCoupling
public import P.ZeroEstimates.G.GaloisFrameBijectivityModPrimePower
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.CommonLiftTranslation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_residues_indep_of_indep (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (hPowLe23 : (P : ℕ) ^ n ≤ q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ]
    {Z : SampleDomain → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.galoisIntegerLift 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : ResidueVector w.D q ≃ (Unit → ResidueVector w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : Uniform2 fun o (_ : Unit) => X o := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX e1
  have hUnitLoc : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hIndepUnit : Indep (fun o (_ : Unit) => X o) (fun _ : SampleDomain => ()) := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.indep_const_unit hX1.1
  obtain ⟨F, hFSpec, hFQNondeg, -, hpr⟩ := exists_digit_split_family (σ := Unit) (m := m) (fun _ => w.galoisConjugateBasis 1)
    (q := fun _ => q) (X := fun _ => X) hX1 hUnitLoc hIndepUnit (fun _ => hPowLe23)
  let e2 : (Unit → ResidueVector w.D m × (w.D → Fin (q / m))) ≃
      (Unit → ResidueVector w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hFEquivNondeg := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hFQNondeg e2
  have hF : Uniform2 fun o (u : Unit) => F u o :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E' := fun o (u : Unit) => hFSpec u o) hFEquivNondeg
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hP n
  have hIndexedFNondeg : Uniform2 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2 :=
    nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hb hF
  have hrd : ∀ a, w.evalOrZero P n a = w.reduction_exists P hP n a := fun a => by rw [Setup2.evalOrZero, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.evalOrZero P n (τ' • a) = reductionMap τ' a := fun τ' a => by rw [hrd]; rfl
  let V : SampleDomain → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (X o))
  have hV : determinedBy V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) x)) h
  obtain ⟨E, hENondeg, hIndepE, hEApprox⟩ := AuxiliaryTheory.PrimeCoordinates.TowerApproximation.exists_indep_coupling_le_error hXZ hV hIndexedFNondeg
  have key : ∀ o, lift2 (w.galoisConjugateBasis 1) (X o) =
      lift2 (w.galoisConjugateBasis 1) (F () o) + (m : ℤ) • ∑ j, ((hFSpec () o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F () o) τ' = w.evalOrZero P n (τ' • lift2 (w.galoisConjugateBasis 1) (X o))
    rw [hg, ho, map_add, map_zsmul, residue_integerLift_eq_sum]
    simp only [evalBasisCoords, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : prob (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc prob (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2) ≠ V o)
        ≤ prob (fun o => lift2 (w.galoisConjugateBasis 1) (X o) ≠
            lift2 (w.galoisConjugateBasis 1) (F () o) + (m : ℤ) • ∑ j, ((hFSpec () o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert hENondeg, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc prob (fun o => E o ((), τ') ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 X o))
        ≤ prob (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := hEApprox
      _ ≤ _ := h0
  · exact hIndepE.mono (fun ω ω' h => congrArg Prod.fst h) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z)

end ZetaTheory.RealizationSystem.CommonLiftTranslation
