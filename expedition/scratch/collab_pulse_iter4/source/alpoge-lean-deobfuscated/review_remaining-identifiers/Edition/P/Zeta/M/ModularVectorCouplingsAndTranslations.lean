/- Reading edition
Constructs randomized changes of modulus for modular vectors, proves quotient and
remainder decomposition, and bounds integer lift errors under translations with bounded
coordinates.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.M.ModulusChangeCoupling
public import P.Zeta.T.TransvectionCoupling
public import P.Zeta.C.ComplementaryCoding
public import P.ZeroEstimates.M.MixedRadixResidueSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem nondegenerate_iff_split_digits {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : SampleDomain → ResidueVector D (Ω * M)) :
    Uniform2 X ↔ Uniform2 (pair2 (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := MixedRadixSplit.bijective_low_high_split D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact MixedRadixSplit.nondegenerate_comp_bijective2 hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := MixedRadixSplit.nondegenerate_comp_bijective2 h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem exists_larger_modulus_coupling {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : SampleDomain → ResidueVector D q₁)
    (hX : Uniform2 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : SampleDomain → Θ) (f : ResidueVector D q₁ → Θ → ResidueVector D q₂),
      Indep X W ∧ Uniform2 (fun o => f (X o) (W o)) ∧
        prob (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, hNonzero, f, hf⟩ := ModulusChange.exists_modulus_increase_coupling (D := D) h
  obtain ⟨W, hW, hi⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep Θ hX.1
  have hPairNondeg18 : Uniform2 (pair2 X W) := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, hIntegrand⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep Unit hPairNondeg18.1
  have h3 := hf X W V (AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hPairNondeg18, hV, hIntegrand.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, Locality.nondegenerate_fst_of_pair h3.1, h3.2⟩

theorem exists_smaller_modulus_coupling {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : SampleDomain → ResidueVector D q₂)
    (hX : Uniform2 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : SampleDomain → Θ) (f : ResidueVector D q₂ → Θ → ResidueVector D q₁),
      Indep X W ∧ Uniform2 (fun o => f (X o) (W o)) ∧
        prob (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, hNonzero, f, hf⟩ := ModulusChange.exists_modulus_decrease_coupling (D := D) h
  obtain ⟨W, hW, hi⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep Θ hX.1
  have hPairNondeg18 : Uniform2 (pair2 X W) := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, hIntegrand⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep Unit hPairNondeg18.1
  have h3 := hf X W V (AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hPairNondeg18, hV, hIntegrand.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, Locality.nondegenerate_fst_of_pair h3.1, h3.2⟩

theorem exists_larger_modulus_coupling_map {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : ResidueVector D q₁ → Θ → ResidueVector D q₂),
      ∀ (X : SampleDomain → ResidueVector D q₁) (W : SampleDomain → Θ) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ), Uniform2 (pair2 (pair2 X W) V) →
        Uniform2 (pair2 (fun o => f (X o) (W o)) V) ∧
          prob (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact ModulusChange.exists_modulus_increase_coupling h

theorem exists_smaller_modulus_coupling_map {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : ResidueVector D q₂ → Θ → ResidueVector D q₁),
      ∀ (X : SampleDomain → ResidueVector D q₂) (W : SampleDomain → Θ) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ), Uniform2 (pair2 (pair2 X W) V) →
        Uniform2 (pair2 (fun o => f (X o) (W o)) V) ∧
          prob (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact ModulusChange.exists_modulus_decrease_coupling h

theorem liftWithHigh {k M : ℕ} [NeZero k] [NeZero M] (E : SampleDomain → ResidueVector D k) (otherCopy : SampleDomain → ResidueVector D M)
    (h : Uniform2 (pair2 E otherCopy)) :
    Uniform2 (fun o j => (((E o j).val + k * (otherCopy o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (otherCopy o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have hValAddKMulEq : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : ResidueVector D k × ResidueVector D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : ResidueVector D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [hValAddKMulEq] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨MixedRadixSplit.nondegenerate_comp_bijective2 h hbij, fun o j => ?_⟩
  rw [hValAddKMulEq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem exists_nondegenerate_indep_family {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, SampleDomain → Γ i)
    (hDataZ : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : SampleDomain → Θ, Uniform2 W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep Θ (AuxiliaryTheory.PrimeCoordinates.Loc.stack hDataZ)
  exact ⟨W, hW, hi.symm⟩

theorem exists_nondegenerate_injective_pair {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : SampleDomain → Θ)
    (hW : Uniform2 W) (h : Θ → Γ) (hH : Uniform2 (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), Uniform2 (pair2 (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact ComplementaryCoding.exists_nondegenerate_injective_pair W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem translation_nondegenerate_lift_bound {q : ℕ} [NeZero q] (X : SampleDomain → ResidueVector w.D q) {Δ : Type} [Fintype Δ] (Z : SampleDomain → Δ)
    (hXZ : Uniform2 (pair2 X Z)) (integerShift : Δ → 𝓞 L) {degreeBound19 : ℕ} (hB : ∀ δ, maxCoordAbs (w.galoisConjugateBasis 1) (integerShift δ) ≤ degreeBound19) :
    Uniform2 (pair2 (w.shiftByIntegralVector 1 X (integerShift ∘ Z)) Z) ∧
      prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 X (integerShift ∘ Z)) o ≠ w.galoisIntegerLift 1 X o + integerShift (Z o)) ≤ Fintype.card w.D * degreeBound19 / q := by
  exact TransvectionCoupling.translation_nondegenerate_lift_bound X Z hXZ integerShift hB

end ZetaTheory.RealizationSystem
