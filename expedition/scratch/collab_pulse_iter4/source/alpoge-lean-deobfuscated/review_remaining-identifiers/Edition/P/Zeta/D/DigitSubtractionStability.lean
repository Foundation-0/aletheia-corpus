/- Reading edition
Shows that subtracting the low order digit family from each coordinate changes the paired
assembled sum by at most an inverse power of the scale.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NegativeLiftShiftHelpers

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DigitSubtraction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_pair_sub_digits_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.combinedOutput b q X ⊞₂ partitionValue E.w.W (fun ω (i : ι) => D i ω))
        (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          partitionValue E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr hb2 hq hDataBound3 hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hZc
  have hc : 1 ≤ E.depth6 := by omega
  have hXD : Uniform2 (pair2 (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := Locality.nondegenerate_comp_equiv hU (Equiv.prodAssoc _ _ _).symm
    exact Locality.nondegenerate_fst_of_pair (E' := fun o (i : ι) => H i o) h2
  have hNondegXD : ∀ i, Uniform2 (pair2 (X i) (D i)) := fun i => by
    have hb := uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun i => ResidueVector E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => ResidueVector E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact AuxiliaryTheory.PrimeCoordinates.Uniform2.comp hXD hb
  have hX' : ∀ i, Uniform2 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    NegLiftShift.nondegenerate_sub_cast_val (hNondegXD i)
  have hH : AuxiliaryTheory.PrimeCoordinates.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [Uniform2.H (Locality.nondegenerate_snd_of_pair hXD)]
    have hcard : (Fintype.card (ι → ResidueVector E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, ZeroEstimates.Field.ResidueVector]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.primeBound
      exact_mod_cast this
    have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have hCardLogLeZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have hPPowCardLeZ : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [ZeroDensityData2.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) hPPowCardLeZ
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 hCardLogLeZ h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hBaseChangeNe : ∀ i, prob (fun o => E.w.galoisIntegerLift 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (X i) o + (fun (i : ι) (z : ι → ResidueVector E.w.D (E.P ^ r)) =>
        -(ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : AuxiliaryTheory.PrimeCoordinates.Indep (X i) (fun ω => -(ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (D i ω))) :=
      (nondegenerate_pair_iff.1 (hNondegXD i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.galoisConjugateBasis 1).repr (-(ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, NegLiftShift.basis_repr_integerLift]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3.prob_integerLift_shift_ne_le (E.w.galoisConjugateBasis 1)
      (Locality.nondegenerate_fst_of_pair (hNondegXD i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (NegLiftShift.card_mul_pow_div_le_tau_div_eight E (hq i) hc hZT))
    congr 1
    funext ω
    simp only [ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, one_mul, NegLiftShift.sub_val_eq_shift_neg_lift (E.w.galoisConjugateBasis 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ hOneLeZ (by omega : κ ≤ κ + k + 6)) hZc)
  have key := ZetaTheory.RealizationSystem.dist_gather_box_sum_affine_le E.ℛ hν hc
    (fun i => ⟨(hb2 i).1, (hb2 i).2.1, E.g, E.width_params_exist, E.hAdmit, (hb2 i).2.2.2.1⟩)
    (fun i => (hb2 i).2.2.2.2) (fun i => (hb2 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (z i))) hBaseChangeNe
  unfold ZeroDensityData2.combinedOutput
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.width_params_exist
  have hZNonneg : 0 ≤ E.Z := by linarith
  have hZPowTSqLeTPow : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.depth6 := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT (by omega)
  have hZPowPos : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end ZetaTheory.ZeroDensityData2.DigitSubtraction

end
