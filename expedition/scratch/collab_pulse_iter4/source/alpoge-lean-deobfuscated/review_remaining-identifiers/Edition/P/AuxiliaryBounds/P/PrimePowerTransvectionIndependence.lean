/- Reading edition
Uses coordinate reduction and kernel divisibility to show that a transvection preserves
joint nondegeneracy and makes its reduced output independent of the original coordinates.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.LiftUpdateGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace TransvectionIndependence

theorem map_eq_of_coordReduce_eq {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : coordReduce b q s = coordReduce b q t) : ι s = ι t := by
  have h0 : coordReduce b q (s - t) = 0 := by
    rw [← coordReduceHom_apply, map_sub, coordReduceHom_apply, coordReduceHom_apply, h, sub_self]
  rw [coordReduce_eq_zero_iff] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem prime_dvd_of_heightApproximation {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) {N : ℕ} (h : K.IsAdmissibleModulus4 N) :
    underlyingPrime p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.hGood14
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.cardBound_ge_hundred])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have hHundredLeBetaMul : (100 : ℝ) ≤ g.β * cardBound := by nlinarith [K.cardBound_ge_hundred]
  have hHundredCubeLeBetaMulCube : (100 : ℝ) ^ 3 ≤ (g.β * cardBound) ^ 3 := pow_le_pow_left₀ (by norm_num) hHundredLeBetaMul 3
  obtain ⟨k, hk⟩ := K.gamma_is_prime_power
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    have := K.cube_le_gamma
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have hFactorDvdGamma : underlyingPrime p ∣ K.Γ := hk ▸ dvd_pow_self _ hKNeZero
  exact hFactorDvdGamma.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem mem_ker_of_heightApproximation {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) {N : ℕ} (h : K.IsAdmissibleModulus4 N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := prime_dvd_of_heightApproximation K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (natCast_mem_ker p.1.ι)

end TransvectionIndependence

open TransvectionIndependence in
theorem transvection_nondegenerate_and_indep {c cF : ℕ} {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (hNValid : ∀ α, K.IsAdmissibleModulus4 (N α)) (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (extraModulus2 : ℕ) [NeZero extraModulus2]
    (X : SampleDomain → ResidueVector w.D (N α₀)) (Y : SampleDomain → ResidueVector w.D extraModulus2) (hModulusCondition : K.IsAdmissibleModulus4 extraModulus2)
    (hU : Uniform2 (fun o => ((fun α : {α // α ≠ α₀} => coordFamily2 α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (hShiftLift2 : coordFamily2 α₀ = w.shiftByIntegralVector 1 X (fun o => u * w.galoisIntegerLift 1 Y o)) :
    Uniform2 (fun o α => coordFamily2 α o) ∧
      Indep (residueLiftMap p (coordFamily2 α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => coordFamily2 α o)) := by
  set W : SampleDomain → ((α : {α // α ≠ α₀}) → ResidueVector w.D (N α)) := fun o α => coordFamily2 α o
  set b := w.galoisConjugateBasis 1
  have hW := (nondegenerate_pair_iff.1 hU).1
  have hXWYNondeg : Uniform2 (pair2 X (pair2 W Y)) := by
    have := Locality.nondegenerate_comp_equiv hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have hYXWNondeg : Uniform2 (pair2 Y (pair2 X W)) := by
    have := Locality.nondegenerate_comp_equiv hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨hXNondeg, -, hXIndepWY⟩ := nondegenerate_pair_iff.1 hXWYNondeg
  obtain ⟨hYNondeg, -, hYIndepXW⟩ := nondegenerate_pair_iff.1 hYXWNondeg
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hShearNondeg, hShearIndep⟩ := Indep.shearMatrix hXNondeg hXIndepWY
      (fun z => Equiv.addRight (coordReduce b (N α₀) (u * lift2 b z.2)))
    have hOutputEqAddRight : coordFamily2 α₀ = fun ω => (Equiv.addRight (coordReduce b (N α₀) (u * lift2 b (Y ω)))) (X ω) := by
      rw [hShiftLift2]; rfl
    rw [← hOutputEqAddRight] at hShearNondeg hShearIndep
    have hOutputIndepW : Indep (coordFamily2 α₀) W := Indep.mono hShearIndep (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _)
    have hP : Uniform2 (pair2 (coordFamily2 α₀) W) := nondegenerate_pair_iff.2 ⟨hShearNondeg, hW, hOutputIndepW⟩
    have := Locality.nondegenerate_comp_equiv hP (Equiv.piSplitAt α₀ (fun α => ResidueVector w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have hPrimeCastMem : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := natCast_mem_ker p.1.ι
    have hPrimeIdealNeBot : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hPrimeCastMem
      exact p.1.P.2.ne_zero hPrimeCastMem
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal hPrimeIdealNeBot
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have hNatMemKerOfMem : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have hRhoAux := hNatMemKerOfMem (mem_ker_of_heightApproximation K hModulusCondition)
    have hRhoUNeZero : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have hRhoScaledLiftAdd : ∀ y y' : ResidueVector w.D extraModulus2, ρ u * ρ (lift2 b (y + y')) = ρ u * ρ (lift2 b y) + ρ u * ρ (lift2 b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact map_eq_of_coordReduce_eq b ρ hRhoAux (by rw [coordReduce_integerLift, coordReduce_add, coordReduce_integerLift, coordReduce_integerLift])
    let f : ResidueVector w.D extraModulus2 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (lift2 b y)) hRhoScaledLiftAdd
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ hRhoUNeZero)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨coordReduce b extraModulus2 t, ?_⟩
      show ρ u * ρ (lift2 b (coordReduce b extraModulus2 t)) = r
      rw [← hs]
      show ρ u * ρ (lift2 b (coordReduce b extraModulus2 t)) = ρ u * ρ t
      rw [map_eq_of_coordReduce_eq b ρ hRhoAux (coordReduce_integerLift b (coordReduce b extraModulus2 t))]
    have hFYNondeg : Uniform2 (fun o => f (Y o)) := Uniform2.comp hYNondeg (uniform_fibers_surjective_add_hom f hf)
    have hFYIndepXW : Indep (fun o => f (Y o)) (pair2 X W) :=
      Indep.mono hYIndepXW (fun ω ω' h => by simp only [h]) (Locality.factors_through_self _)
    obtain ⟨-, hAddLeftIndep⟩ := Indep.shearMatrix hFYNondeg hFYIndepXW (fun z => Equiv.addLeft (ρ (lift2 b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* algClosureZMod p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have hAlphaAux := mem_ker_of_heightApproximation K (hNValid α₀)
    have hOutputImageEq : ∀ ω, residueLiftMap p (coordFamily2 α₀) ω = ῑ ((Equiv.addLeft (ρ (lift2 b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : residueLiftMap p (coordFamily2 α₀) ω = p.1.ι (lift2 b (X ω + coordReduce b (N α₀) (u * lift2 b (Y ω)))) := by
        simp only [residueLiftMap, hShiftLift2]; rfl
      rw [h1, map_eq_of_coordReduce_eq b p.1.ι hAlphaAux (s := lift2 b (X ω + coordReduce b (N α₀) (u * lift2 b (Y ω))))
        (t := lift2 b (X ω) + u * lift2 b (Y ω)) (by rw [coordReduce_integerLift, coordReduce_add, coordReduce_integerLift])]
      show _ = ῑ (ρ (lift2 b (X ω)) + ρ u * ρ (lift2 b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono hAddLeftIndep (fun ω ω' h => by rw [hOutputImageEq ω, hOutputImageEq ω', h]) (Locality.factors_through_self _)

end ZeroEstimates.Field.Quantitative2.LowerBound.LiftUpdateGram
