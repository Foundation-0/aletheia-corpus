/- Reading edition
Gives conjunction, monotonicity and combination rules for prime quantifiers and residue
Frobenius conditions, then combines them to prove that level subgroups admit étale
identity charts at split primes.
-/

import Mathlib
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart LocalAlgebraicChart SubFamily Control UniformResiduesBelowDepth IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible ResidueProductClosure commonUnitTranslate ReductionSplitData)

theorem almostAllPrimes_and {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : ForAlmostAllPrimes P) (hQ : ForAlmostAllPrimes Q) :
    ForAlmostAllPrimes fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem boundedPrimes_mono {P Q : ∀ p, Place2 p → Prop} (hP : HasBoundedProjectiveCoords P) (h : ∀ p v, P p v → Q p v) : HasBoundedProjectiveCoords Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem boundedPrimes_and2 {P Q : ∀ p, Place2 p → Prop} (hP : HasBoundedProjectiveCoords P) (hQ : HasBoundedProjectiveCoords Q) : HasBoundedProjectiveCoords fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := almostAllPrimes_and hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem residueFrobenius_of_le {K K' : TriBits} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : IteratedContraction K' V p) : IteratedContraction K V p :=
  fun a ha => h a (hle ha)

theorem splitPrimes_and3 {P Q : ∀ p, Place2 p → Prop} (hP : FunctionalTranscendence P) (hQ : FunctionalTranscendence Q) : FunctionalTranscendence fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, boundedPrimes_mono (boundedPrimes_and2 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact residueFrobenius_of_le le_sup_left hs
  · exact residueFrobenius_of_le le_sup_right hs

theorem splitPrimes_of_bounded_combine {P Q R : ∀ p, Place2 p → Prop} (hP : FunctionalTranscendence P) (hQ : HasBoundedProjectiveCoords Q) (h : ∀ p v, P p v → Q p v → R p v) : FunctionalTranscendence R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, boundedPrimes_mono (boundedPrimes_and2 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem level_subgroup_etale_assembly : LevelSubgroupEtaleAssembly := by
  intro hUniformInput hBaseInput hRA hTorsionBound hTransfer hClosed hIndepBound hSizeAux hTOneMem hLowerEstimates hSourceIndex hSplitInput
  intro S hS D c 𝔱 M T o m hGrowth hM h3 hIs
  have hSourceAt : SourceCodeIndex (S.C D) c 𝔱 := hSourceIndex D (S.C D) c 𝔱 ⟨S⟩ hGrowth
  obtain ⟨r, -, hr, hrM, hRSpec⟩ := hIndepBound.2 _ (hSplitInput S hS D c 𝔱 M T o m hGrowth hM h3 hIs) M hM
  have hTransferAt := hTransfer D (S.C D) M T o m hM h3 hIs c 𝔱 r hGrowth hSourceAt hr hrM hRSpec
  have hSizeFirst := (hSizeAux D c 𝔱 hGrowth).1
  obtain ⟨x, hxc, hxQ⟩ := (hClosed D (S.C D) M T o m hM h3 hIs).1 c hSizeFirst
  have hFamilyProp : HasBoundedProjectiveCoords fun p v => m.CoordinateFamily v.V x := by
    obtain ⟨N, hN, h⟩ := (hUniformInput T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have hTorsionAt := hTorsionBound D c 𝔱 3 hGrowth (by norm_num)
  have hTOneFirst := (hTOneMem D c 𝔱 hGrowth).1
  have hG := (hClosed D (S.C D) M T o m hM h3 hIs).2
  have hL := hLowerEstimates D (S.C D) M T o m hM h3 hIs
  have hLAt := hL.2.2 c 𝔱 hGrowth
  refine splitPrimes_of_bounded_combine (splitPrimes_and3 hTransferAt hTorsionAt)
    (boundedPrimes_and2 hG (boundedPrimes_and2 hL.2.1 (boundedPrimes_and2 hLAt hFamilyProp))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, hLogTwo, hLevelSpec, hIndexSpec⟩ N j A hN hA
  obtain ⟨δ', hDeltaSpec⟩ := ht _ hTOneFirst
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := hDeltaSpec.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (hBaseInput T m v.V p hgd.1 x).1 hIndexSpec
  obtain ⟨s, Φ, hPhiSpec, -⟩ := hb δ x I τ hDeltaSpec hxc hxQ hτ
  obtain ⟨A', hA', hASpec, -⟩ := hLogTwo N j hN
  have hAEq : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst hAEq
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A hPhiSpec hASpec (hLevelSpec N j A δ hN hA hDeltaSpec)

end PureShimura2.Lattice3
