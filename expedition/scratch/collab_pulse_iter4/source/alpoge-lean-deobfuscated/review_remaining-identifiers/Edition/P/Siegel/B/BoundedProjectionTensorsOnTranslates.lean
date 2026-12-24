/- Reading edition
Combines action compatibility, invariance of special dimension under translation, and
integral projection tensors with coefficients bounded by K·T² to assemble a bound for
special subvarieties of bounded level.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace AnalyticInputs2

private theorem action_mul_and_mem (hL2 : GramDeterminantBounds) (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) ∧ act2 δ.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := by
    ext i j
    simp [intToRat, Matrix.mul_apply]
  obtain ⟨hTauSpec, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact hTauSpec⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem action_one6 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  have hMapOne : intToRat (1 : SubFamily g).1 = 1 := by
    ext i j
    simp [intToRat, Matrix.one_apply]
  rw [(hL2 g).1, hMapOne, ((hL2 g).2.2.1 τ).1]

private theorem action_inv_action5 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ⁻¹.1 (act2 γ.1 τ) = τ := by
  rw [← (action_mul_and_mem hL2 _ _ hτ).1, inv_mul_cancel, action_one6 hL2]

private theorem image_action_mul_stable (hL2 : GramDeterminantBounds) {M : ℕ} {V : Set (CoordinateFamily g)} (hV : Closed2 (thetaForms M) V)
    (hinv : orbitSet (diagonal_equalizer_stable g M) V = V) (γ h : SubFamily g) (hh : h ∈ diagonal_equalizer_stable g M) :
    act2 (γ * h).1 '' V = act2 γ.1 '' V := by
  have hVs : V ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ diagonal_equalizer_stable g M, ∀ τ ∈ V, act2 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨act2 h.1 τ, hmem h hh τ hτ, ((action_mul_and_mem hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨act2 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (action_mul_and_mem hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem exists_admissible_transport (hL2 : GramDeterminantBounds) (lieTransport : LieDomainTransportByIsomorphism) (γ : SubFamily g) {p : CoordinateFamily g} (hp : p ∈ siegelProof g)
    {𝔥 : Lie g} {N : ℕ} (hA : IsAdmissibleExtension 𝔥 p) (hSdEq : hFinMod 𝔥 p = sd p) (hD : PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N) :
    ∃ hPrime7 : Lie g, IsAdmissibleExtension hPrime7 (act2 γ.1 p) ∧ hFinMod hPrime7 (act2 γ.1 p) = sd (act2 γ.1 p) ∧ PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, hAlphaSpec, hAlphaAux⟩ := lieTransport g _ hα
  obtain ⟨hPrime7, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hAlphaAux 𝔥 hPrime7 h'
  obtain ⟨-, -, hadm, -, hTauAux⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨hPrime7, hadm hA, by rw [hTauAux, hSdEq, (hAlphaSpec p hp).2.1], hden γ rfl N hD⟩

private theorem sd_action_eq (hL2 : GramDeterminantBounds) (lieTransport : LieDomainTransportByIsomorphism) (γ : SubFamily g) {p : CoordinateFamily g} (hp : p ∈ siegelProof g) :
    sd (act2 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((lieTransport g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem admissible_of_same_sd (hEnergy4 : SubvarietyBasicProperties) (hBlock8 : BlockLieProducts) (hTorsion11 : TorsionCriterion) {𝔥 : Lie g} {N : ℕ} {v : TensorMatrix g ℤ}
    {p q : CoordinateFamily g} (hA : IsAdmissibleExtension 𝔥 p) (hSdEq : hFinMod 𝔥 p = sd p) (hWitness : IsCellProjection 𝔥 N v) (hq : q ∈ siegelProof g)
    (hk : PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : IsAdmissibleExtension 𝔥 q ∧ hFinMod 𝔥 q = sd q := by
  obtain ⟨hTorsionCompat, hdom, hdn, hda, -⟩ := (hBlock8 g p).2.1 𝔥 hA
  have hnq : TorsionMatrixCompatibility 𝔥 q := (hTorsion11 g 𝔥 N v p hTorsionCompat hWitness q hq).1 hk
  have hQMemDomain : q ∈ domain2 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hQMemDomain, ?_⟩
  rw [((hEnergy4 g 𝔥 p hTorsionCompat).2.1 q (hdom ▸ hQMemDomain)).2.2, hSdEq, hs]

private theorem exists_bounded_cell_projection (hBlock8 : BlockLieProducts) (hTorsion11 : TorsionCriterion) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, IsReduced3 c τ → TorsionMatrixCompatibility 𝔩 τ →
      PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N → ∃ v : TensorMatrix g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : CoordinateFamily g} (hτ : IsReduced3 c τ) {𝔥 : Lie g} {N : ℕ} (hNLeT4 : N ≤ T)
    (hA : IsAdmissibleExtension 𝔥 τ) (hD : PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N) :
    ∃ v : TensorMatrix g ℤ, IsCellProjection 𝔥 N v ∧ PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have hTorsionCompat : TorsionMatrixCompatibility 𝔥 τ := ((hBlock8 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, hWitness⟩ := hC 𝔥 τ N hτ hTorsionCompat hD
  have hp : IsCellProjection 𝔥 N v := ⟨hD.1, hWitness⟩
  refine ⟨v, hp, (hTorsion11 g 𝔥 N v τ hTorsionCompat hp τ hA.1).2 hTorsionCompat, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast hNLeT4
  have hNCastNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end AnalyticInputs2

end Siegel2

theorem Siegel2.AnalyticInputs2.bounded_projection_tensor_assembly : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.LieDomainTransportByIsomorphism → Siegel2.TorsionCriterion → Siegel2.QuadraticProjectionBound → Siegel2.SecondAuxIndex → Siegel2.LevelThreeSpecialSetDescription → Siegel2.hMulLe17 → Siegel2.hBetaLe5 → Siegel2.ValuationMatrixBounds := by
  intro hL2 hEnergy4 hBlock8 lieTransport hTorsion11 hSBounds hA2 hHeightSplitAux hUpperBound hTCube g M 𝒯 c hl hAEstimate hc hReductionBound hCount V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, hA2Part, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := SubFamily g ⧸ diagonal_equalizer_stable g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose KernelTestBounds hApprox48 using fun x : Q => hCount (act2 (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨kConst, hCS⟩ := hSBounds g c hc
  set K : ℝ := max kConst 1 with hKDef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (KernelTestBounds x) 0 with hBDef
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS hTS hcard
  have hγ : ∀ τ, ∃ γ : SubFamily g, τ ∈ siegelProof g → IsReduced3 c (act2 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ siegelProof g
    · obtain ⟨γ, hγ⟩ := hReductionBound τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose classRep hCycle using hγ
  let cls : CoordinateFamily g → Q := fun p => (classRep p : Q)
  have hout : ∀ p, act2 (Quotient.out (cls p)).1 '' V = act2 (classRep p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) (classRep p)
    change act2 (Quotient.out (QuotientGroup.mk (classRep p) : Q)).1 '' V = _
    rw [hh]
    exact AnalyticInputs2.image_action_mul_stable hL2 hV (hA2Part V hV) _ _ h.2
  have hOneLeT : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTPowEq : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set classFiber := S.filter fun p => cls p = x with hSx
  have hClassFiberMem : ∀ p ∈ classFiber, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have hSPointSpec : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, IsAdmissibleExtension 𝔥 (act2 (classRep p).1 p) ∧
      hFinMod 𝔥 (act2 (classRep p).1 p) = sd (act2 (classRep p).1 p) ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, hNLeT4, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (hHeightSplitAux g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, hSdEq, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨hPrime7, h'⟩ := AnalyticInputs2.exists_admissible_transport hL2 lieTransport (classRep p) hps hA hSdEq hD
    exact ⟨hPrime7, N, hNLeT4, h'⟩
  have hWitness : ∀ τ : CoordinateFamily g, ∃ v : TensorMatrix g ℤ, (∃ p ∈ S, τ = act2 (classRep p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      IsAdmissibleExtension 𝔥 τ ∧ hFinMod 𝔥 τ = sd τ ∧ IsCellProjection 𝔥 N v ∧ PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = act2 (classRep p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, hNLeT4, hA, hSdEq, hD⟩ := hSPointSpec p hp
      obtain ⟨v, hv1, hvSpec, hvBound⟩ := AnalyticInputs2.exists_bounded_cell_projection hBlock8 hTorsion11 hCS (le_max_left _ _) hK0
        (hCycle p (hVs (hS p hp).1)) hNLeT4 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, hSdEq, hv1, hvSpec, hvBound⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose intLift hvf using hWitness
  set S' := classFiber.image fun p => act2 (classRep p).1 p with hS'
  have hinj : Set.InjOn (fun p => act2 (classRep p).1 p) classFiber := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := hClassFiberMem p hp
    obtain ⟨hFiberMem5, hFiberSpec3⟩ := hClassFiberMem q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q hFiberMem5).1
    have hInvMulMemSubgroup : ((classRep p)⁻¹ * classRep q) ∈ diagonal_equalizer_stable g M := QuotientGroup.eq.1 (hpx.trans hFiberSpec3.symm)
    have hpq' : p = act2 ((classRep p)⁻¹ * classRep q).1 q := by
      rw [(AnalyticInputs2.action_mul_and_mem hL2 _ _ hqs).1, ← show act2 (classRep p).1 p = act2 (classRep q).1 q from hpq,
        AnalyticInputs2.action_inv_action5 hL2 _ hps]
    have := (hstab _).1 hInvMulMemSubgroup q hqs
    rw [← hpq'] at this
    exact (hTS q hFiberMem5 p hpS this).symm
  have hImageCardEq : S'.card = classFiber.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, hCSpec, hTauSpec2, hTauZeroEq2, hw0, hrk, hResidue⟩ := hApprox48 x (K * (T : ℝ) ^ 2) S' intLift
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := hClassFiberMem p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, hCycle p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [hImageCardEq]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← hTPowEq]
      have h1 : KernelTestBounds x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (KernelTestBounds y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨hFiberMem5, hFiberSpec3⟩ := hClassFiberMem q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨hQPrimeMemS, -⟩ := hClassFiberMem q' hq'
  have hqs := hVs (hS q hFiberMem5).1
  obtain ⟨𝔥, N, hA, hSdEq, hNAux, -, -⟩ := hvf _ ⟨q', hQPrimeMemS, rfl⟩
  have hMappedMatrixSpec : PreservesPeriodFlag ((intLift (act2 (classRep q').1 q')).map (Int.cast : ℤ → ℂ)) (act2 (classRep q).1 q) := by
    have := (hResidue 0 (Metric.mem_ball_self one_pos)).2
    rwa [hTauZeroEq2, hw0] at this
  have hActionSdEq : sd (act2 (classRep q).1 q) = sd (act2 (classRep q').1 q') := by
    rw [AnalyticInputs2.sd_action_eq hL2 lieTransport _ hqs, AnalyticInputs2.sd_action_eq hL2 lieTransport _ (hVs (hS q' hQPrimeMemS).1), (hSPointSpec q hFiberMem5).1,
      (hSPointSpec q' hQPrimeMemS).1]
  obtain ⟨hA₁, hA2_2⟩ := AnalyticInputs2.admissible_of_same_sd hEnergy4 hBlock8 hTorsion11 hA hSdEq hNAux
    (AnalyticInputs2.action_mul_and_mem hL2 1 (classRep q) hqs).2 hMappedMatrixSpec hActionSdEq
  have hA₀ : IsAdmissibleExtension 𝔥 (τ 0) := by rw [hTauZeroEq2]; exact hA₁
  have hTauZeroSdEq : hFinMod 𝔥 (τ 0) = sd (τ 0) := by rw [hTauZeroEq2]; exact hA2_2
  have hTauConclusion := hUpperBound g M 𝒯 hl hAEstimate (act2 (Quotient.out x).1 '' V) 𝔥 N (intLift (act2 (classRep q').1 q')) τ w
    (hclosed _ V hV) hCSpec hTauSpec2 hrk hw0 hNAux hA₀ hTauZeroSdEq hResidue
  have hVx : act2 (Quotient.out x).1 '' V = act2 (classRep q).1 '' V := by rw [← hFiberSpec3]; exact hout q
  rw [hTauZeroEq2, hVx] at hTauConclusion
  exact ⟨q, hFiberMem5, hTCube g M 𝒯 hl (classRep q) V q hVs hqs hTauConclusion⟩
