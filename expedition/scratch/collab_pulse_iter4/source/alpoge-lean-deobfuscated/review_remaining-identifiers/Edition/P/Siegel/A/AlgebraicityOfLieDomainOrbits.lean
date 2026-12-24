/- Reading edition
Shows that the orbit of a Lie domain under the theta level group is an irreducible closed
subvariety whose dimension equals the period dimension, using homogenization and
independence of theta coordinates.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section

namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eval_smul_of_isHomogeneous {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma homogeneous_component_eval {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have hpZero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) hpZero
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma exists_dehomogenization2 {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have hEvalAux : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hEvalHom2 := hEvalAux P
  refine ⟨_, fun hS => h0 ?_, hEvalHom2⟩
  have hVanish30 : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← hEvalHom2, hS, map_zero]
  have hXZeroMulPZero : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, eval_smul_of_isHomogeneous hP, hVanish30, mul_zero, mul_zero]
  rcases mul_eq_zero.mp hXZeroMulPZero with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma exists_homogenization11 {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have hEvalHom2 : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := hEvalHom2 (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, hEvalHom2 z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}

private lemma action_mem_siegel (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma subset_orbit3 (hL2 : GramDeterminantBounds) (Γ : Subgroup (SubFamily g)) (X : Set (CoordinateFamily g)) :
    X ⊆ orbitSet Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hMapOne : intToRat ((1 : SubFamily g) : MatrixFamily g ℤ) = 1 := by
    simp [intToRat]
  rw [h1, hMapOne, (h3 x).1]

private lemma vanish_on_orbit (hA2 : SecondAuxIndex) (hL : GradingRep g M 𝒯) {X : Set (CoordinateFamily g)} (hX : X ⊆ siegelProof g)
    {f : CoordinateFamily g → ℂ} (hf : f ∈ thetaForms M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ orbitSet (diagonal_equalizer_stable g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (thetaConstantAtLevel M τ') P = 0 := h τ' hτ'
  change eval (thetaConstantAtLevel M (act2 γ.1 τ')) P = 0
  rw [hs, eval_smul_of_isHomogeneous hP, h', mul_zero]

private lemma thetaForms_domain_integral (hA2 : SecondAuxIndex) (hGradient : hHost) (hTranscend2 : hFamily7) (hChart12 : ChartPullbackAndThetaConeImmersion) (hL : GradingRep g M 𝒯)
    {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) :
    ∀ f ∈ thetaForms M, ∀ f' ∈ thetaForms M, (∀ x ∈ lieLocus 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ lieLocus 𝔩 τ, f x = 0) ∨ ∀ x ∈ lieLocus 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' hProdZero3
  obtain ⟨D, Φ, hΦ⟩ := hGradient g 𝔩 τ hN
  have hws : lieLocus 𝔩 τ ⊆ siegelProof g := fun x hx => hx.1
  have hChartAux := (hChart12 g M 𝒯 hL (lieLocus 𝔩 τ) τ (hFinMod 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ thetaForms M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact hChartAux _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).holomorphic
  have hmem : ∀ w ∈ D, Φ w ∈ lieLocus 𝔩 τ := fun w hw => hΦ.commutant_bound_of_pow_sub ▸ Set.mem_image_of_mem Φ hw
  have hVanish30 : ∀ (h : CoordinateFamily g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ lieLocus 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.commutant_bound_of_pow_sub] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (hTranscend2 (hFinMod 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => hProdZero3 _ (hmem w hw)) with h | h
  · exact Or.inl (hVanish30 f h)
  · exact Or.inr (hVanish30 f' h)

private lemma orbit_closed (hL2 : GramDeterminantBounds) (hA2 : SecondAuxIndex) (hThetaInvar : ProjectiveThetaImageInvariance) (hL : GradingRep g M 𝒯) {𝔩 : Lie g}
    {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) : Closed2 (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) := by
  have hws : lieLocus 𝔩 τ ⊆ siegelProof g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ thetaForms M ∧ ∀ x ∈ lieLocus 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨action_mem_siegel hL2 γ (hws hτ'),
      fun f hf => vanish_on_orbit hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := hThetaInvar g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := cone2 (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => thetaConstantAtLevel M τ i) (fun e : Empty => e.elim)) (lieLocus 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : LayeredIndex g M ⊕ Empty → ℂ := Sum.elim (thetaConstantAtLevel M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (LayeredIndex g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have hPHomogeneous : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have hEvalRename : ∀ z : LayeredIndex g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (thetaConstantAtLevel M τ) P) ∈ thetaForms M := ⟨k, P, hPHomogeneous, fun _ => Set.mem_univ _, rfl⟩
        have hPVanishing : ∀ x' ∈ lieLocus 𝔩 τ, eval (thetaConstantAtLevel M x') P = 0 := by
          intro x' hx'
          rw [hEvalRename]
          refine homogeneous_component_eval A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, hPVanishing⟩
        rw [hEvalRename] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, hTx⟩ := hB.ratIndicator x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using hTx⟩
    have hProjectiveRelation : NonzeroScalarProportional (thetaConstantAtLevel M τ') (thetaConstantAtLevel M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, hGammaAction⟩ := hB.sep τ' (hws hτ') x hx hProjectiveRelation
    exact ⟨γ, hγ, τ', hτ', hGammaAction⟩

private lemma orbit_subvariety (hL2 : GramDeterminantBounds) (hEnergy4 : SubvarietyBasicProperties) (hA2 : SecondAuxIndex) (hGradient : hHost) (hTranscend2 : hFamily7) (hChart12 : ChartPullbackAndThetaConeImmersion)
    (hThetaInvar : ProjectiveThetaImageInvariance) (hL : GradingRep g M 𝒯) {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) :
    Subvariety2 (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) := by
  have hws : lieLocus 𝔩 τ ⊆ siegelProof g := fun x hx => hx.1
  have hsub := subset_orbit3 hL2 (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)
  have hImageSubset : ∀ x ∈ orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ), x ∈ siegelProof g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact action_mem_siegel hL2 γ (hws hτ')
  refine ⟨orbit_closed hL2 hA2 hThetaInvar hL hN, ⟨τ, hsub (hEnergy4 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨sourceY, hTY, rfl⟩ ⟨stabilizerEtaleCover, hTZ, rfl⟩ hYZ
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, hxOneWitness⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hxOneWitness hx₂'
  obtain ⟨f, hfMem, hf₁⟩ := hxOneWitness (hImageSubset x₁ hx₁)
  obtain ⟨f', hfPrimeMem, hf₂⟩ := hx₂' (hImageSubset x₂ hx₂)
  have hProdZero3 : ∀ x ∈ lieLocus 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases hYZ (hsub hx) with h | h
    · rw [h.2 f hfMem, zero_mul]
    · rw [h.2 f' hfPrimeMem, mul_zero]
  rcases thetaForms_domain_integral hA2 hGradient hTranscend2 hChart12 hL hN f (hTY hfMem) f' (hTZ hfPrimeMem) hProdZero3 with h | h
  · exact hf₁ (vanish_on_orbit hA2 hL hws (hTY hfMem) h x₁ hx₁)
  · exact hf₂ (vanish_on_orbit hA2 hL hws (hTZ hfPrimeMem) h x₂ hx₂)

private lemma not_algebraically_independent (hA2 : SecondAuxIndex) (hBlockDep : ConeVanishingIdealPrimeDependence) (hL : GradingRep g M 𝒯) {𝔩 : Lie g} {τ : CoordinateFamily g}
    (hN : TorsionMatrixCompatibility 𝔩 τ) (c₀ : LayeredIndex g M) (j : Fin (hFinMod 𝔩 τ + 1) → LayeredIndex g M) :
    ¬ F.indepModIdeal (F.hSegment (thetaConstantAtLevel M) c₀ (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have hCoordWeightOne : ∀ i : LayeredIndex g M, IsBoundedThetaForm M 1 (fun x => thetaConstantAtLevel M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := hBlockDep g M 𝒯 hL 𝔩 τ hN (LayeredIndex g M) (fun _ => 1) (fun i x => thetaConstantAtLevel M x i) hCoordWeightOne
  let q : Fin (hFinMod 𝔩 τ + 1 + 1) → MvPolynomial (LayeredIndex g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, hRRelation, hR⟩ := hrel q
  let C' : Set (Fin (hFinMod 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' cone2 (fun _ : LayeredIndex g M => 1) (fun i x => thetaConstantAtLevel M x i) (lieLocus 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : LayeredIndex g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have hConeSmulMem : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have hRVanishing : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply hRRelation
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := exists_dehomogenization2 (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.hSegment, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨hxMem, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply homogeneous_component_eval C' hConeSmulMem hRVanishing k
  refine ⟨(thetaConstantAtLevel M x c₀)⁻¹ • thetaConstantAtLevel M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := hxMem
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(thetaConstantAtLevel M (act2 γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.embed2, div_eq_inv_mul]

private lemma exists_independent_coordinates2 (hL2 : GramDeterminantBounds) (hA2 : SecondAuxIndex) (hGradient : hHost) (hChart12 : ChartPullbackAndThetaConeImmersion) (hPowNine2 : DominatesNineAckIterates)
    (hL : GradingRep g M 𝒯) {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) :
    ∃ (c₀ : LayeredIndex g M) (j : Fin (hFinMod 𝔩 τ) → LayeredIndex g M),
      (∃ x ∈ orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ), thetaConstantAtLevel M x c₀ ≠ 0) ∧
        F.indepModIdeal (F.hSegment (thetaConstantAtLevel M) c₀ (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := hGradient g 𝔩 τ hN
  obtain ⟨hChartCondition, hChartProperty⟩ := hChart12 g M 𝒯 hL (lieLocus 𝔩 τ) τ (hFinMod 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : lieLocus 𝔩 τ ⊆ orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ) := subset_orbit3 hL2 (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)
  obtain ⟨r, hr, hBallSubset⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (hFinMod 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hBallSubset
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (hFinMod 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ lieLocus 𝔩 τ := fun w hw =>
    hch.commutant_bound_of_pow_sub ▸ Set.mem_image_of_mem Φ (htail w hw)
  have hCoordDifferentiableOn : ∀ i : LayeredIndex g M, DifferentiableOn ℂ (fun v => thetaConstantAtLevel M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).holomorphic
    have h' : IsHolomorphicOnSiegel (fun τ' : CoordinateFamily g => thetaConstantAtLevel M τ' i) := by simpa only [eval_X] using h
    exact hChartCondition _ h'
  have hTailDifferentiable : Differentiable ℂ (fun w : Fin (hFinMod 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (hFinMod 𝔩 τ + 1) → ℂ => (1 + w 0) • thetaConstantAtLevel M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (hCoordDifferentiableOn i).comp hTailDifferentiable.differentiableOn htail
  obtain ⟨j, hj⟩ := hPowNine2 (hFinMod 𝔩 τ + 1) (LayeredIndex g M) _ r hr hdiff (hChartProperty 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (hFinMod 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, hHNonzero, hH⟩ := exists_homogenization11 h0
    refine hHNonzero (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : thetaConstantAtLevel M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have hEvalRZero := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.embed2 (thetaConstantAtLevel M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact hEvalRZero
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.embed2]
    exact mul_div_mul_left _ _ hw0

private lemma dim_orbit_eq (hL2 : GramDeterminantBounds) (hEnergy4 : SubvarietyBasicProperties) (hA2 : SecondAuxIndex) (hGradient : hHost) (hTranscend2 : hFamily7) (hBlockDep : ConeVanishingIdealPrimeDependence)
    (hChart12 : ChartPullbackAndThetaConeImmersion) (hPowNine2 : DominatesNineAckIterates) (hThetaInvar : ProjectiveThetaImageInvariance) (hDefHeight : DefiningMatrixHeightBound) (hK1 : F.AdjointPairs) (hK2 : F.OperatorAnticommutators) (hDim11 : F.ModelDimensionFormula)
    (hL : GradingRep g M 𝒯) {𝔩 : Lie g} {τ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ) :
    dim (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) = hFinMod 𝔩 τ := by
  have hsub := orbit_subvariety hL2 hEnergy4 hA2 hGradient hTranscend2 hChart12 hThetaInvar hL hN
  have hCoordFormSubset : F.Subvariety2 (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) := hsub
  have hLevelAux := hDefHeight g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := exists_independent_coordinates2 hL2 hA2 hGradient hChart12 hPowNine2 hL hN
  have hdim := (hDim11 (CoordinateFamily g) (LayeredIndex g M) (siegelProof g) (thetaConstantAtLevel M) 𝒯 hLevelAux).2 _ c₀ hCoordFormSubset hx
  have hprime := (((hK2 (CoordinateFamily g) (LayeredIndex g M) (siegelProof g) (thetaConstantAtLevel M) 𝒯 hLevelAux).2 c₀).1 _ hCoordFormSubset hx).1
  have hrank := (hK1 (LayeredIndex g M) _ hprime).1
  change F.dim (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (hFinMod 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact not_algebraically_independent hA2 hBlockDep hL hN c₀ j' hj'

end Siegel2

theorem Siegel2.AnalyticInputs2.lie_domain_algebraicity : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.SecondAuxIndex → Siegel2.hHost → Siegel2.hFamily7 → Siegel2.ConeVanishingIdealPrimeDependence → Siegel2.ChartPullbackAndThetaConeImmersion → Siegel2.DominatesNineAckIterates → Siegel2.ProjectiveThetaImageInvariance → Siegel2.DefiningMatrixHeightBound → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.LieDomainAlgebraicityAndIrreducibility := by
  intro hL2 hEnergy4 hA2 hGradient hTranscend2 hBlockDep hChart12 hPowNine2 hThetaInvar hDefHeight hK1 hK2 hDim11 g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨Siegel2.orbit_subvariety hL2 hEnergy4 hA2 hGradient hTranscend2 hChart12 hThetaInvar hL hN,
      Siegel2.dim_orbit_eq hL2 hEnergy4 hA2 hGradient hTranscend2 hBlockDep hChart12 hPowNine2 hThetaInvar hDefHeight hK1 hK2 hDim11 hL hN⟩,
    fun 𝔩 τ hN => Siegel2.thetaForms_domain_integral hA2 hGradient hTranscend2 hChart12 hL hN⟩
