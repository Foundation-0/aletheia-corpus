/- Reading edition
Uses degree control under specialization and a forward growth estimate to establish a Witt
input bound for models with a linear defining polynomial.
-/

import P.Vojta.W.WittHeightAlgebraicityHypotheses
import P.Vojta.W.WittChartAndQuotientFoundations
import P.Arithmetic.W.WittPullbacksAndClearedTaylorOperators
import P.Arithmetic.W.WittDenominatorClearingByExactWeight

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.V ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
open PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

private lemma specialize_X_pow_mul {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * f) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c f := by
  simp [specialize]

private lemma total_degree_specialize_monomial_le {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, specialize_X_pow_mul, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma total_degree_specialize_le2 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (total_degree_specialize_monomial_le c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma mul_add_two_add_le_forward_step {a : ℕ} {G G' : ℕ → ℕ} (hG : ForwardStep a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hShiftSqLeG : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = baseGrowth a b := rfl
    _ ≤ G b := hG.1.2 b
  have hIdLe : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hShiftSqLeG b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hShiftSqLeG g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hIdLe 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem degree_one_period_eval {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ}
    {num : ExceptionalFamily ζ φ → MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : QuotientRepresentation 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PrimeFieldClosure p)}
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n} {R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n}
    {h : MvPolynomial σ (PrimeFieldClosure p)} (he : h.totalDegree ≤ e)
    (hValEq14 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (evalParamsVars c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
      (∀ f i, evalParamsVars c' x 𝒜.D * Z f i = evalCoeffPoly c' x Θ (𝒜.z f i)) →
      (∀ f, evalParamsVars c' x 𝒜.D * β f = evalCoeffPoly c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = scaledWittEval (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ h) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i)
    (hResidue12 : HasInjectivePullbackProperties p (PrimeFieldClosure p) n)
    {R' : Fin m → φ → WittCoordinatePolynomial (PrimeFieldClosure p) n (Option ζ)} {A' : Fin m → WittCoordinatePolynomial (PrimeFieldClosure p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Option σ) S) (y : CoordinateFamily p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S]
    (x : CoordinateFamily p (GridBoundary (σ ⊕ ν) φ ⊕ ExceptionalFamily ζ φ) S)
    (h0 : (evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PrimeFieldClosure p) _ x (scaledGridSum p _ n (R' i) -
      coordVar p _ n (.inl (.inr (.inr 0))) * gridSumCombination p _ n (R' i)) = 0) ∧
    ev (PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := ExceptionalFamily ζ φ) (specialize c' den) *
        wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordIndex4 s)) (homogenizeToDegree8 e h)) -
      ∑ i, pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i)) * scaledGridSum p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  simp only [eval_witt_polynomial_specialize] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' g)
    with hSRel
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hcc
  have hden : IsUnit (evalParamsVars cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨targetValue, hInverse⟩ := hN.exists_left_inv
  have hTargetMulEqOne : targetValue * x (.inl (.inl none)) = 1 := hInverse
  set t : σ ⊕ ν → WittVector p S := fun l => targetValue * x (.inl (.inl (some l))) with htDef
  have hCoeffFactor : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hTargetMulEqOne
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -evalParamsVars cc t (𝒜.W.coeff 0) with hThetaDef2
  have hΘ : evalCoeffPoly cc t Θ 𝒜.W = 0 := by
    rw [evalCoeffPoly, 𝒜.monic.eq_X_add_C hW]
    simp [hThetaDef2]
  obtain ⟨hunit, hIdLe, hComponents⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hCoeffFactor ht hΘ
  obtain ⟨-, -, hD, hB, hUnitAux, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hComponentEq⟩ := (hComponents hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hComponentEq hIdLe hUnitAux
  obtain ⟨dInv, hLeftInv⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hQSpec⟩ := hValEq14 S t Θ (fun f => dInv * evalCoeffPoly cc t Θ (𝒜.β f))
    (fun f j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (coeff_zero_ne_zero_of_is_unit hD) hΘ
    (fun f j => mul_mul_cancel_of_mul_eq_one hLeftInv _) (fun f => mul_mul_cancel_of_mul_eq_one hLeftInv _)
  have hQ : ∀ i f, q i = frobeniusMap p n S (dInv * evalCoeffPoly cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, scaledWittEval, coeff_map_frobenius]
  have hRightCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (GridBoundary.boundaryFactor f b)) * (dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination dInv * hz f b j - x (.inr (some (f, b, j))) * hLeftInv
  have hPullEval : ∀ i f b, ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) =
      frobeniusMap p n S (x (.inl (GridBoundary.boundaryFactor f b))) ^ (n * k) *
        ev (PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hResidue12 _ (grid_block_index_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ gridBlockIndex b f) _ (coeff_zero_ne_zero_of_is_unit (hUnitAux f b)) (fun j => hRightCoordEq f b j)
  have hd : frobeniusMap p n S dInv * frobeniusMap p n S (evalParamsVars cc t 𝒜.D) = 1 := by
    rw [← map_mul, hLeftInv, map_one]
  have hPullEvalMul : ∀ i f b, ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) *
      frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (x (.inl (GridBoundary.boundaryFactor f b))) ^ (n * k) *
          frobeniusMap p n S (evalParamsVars cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hPullEval, hQ i f, map_mul]
    linear_combination -(frobeniusMap p n S (x (.inl (GridBoundary.boundaryFactor f b))) ^ (n * k) *
      frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f))) *
        ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
      frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl) (evalParamsVars cc t 𝒜.D)
          (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [gridCofactorSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f'))) * hPullEvalMul i f b
  have hProductNeZero : ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (frobeniusMap p n S)).ne_zero
  have hMappedComponentEq := congrArg (frobeniusMap p n S) hComponentEq
  have hMappedBlockEq := congrArg (frobeniusMap p n S) hIdLe
  simp only [map_mul, map_add, map_pow, map_prod] at hMappedComponentEq hMappedBlockEq
  have hSectionEval : ∀ i (j : Fin 4) b, ev (PrimeFieldClosure p) _ x (gridWeightedSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) := fun i j b => by
    simp only [gridWeightedSum, map_sum, map_mul, ev_coord_var_eq_frobenius_map hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, scaledGridSum, gridSumCombination, map_mul, map_add, map_mul, hSectionEval, hSectionEval,
      ev_coord_var_eq_frobenius_map hn, ev_coord_var_eq_frobenius_map hn, ev_coord_var_eq_frobenius_map hn]
    refine (mul_left_inj' hProductNeZero).1 ?_
    rw [zero_mul]
    linear_combination frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * frobeniusMap p n S (x (.inr none)) * hL i 2 true +
      q i * hMappedComponentEq
  ·
    have hSpecializeEval : ev (PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := ExceptionalFamily ζ φ) (specialize c' den)) =
        frobeniusMap p n S (evalParamsVars cS (x ∘ Sum.inl) den) := by
      rw [denominatorFrobeniusPower, map_pow, ev_eval_witt_polynomial_coeff_zero hn Sum.inl, eval_witt_polynomial_specialize]
      rfl
    have hAux := ev_frobeniusLift_eq (K := PrimeFieldClosure p) hn (fun l => t (.inl l)) h
    have hEvalEq : ev (PrimeFieldClosure p) (fun _ : GridBoundary (σ ⊕ ν) φ ⊕ ExceptionalFamily ζ φ => n) x
        (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordIndex4 s)) (homogenizeToDegree8 e h))) =
        frobeniusMap p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
          q i := by
      rw [ev_frobeniusLift_eq hn, aeval_rename,
        aeval_homogenize_to_degree2 he _ (fun l => frobeniusMap p n S (t (.inl l))) (fun l => by
        change frobeniusMap p n S (x (.inl (.inl (some (.inl l))))) =
          frobeniusMap p n S (x (.inl (.inl none))) * frobeniusMap p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← hAux, hQSpec]
      rfl
    have hAv : ∀ i, ev (PrimeFieldClosure p) _ x (pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i))) =
        frobeniusMap p n S (evalParamsVars cS (x ∘ Sum.inl) cof) *
          (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hResidue12 _ Sum.inl_injective).2.2.1, cofactorFrobeniusMulPull, map_mul, map_pow,
        ev_eval_witt_polynomial_coeff_zero hn (fun a => a), (hResidue12 _ grid_boundary_coord_index_injective).2.2.1,
        eval_witt_polynomial_specialize,
        hA' i S ((x ∘ Sum.inl) ∘ GridBoundary.coordIndex4) (fun l => t (.inl l)) (coeff_zero_ne_zero_of_is_unit hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSpecializeEval, hEvalEq, map_sum]
    simp only [map_mul, hAv, scaledGridSum, ev_coord_var_eq_frobenius_map hn, hSectionEval]
    refine (mul_left_inj' hProductNeZero).1 ?_
    rw [zero_mul]
    have hs : (∑ i, frobeniusMap p n S (evalParamsVars cS (x ∘ Sum.inl) cof) *
          (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) * (frobeniusMap p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex true f) (R' i f)))) *
          ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (evalParamsVars cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl)
            (evalParamsVars cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (frobeniusMap p n S (evalParamsVars cS (x ∘ Sum.inl) cof) *
        frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) * ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        frobeniusMap p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i) * hMappedBlockEq - hs

theorem ArithmeticBoundInputs.degree_one_period_input : holdsAfterForwardStep LinearPeriodQuotientReduction := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hAuxInput _
    p _ c' c hc hExists3 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, hConstructionAux, hValEq14⟩ := hExists3
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (mul_add_two_add_le_forward_step hG (by omega) (by omega)).trans hk''
  have hResidue12 : HasInjectivePullbackProperties p (PrimeFieldClosure p) n := ArithmeticCore.UniformSelection.IsSplitGadget.split_gadget_property_all_levels p (PrimeFieldClosure p) n
  have hClear : HomogenizationProperty p (PrimeFieldClosure p) n := ArithmeticCore.UniformSelection.IsSplitGadget.clear p (PrimeFieldClosure p) n
  choose R' hR' using fun i f => hClear (ζ := ζ) k (R i f) hn ((hConstructionAux i).2 f)
  choose A' hA' using fun i => hClear (ζ := σ) k (A i) hn (hConstructionAux i).1
  have key := degree_one_period_eval hn hW hP hc he hValEq14 hResidue12
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hGNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMem : ∀ i f b, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hResidue12 _ (grid_block_index_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' i f).1)
  have hSectionMem : ∀ i j b, gridWeightedSum p (PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPullMem i f b)
  have hTruePullMem : ∀ i f, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hResidue12 _ (grid_block_index_injective true f)).1 τ _ _ (mem_weight_at_most_of_exact_weight3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => scaledGridSum p _ n (R' i), fun i => gridSumCombination p _ n (R' i),
    fun i => cofactorFrobeniusMulPull p _ n c' cof (A' i), homogenizeToDegree8 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_to_degree_ne_zero he h0, homogenize_to_degree_is_homogeneous2 he,
    jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coord_var_mem_weight_at_most hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le16 (coord_var_mem_weight_at_most hn τ _) (hτ f).2.1) (hTruePullMem i f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hSectionMem i 2 true)) (by linarith)
  · exact add_mem (mem_weight_at_most_of_le16 (hSectionMem i 3 false) (by linarith))
      (mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hSectionMem i 2 true)) (by linarith))
  · refine mem_weight_at_most_of_le16 (mul_mem_weightAtMost (coeff_zero_frobenius_pow_mem_weight_at_most hn _)
      ((hResidue12 _ grid_boundary_coord_index_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (total_degree_specialize_le2 c' cof).trans hAuxInput.1
    linarith
  · exact jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ArithmeticCore.V.FourPointHypotheses
