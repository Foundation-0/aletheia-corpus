/- Reading edition
Tracks equations, determinants and differential expressions through specialization.
Under the stated quantitative hypotheses, either infinitely many stabilizer
elements preserve the equations or the logarithmic height is bounded.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.M.MinorRatiosWithNonsingularJacobian
public import P.Consequences.Q.QuotientSizeArithmeticClosure
public import P.Consequences.U.UniversalPolynomialCoefficientSplit
public import P.Consequences.I.IteratedGrowthArithmeticBounds
public import P.Consequences.B.BoundaryCountAndIntegralPlaces
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta
open scoped Pointwise

namespace SpecializationStatement

theorem vanishing_of_specialization (S : ProductCompatibility) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous2 σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.RationalPoint2 K₀} {points10 : Fin (S.r + 1) → K₀} (h₀ : P₀.Has2 points10) (hSigmaZero : ∀ i, aeval points10 (σ i) = 0)
    {p : S.G.RationalPoint2 S.E} (hp : P₀.Specialises2 S.E p) : p.On2 σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have hMapHomogeneous : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : Homogeneous2 fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact hSigmaZero j) i
  have h2 := hp _ e hMapHomogeneous h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : ArithmeticCore.V.RationalPoint2 K F)

theorem val_eq_map_of_mem {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, h]

theorem mem_and_val_aeval_int {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [val_eq_map_of_mem zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', val_eq_map_of_mem zp (hu j)]

theorem mem_and_val_add {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := mem_and_val_aeval_int zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem mem_and_val_mul {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := mem_and_val_aeval_int zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem mem_and_val_sub {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := mem_and_val_aeval_int zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem val_zero2 : zp.val 0 = 0 := by
  have := (mem_and_val_aeval_int zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem val_one2 : zp.val 1 = 1 := by
  have := (mem_and_val_aeval_int zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem val_inv_of_mem {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, val_zero2]
  · have h := (mem_and_val_mul zp ha hi).2
    rw [mul_inv_cancel₀ h0, val_one2] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem mem_and_val_sum {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [val_zero2] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := mem_and_val_add zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem mem_and_val_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [val_eq_map_of_mem zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, val_eq_map_of_mem zp (hM i j)]
  rfl

end Val

theorem bounded_X_sub_one {σ : Type} (i : σ) : Bounded2 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have hNonzero : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair hNonzero]
  simp [coeff_sub, coeff_X', coeff_one, hNonzero, Ne.symm hNonzero]

theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize2 g y 0 :=
  ⟨X none, X_ne_zero _, bounded_mono (bounded_X none) hg, by simp⟩

theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize2 g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, bounded_mono (bounded_X_sub_one none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem mem_and_val_differential_expression {K F : Type} [Field K] [Field F] (zp : ArithmeticCore.V.RationalPoint2 K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    chartLogDifferential Λ b ξ cf D ∈ zp.A ∧
      zp.val (chartLogDifferential Λ b ξ cf D) = chartLogDifferential Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← val_inv_of_mem zp (hξ b) hb]
    exact mem_and_val_mul zp (hξ l) hb
  have hValLe7 : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, hDerivAux⟩ := hD _ (hq l).1
    split_ifs with hCond21
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have hInvRatioMem : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (mem_and_val_mul zp (hξ b) (hl l hCond21)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(mem_and_val_mul zp hDA hInvRatioMem).1, ?_⟩
      rw [(mem_and_val_mul zp hDA hInvRatioMem).2, val_inv_of_mem zp (hq l).1 hInvRatioMem, hDerivAux, (hq l).2]
    · exact ⟨hDA, by rw [hDerivAux, (hq l).2]⟩
  unfold chartLogDifferential
  have hs := mem_and_val_sum zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (mem_and_val_mul zp (hc l) (hValLe7 l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(mem_and_val_mul zp (hc l) (hValLe7 l).1).2, (hValLe7 l).2]

end SpecializationStatement

open SpecializationStatement in
theorem specialization_result_of_inputs : SpecializationStatement := by
  intro hSI G G' G'' hLiftToGPrime hJ' hT hSizeAux hBalance S g p ι' _ σ c hσ hComp hcard hSigmaDegLe hdc z P hPz hPOnSigma
  classical
  obtain ⟨o, hLambdaEmpty, hMappedZoNe⟩ := hPz.has_open_chart
  have hzoNe : z o ≠ 0 := fun h => hMappedZoNe (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun idx19 => c idx19.1 idx19.2.1 idx19.2.2
  have hPiDegreeBound : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact hSigmaDegLe i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let mappedCoeffs : CoeffIndex π → S.E := fun j => algebraMap S.k S.E (coeffVal π j)
  let mappedPoint : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have hOneLePow : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, points10, D, D₀, zp, hgm, hmAux, hgen, hind, hsize, hD, hspec, hSpecAux,
      hadj, hAlg19, hInterior, hInput5, hWEq22, hValMem7, hSizeMem⟩ :=
    hSizeAux (Fintype.card (CoeffIndex π) + g + (g + 2) ^ (g + 2)) (CoeffIndex π) (Fin (S.r + 1)) S.E mappedCoeffs mappedPoint
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hGrowth : Good G := hLiftToGPrime.1
  obtain ⟨hlt, -, -, hmono, hBounded, hAux, -⟩ := growth_closure_properties_hold G hGrowth
  have hIterTwentyFive : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have hWMem : ∀ i, W i ∈ zp.A := fun i => (hSizeMem _ (alg_of_size_mono (hsize i) hIterTwentyFive)).1
  have hValW : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (mappedCoeffs j)) points10 i := by
    rintro (j | l)
    exacts [hInput5 j, hWEq22 l]
  have hVanishTransfer : ∀ h, Bounded2 (G^[30] m) h → aeval (Sum.elim mappedCoeffs mappedPoint) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun hNonzero => hSpecAux h hb hNonzero h0
  have hxE : P.Has2 mappedPoint := by
    have h := hPz.smul (inv_ne_zero hMappedZoNe)
    convert h using 1
    funext l
    simp [mappedPoint, x, div_eq_inv_mul]
  have hCoordOne2 : mappedPoint o = 1 := by simp [mappedPoint, x, hzoNe]
  have hSigmaVanish : ∀ i, aeval mappedPoint (σ i) = 0 := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hxE).1 hPOnSigma
  have hLeIterThirty : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have hrLeG : S.r ≤ g := by omega
  have hbu : ∀ i, Bounded2 m (universalPoly π i) := fun i =>
    bounded_mono (bounded_universalPoly π hPiDegreeBound i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have hWAtO : W (.inr o) = 1 := by
    have h := hVanishTransfer (X (.inr o) - 1) (bounded_mono (bounded_X_sub_one _) (hLeIterThirty (by omega))) (by simp [hCoordOne2])
    simpa [sub_eq_zero] using h
  have hLeftEqnsVanish : ∀ i, aeval W (universalPoly π (.inl i)) = 0 := fun i => by
    refine hVanishTransfer _ (bounded_mono (hbu _) (hLeIterThirty le_rfl)) ?_
    · rw [show Sum.elim mappedCoeffs mappedPoint = Sum.elim (fun j => algebraMap S.k S.E (coeffVal π j)) mappedPoint from rfl,
        aeval_universalPoly]
      exact hSigmaVanish i
  have hValAeval : ∀ i, zp.val (aeval W (universalPoly π i)) = aeval points10 (π i) := fun i => by
    rw [(mem_and_val_aeval_int zp _ hWMem).2, ← aeval_universalPoly π i K₀ points10]
    congr 2
    funext j
    rcases j with j | l
    · rw [hValW]; rfl
    · rw [hValW]; rfl
  have hPZeroAtO : points10 o = 1 := by rw [← hWEq22 o, hWAtO, val_one2]
  have hSigmaZero : ∀ i, aeval points10 (σ i) = 0 := fun i => by
    have h := hValAeval (.inl i)
    rw [hLeftEqnsVanish i, val_zero2] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := hComp
  have hMuSpec := hμ K₀ o points10 hLambdaEmpty hPZeroAtO hSigmaZero
  obtain ⟨P₀, hP₀⟩ := importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hMuSpec.1.2.2 ⟨o, hLambdaEmpty, by rw [hPZeroAtO]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      PreservesFormImage (fun D : Derivation S.E K₀ K₀ => S.logDerivative D (P₀ : S.G.RationalPoint2 K₀)) D'
  · left
    obtain ⟨D', hDerivSpec, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, points10, hMuSpec.1, hP₀, hadj⟩ D' hDerivSpec hD'
    refine ⟨S.specialisationStabilizer P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.specialisations P₀ := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hP₀ hxE hPZeroAtO hCoordOne2).2 hInterior
    have h : b +ᵥ P ∈ S.specialisations P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact vanishing_of_specialization S hσ hP₀ hSigmaZero h
  · right
    push_neg at hst
    have hDual : ∀ t t' : T, D₀ t (points10 t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (hValMem7 t (W (.inr t')) (hWMem _)).2
      rw [hWEq22, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact val_one2 zp
      · exact val_zero2 zp
    have hDerivZero15 : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (points10 t) = 0) → D' = 0 := by
      intro D' h0
      have halg := hAlg19.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact FieldDerivations.derivation_zero_of_algebraic_adjoin D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval points10 (c i o l)
    have hOmegaValueEq : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.value2 a o points10 D' = ∑ i, μ a i • ∑ l, V i l * D' (points10 l) :=
      fun D' a => (hMuSpec.2 D').1 a
    have hPointDerivEq : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.logDerivative D' (P₀ : S.G.RationalPoint2 K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (points10 l) :=
      fun D' a => (S.G.sum_term_eq_triple_form S.homogeneous a (D'.restrictScalars S.k) hP₀ hMuSpec.1).trans (hOmegaValueEq D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (points10 l) = 0) → D' = 0 := by
      intro D' h0
      refine hDerivZero15 D' fun t => ?_
      exact S.spanning K₀ o points10 hMuSpec.1 (D'.restrictScalars S.k) (fun a => (hOmegaValueEq D' a).trans (by simp [h0])) t
    have hDerivImp : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (points10 l)) = ∑ l, V i l * s (points10 l)) → D' = 0 := by
      intro D' h
      by_contra hNonzero
      refine hst D' hNonzero fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.logDerivative u (P₀ : S.G.RationalPoint2 K₀) a) = S.logDerivative s (P₀ : S.G.RationalPoint2 K₀) a
      rw [hPointDerivEq, hPointDerivEq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, hJSpec, hJAux⟩ := exists_minor_ratios_det_ne_zero (fun t : T => points10 t) D₀ hDual hDerivZero15 V points10 hinj hDerivImp
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (CoeffIndex π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => universalPoly π (.inr (i, b, l))
    obtain ⟨⟨hTLeft, hTRight, -, -, -, -, -, hTAux, -⟩, -⟩ := hT
    let B : IndependentParameterField :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have hCardSumLe : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (CoeffIndex π ⊕ Fin (S.r + 1)) ⊕ (T × (CoeffIndex π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have hWQuotSize : ∀ i, QuotOfSize2 1 w (W i) := fun i => by
      simpa [w] using quot_of_size_aeval_of_bounded (w := w) (bounded_X (Sum.inl i))
    have hDerivWQuotSize : ∀ (t : T) i, QuotOfSize2 1 w (D t (W i)) := fun t i => by
      simpa [w] using quot_of_size_aeval_of_bounded (w := w) (bounded_X (Sum.inr (t, i)))
    have hGeneratorBound : ∀ j, AlgOfSize2 (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact alg_of_size_mono (hsize i) (hlt m).le
      · refine hTAux B m (D t) (W i) ⟨hCardSumLe, hCardSumLe, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact alg_of_size_zero _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [alg_of_size_one _ hm1, alg_of_size_zero _ hm1]
    have hStepLeIterTwentyFive : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have hQuotBound : ∀ e N, N ≤ G^[8] m → QuotOfSize2 N w e → AlgOfSize2 (G (G^[9] m)) B.y e := fun e N hN hq =>
      (hTRight B (G^[9] m) _).1 w e (fun j => alg_of_size_mono (hGeneratorBound j) (hlift (i := 1) (by omega) le_rfl))
        (quot_of_size_mono hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, AlgOfSize2 (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      hSizeMem e (alg_of_size_mono he (hStepLeIterTwentyFive (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have hOneLeInitial : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (hBounded 0 m m m a0 a0).2.2.2.1
      have hDoubleMLeStep : m + m ≤ G^[1] m := (hBounded 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (hBounded 1 m _ _ hDoubleMLeStep (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (hBounded 2 m _ 1 a2 (hlift (by norm_num) hOneLeInitial)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have hCOneLeIterFour : C₁ ≤ G^[4] m := (hBounded 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have hCOneAddTenLeIterFive : C₁ + 10 ≤ G^[5] m :=
        (hBounded 4 m _ _ hCOneLeIterFour (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (hAux m)))).1
      have hRankSuccLeIterFive : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans hDoubleMLeStep)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (hBounded 5 m _ _ hRankSuccLeIterFive hCOneAddTenLeIterFive).2.1
      have hBoundLeIter : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (hBounded 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (hBounded 7 m _ 1 hBoundLeIter (hlift (by norm_num) hOneLeInitial)).1
    have hBoundedEval3 : ∀ (P : MvPolynomial (CoeffIndex π ⊕ Fin (S.r + 1)) ℤ), Bounded2 m P →
        ∀ u : CoeffIndex π ⊕ Fin (S.r + 1) → K, (∀ j, QuotOfSize2 2 w (u j)) → QuotOfSize2 C₁ w (aeval u P) :=
      fun P hP u hu => quot_of_size_aeval_of_quot hP u hu
    have hQuotSizeAll : ∀ i (t : T), QuotOfSize2 ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := quot_of_size_sum (N := C₁ + 9) Finset.univ
        (fun l => aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          quot_of_size_mono (quot_of_size_mul (hBoundedEval3 _ (hbu _) W fun j => quot_of_size_mono (hWQuotSize j) (by norm_num))
            (hDerivWQuotSize t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (points10 l) := fun i t => by
      have hm : ∀ l, aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (points10 l) := fun l => by
        have h1 := (mem_and_val_aeval_int zp (universalPoly π (.inr (i, o, l))) hWMem).1
        have h2 := hValMem7 t _ (hWMem (.inr l))
        refine ⟨(mem_and_val_mul zp h1 h2.1).1, ?_⟩
        rw [(mem_and_val_mul zp h1 h2.1).2, h2.2, hWEq22, hValAeval]
        rfl
      have hs := mem_and_val_sum zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let minorDet : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (universalPoly π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (points10 l)).det
    have hfA : ∀ s, minorDet s ∈ zp.A ∧ zp.val (minorDet s) = f₀ s := fun s => by
      have h := mem_and_val_det zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have hFormNoneNe : minorDet none ≠ 0 := fun h0 => hJSpec ((hfA none).2.symm.trans (by rw [h0, val_zero2]))
    have hInvNoneMem : (minorDet none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, AlgOfSize2 (G (G^[9] m)) B.y
          (∑ l, aeval W (universalPoly π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        hQuotBound _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (hQuotSizeAll _ _)
      have hDerivZero15 := (hTRight B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (universalPoly π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (hTLeft B _ _ _ hDerivZero15 hDerivZero15).2.2.2.1
      exact (hSizeMem _ (alg_of_size_mono hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have hDerivDetNe : (Matrix.of fun s t : T => D t (minorDet (some s) / minorDet none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (minorDet (some s) / minorDet none) ∈ zp.A ∧
          zp.val (D t (minorDet (some s) / minorDet none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : minorDet (some s) / minorDet none ∈ zp.A ∧ zp.val (minorDet (some s) / minorDet none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← val_inv_of_mem zp (hfA none).1 hInvNoneMem]
          exact mem_and_val_mul zp (hfA _).1 hInvNoneMem
        have h2 := hValMem7 t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (mem_and_val_det zp (Matrix.of fun s t : T => D t (minorDet (some s) / minorDet none)) fun s t => (hq s t).1).2
      rw [h0, val_zero2] at h2
      refine hJAux (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have hUnitPropagate : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l)) =
          chartLogDifferential (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (universalPoly π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have hCoordNe : points10 b ≠ 0 := by
        rw [← hWEq22 b]
        exact (hSizeMem _ (alg_of_size_mono (hsize _) hIterTwentyFive)).2 hb
      have hunit := S.ω.unit K₀ points10 hMuSpec.1.2.2 ⟨o, hLambdaEmpty, by rw [hPZeroAtO]; exact one_ne_zero⟩ b hCoordNe
      have hLambdaNe : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← hWEq22 l, h0, val_zero2])
      have hInvMem : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (hSizeMem _ (alg_of_size_mono (hTLeft B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨hLambdaNe, fun i t => ?_⟩
      by_contra hNonzero
      have hAevalScaled : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (universalPoly π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (universalPoly π (.inr (i, b, l)))) = aeval (fun j => points10 j / points10 b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (coeffVal π j)) (fun j => points10 j / points10 b) j := by
          rintro (j | j)
          · exact ⟨hWMem _, by rw [Sum.elim_inl, hInput5]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← hWEq22, ← hWEq22, ← val_inv_of_mem zp (hWMem _) (hInvMem b)]
            exact mem_and_val_mul zp (hWMem _) (hInvMem b)
        have h := mem_and_val_aeval_int zp (universalPoly π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (coeffVal π j)) (fun j => points10 j / points10 b) from funext fun j => (hu j).2]
        exact aeval_universalPoly π _ K₀ _
      have hDiffMemAndVal := mem_and_val_differential_expression zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => hWMem _)
        (hInvMem b) (fun l _ => hInvMem l) (fun l => (hAevalScaled l).1) (fun a ha => hValMem7 t a ha)
      have hEntry := hentry i t
      have hValScaled : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (universalPoly π (.inr (i, b, l)))) = aeval (fun j => points10 j / points10 b) (c i b l) := fun l => (hAevalScaled l).2
      have hValDiff : zp.val ((∑ l, aeval W (universalPoly π (.inr (i, o, l))) * D t (W (.inr l))) -
          chartLogDifferential (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (universalPoly π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(mem_and_val_sub zp hEntry.1 hDiffMemAndVal.1).2, hEntry.2, hDiffMemAndVal.2]
        simp only [hWEq22, hValScaled]
        rw [sub_eq_zero]
        exact (hMuSpec.2 (D₀ t)).2 i b hCoordNe
      have hQuotRatio : ∀ l, QuotOfSize2 2 w (W (.inr l) / W (.inr b)) := fun l => quot_of_size_div (hWQuotSize _) (hWQuotSize _) hb
      have hQuotDeriv : ∀ l, QuotOfSize2 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact quot_of_size_div (quot_of_size_sub (quot_of_size_mul (hWQuotSize _) (hDerivWQuotSize t _)) (quot_of_size_mul (hWQuotSize _) (hDerivWQuotSize t _)))
          (by simpa [pow_two] using quot_of_size_mul (hWQuotSize (.inr b)) (hWQuotSize (.inr b))) (pow_ne_zero 2 hb)
      have h2 : QuotOfSize2 ((S.r + 1) * (C₁ + 10)) w (chartLogDifferential (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (universalPoly π (.inr (i, b, l)))) (D t)) := by
        have hValLe7 : ∀ l, QuotOfSize2 (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (universalPoly π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine quot_of_size_mul (hBoundedEval3 _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact quot_of_size_mono (hWQuotSize _) (by norm_num)
            · exact hQuotRatio j
          · split_ifs with hl
            · exact quot_of_size_div (hQuotDeriv l) (hQuotRatio l) (div_ne_zero (hLambdaNe l hl) hb)
            · exact quot_of_size_mono (hQuotDeriv l) (by norm_num)
        have h := quot_of_size_sum Finset.univ _ fun l _ => hValLe7 l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact quot_of_size_mono h (le_of_eq (by ring))
      have hq := quot_of_size_mono (quot_of_size_sub (hQuotSizeAll i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (hQuotBound _ _ hN hq)).2 (sub_ne_zero.2 hNonzero) hValDiff
    have key := hBalance m S.r p (CoeffIndex π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, hPolyProp, hPolyAux, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) hWAtO hUnitPropagate hFormNoneNe hDerivDetNe
    have hcomp : ∀ f : MvPolynomial (CoeffIndex π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim mappedCoeffs mappedPoint) f = algebraMap S.k S.E (aeval (Sum.elim (coeffVal π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (coeffVal π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have hVanishing7 : Specialises2 W (Sum.elim (coeffVal π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have hGLeIter : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have hEvalNe : aeval (Sum.elim (coeffVal π) x) h ≠ 0 := by
      intro h0
      exact hSpecAux h ⟨hPolyProp.1.trans hGLeIter, hPolyProp.2.trans (Nat.pow_le_pow_right two_pos hGLeIter)⟩ hPolyAux
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, hVMem, hV⟩ := exists_integral_outside_boundary S.ω z hLambdaEmpty hzoNe
    have hb := hbound S.k (coeffVal π) x hVanishing7 hEvalNe V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero hzoNe)).symm
    have hsum : ∑ j, logHeight₁ (coeffVal π j) =
        ∑ i, coeffHeight2 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight2 (c a b l) := by
      rw [sum_logHeight_coeffVal, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨hLiftBound, hLiftShift⟩ := iteratedLift_bound_and_shift (d := finrank ℚ S.k) hLiftToGPrime hJ' (param_sum_le_pow_add_six hcard (by
      have := card_coeffIndex_le π hPiDegreeBound
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) hmAux
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ coeffHeight2 q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, coeffHeight2 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight2 (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := boundary_count_nonneg S.ω z
    have hd := one_add_log_abs_discr_nonneg S.k
    rw [hz, add_assoc (S.ω.boundaryCount2 z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.boundaryCount2 z + (∑ i, coeffHeight2 (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight2 (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add hVMem le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hLiftBound) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLiftShift) hd

end ArithmeticResults.LogCotangent2
