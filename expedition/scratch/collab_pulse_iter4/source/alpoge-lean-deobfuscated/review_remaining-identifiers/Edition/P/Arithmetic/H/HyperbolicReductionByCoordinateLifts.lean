/- Reading edition
Combines linear transport of hyperbolicity, coordinate substitutions, and valuation
comparisons to derive the hyperbolic height bound from the bounded specialisation
hypothesis and auxiliary assumptions.
-/

import P.Arithmetic.V.ValuationControlledHeightReductions
import P.Arithmetic.W.WeightedConeLiftReduction
import P.Arithmetic.W.WeightedHomogeneousSpecialization

noncomputable section

namespace ArithmeticCore.DoubleExpInput

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2 Hyperbolic2 Brody2

namespace HyperbolicHeightReduction3

theorem map_imported_chain {N N' : ℕ} (ι : ComplexVec N' →L[ℂ] ComplexVec N) {S : Set (ComplexVec N)} {S' : Set (ComplexVec N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : ComplexVec N'} (hc : ImportedChain S' L p q) : ImportedChain S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX hSupport50 ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (hSupport50 z hz)) ha hc0 ih

theorem hyperbolic_modulo_of_linear_pullback {N N' : ℕ} (ι : ComplexVec N' →L[ℂ] ComplexVec N) {S Δ : Set (ComplexVec N)}
    {S' Δ' : Set (ComplexVec N')} (h : importedHyperbolicModulo S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : importedHyperbolicModulo S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, map_imported_chain ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def representativeOrZero (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def extractResidue (b : Fin (M + 1)) (w : Fin (M + 1) → K) : ComplexVec (M + 1) →L[ℂ] ComplexVec (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := representativeOrZero b w
      map_add' := fun u v => by
        funext i
        simp only [representativeOrZero, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [representativeOrZero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem extractResidue_apply (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : ComplexVec (M + 1)) :
    extractResidue b w v = representativeOrZero b w v :=
  rfl

open Classical in
def swapAndReplaceZeros (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem swapAndReplaceZeros_zero (hb : w b = 1) : swapAndReplaceZeros b w 0 = 1 := by
  simp [swapAndReplaceZeros, hb]

theorem swapAndReplaceZeros_ne_zero (j : Fin (M + 1)) : swapAndReplaceZeros b w j ≠ 0 := by
  unfold swapAndReplaceZeros
  split_ifs with h
  exacts [one_ne_zero, h]

theorem representativeOrZero_fill : representativeOrZero b w (swapAndReplaceZeros b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [representativeOrZero, swapAndReplaceZeros, hi]

theorem swapAndReplaceZeros_mem_range (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, swapAndReplaceZeros b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [swapAndReplaceZeros, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [swapAndReplaceZeros, h]⟩

theorem fill_eq_zero_coord_of_swap_zero (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    swapAndReplaceZeros b w j = swapAndReplaceZeros b w 0 := by
  simp [swapAndReplaceZeros, hj, hb]

theorem eq_zero_of_representativeOrZero_eq_zero (hb : w b ≠ 0) {v : ComplexVec (M + 1)} (hWitness : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : representativeOrZero b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [representativeOrZero, hj] using this
  have hZeroAux : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [hWitness j hj, hZeroAux]
    rfl
  · exact key j hj

open Classical in
def tripleForm {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem tripleForm_isHomogeneous {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (tripleForm b w c P).IsHomogeneous a :=
  ProjectiveHeights2.homogeneous_aeval_of_weighted hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem aeval_triple_form {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (tripleForm b w c P) = value2 (algebraMap k A c) (representativeOrZero b w v) P := by
  rw [tripleForm, value2, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [representativeOrZero, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (HyperbolicReduction.dim M g + 1) :=
  fun o => o.elim (HyperbolicReduction.stepIndex M g b (b, 1)) fun i => HyperbolicReduction.stepIndex M g b (i, 0)

theorem aeval_rename_gen {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (HyperbolicReduction.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      value2 (z (HyperbolicReduction.stepIndex M g b (b, 1))) (fun i => z (HyperbolicReduction.stepIndex M g b (i, 0))) P := by
  rw [aeval_rename, value2]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem bounded_rename_gen (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : Bounded2 h P) : Bounded2 h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (HyperbolicReduction.coeffAbsSum_rename_le2 _ _).trans hP.2⟩

theorem aeval_lift_rename_gen {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (HyperbolicReduction.lift M g b θ y) (rename (gen M g b) P) = value2 θ ((y b)⁻¹ • y) P := by
  rw [aeval_rename_gen]
  congr 1
  · rw [HyperbolicReduction.lift_stepIndex]
    simp [hb]
  · funext i
    rw [HyperbolicReduction.lift_stepIndex]
    simp

theorem off_boundary_of_translated_unit {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, IsForm2 g e (B j))
    {z : Fin (HyperbolicReduction.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (HyperbolicReduction.stepIndex M g b (i, l)) = t ^ (l : ℕ) * w i)
    {basisPolys2 : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (basisPolys2 j) = value2 t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {pivotIndex8 : Fin (HyperbolicReduction.dim M g + 1)}
    (hO : ∀ i, z i / z pivotIndex8 ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z pivotIndex8)
      (HyperbolicReduction.translateWitt M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    Log2.OffBoundary2 basisPolys2 e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨one_le_I_two, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (HyperbolicReduction.stepIndex M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have hdeg : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z pivotIndex8) = fun i => (z pivotIndex8)⁻¹ ^ (1 : Fin (HyperbolicReduction.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, ProjectiveHeights2.aeval_weighted_scale (HyperbolicReduction.translate_isHomogeneous M g b c (B j') (hB j').1),
    HyperbolicReduction.aeval_translate M g b c (B j') hdeg z t w hz] at hj
  have key : (z pivotIndex8)⁻¹ ^ (e + 1) * (w c * value2 t w (B j')) =
      w c / z pivotIndex8 * ((w one_le_I_two / z pivotIndex8) ^ e * (value2 t w (B j') / w one_le_I_two ^ e)) := by
    have h1 : w one_le_I_two ^ e * (w one_le_I_two ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z pivotIndex8)⁻¹ ^ (e + 1) * (w c * value2 t w (B j'))
        = (z pivotIndex8)⁻¹ ^ (e + 1) * (w c * value2 t w (B j')) * (w one_le_I_two ^ e * (w one_le_I_two ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z pivotIndex8) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w one_le_I_two / z pivotIndex8) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w one_le_I_two / z pivotIndex8)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (value2 t w (B j') / w one_le_I_two ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem volume_control_of_hyperbolic_lift {F : Type} [Field F] [NumberField F] (log_lt_of_data : Log2.ValuativeFormsOfChainSeparation) (hFramework : VolumeControlFromLogGeneralType)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, IsForm2 g (a i) (E i)) (hB : ∀ j, IsForm2 g e (B j)) (hh : IsForm2 t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional2 g ![θ])
    (hHyperbolicCone : importedHyperbolicModulo (cone2 (σ θ) E B) {x | value2 (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (hEquationsVanish : ∀ i, value2 θ y (E i) = 0) (hSomeNonzero : ∃ j, value2 θ y (B j) ≠ 0) (hyh : value2 θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : ImportedHeightTransferSite (HyperbolicReduction.dim M g))
    (hDegreePos2 : 0 < X.n) (hSpecialises12 : Specialises2 X.x (HyperbolicReduction.lift M g b θ y))
    (hrel : ∀ ρ, Bounded2 g' ρ → aeval (HyperbolicReduction.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    HasVolumeControlledRatios X fun j : Fin (r * (M + 1)) =>
      HyperbolicReduction.translateWitt M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have hBounded3 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (HyperbolicReduction.dim M g + 1)) ℤ}, h ≤ g' → Bounded2 h ρ →
      Bounded2 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, HyperbolicReduction.lift M g b θ y (HyperbolicReduction.stepIndex M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    HyperbolicReduction.lift_stepIndex M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (HyperbolicReduction.stepIndex M g b (b, 1)) with ht'
  have hx0 : X.x (HyperbolicReduction.stepIndex M g b (b, 0)) = 1 := by rw [HyperbolicReduction.stepIndex_base]; exact X.one
  have hx : ∀ i l, X.x (HyperbolicReduction.stepIndex M g b (i, l)) = t' ^ (l : ℕ) * X.x (HyperbolicReduction.stepIndex M g b (i, 0)) := by
    intro i l
    have h := hrel (HyperbolicReduction.rel M g b i l) (hBounded3 hg' (HyperbolicReduction.rel_bounded M g b i l)) (by
      simp only [HyperbolicReduction.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [HyperbolicReduction.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, hHNeZero, hHBounded, hHRelation⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => HyperbolicReduction.stepIndex M g b (b, 1)) H)
      (hBounded3 (by omega) ⟨(totalDegree_rename_le _ _).trans hHBounded.1, (HyperbolicReduction.coeffAbsSum_rename_le2 _ _).trans hHBounded.2⟩) (by
        have hc : (HyperbolicReduction.lift M g b θ y ∘ fun _ => HyperbolicReduction.stepIndex M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact hHRelation)
    rw [aeval_rename] at h
    exact HyperbolicReduction.isIntegral_of_aeval_eq_zero t' H hHNeZero h
  have hRoot5 : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine HyperbolicReduction.mem_aroots_minpoly t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (HyperbolicReduction.stepIndex M g b (b, 1)) : MvPolynomial (Fin (HyperbolicReduction.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (HyperbolicReduction.lift M g b θ y))
      (MvPolynomial.X (HyperbolicReduction.stepIndex M g b (b, 1)) : MvPolynomial (Fin (HyperbolicReduction.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := hSpecialises12 _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, hRoot5⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have hCastC : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have hGenMapC : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have hTrdeg : HasTrdeg2 (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, hBaseCoord⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (HyperbolicReduction.stepIndex M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (HyperbolicReduction.stepIndex M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, hBaseCoord]
  have hvb : v0 b = 1 := by rw [← hBaseCoord, hx0]
  have hVal2 : ∀ P, aeval X.x (rename (gen M g b) P) = value2 t' v0 P := fun P => by
    rw [aeval_rename_gen]
    congr 1
    funext i
    exact hBaseCoord i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (HyperbolicReduction.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * value2 θ y P :=
    fun hP => by rw [aeval_lift_rename_gen M g θ hb, ProjectiveHeights2.eval_homogeneous_lift hP]
  have hvBound : ∀ i, value2 t' v0 (E i) = 0 := fun i => by
    rw [← hVal2]
    refine hrel _ (hBounded3 (by omega) (bounded_rename_gen M g b (hE i).2)) ?_
    rw [hlift (hE i).1, hEquationsVanish i, mul_zero]
  have hNonzero : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      value2 θ y P ≠ 0 → value2 t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := hSpecialises12 (rename (gen M g b) P) (by rw [hVal2]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (swapAndReplaceZeros b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (HyperbolicReduction.stepIndex M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← hCastC]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [swapAndReplaceZeros, hi]
  let Y : ImportedModel (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, swapAndReplaceZeros b v0, swapAndReplaceZeros_zero hvb, swapAndReplaceZeros_ne_zero, hadj⟩
  have hEvalEq6 : ∀ P, aeval (swapAndReplaceZeros b v0) (tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value2 t' v0 P :=
    fun P => by
    rw [aeval_triple_form, hCastC, representativeOrZero_fill]
  have hTripleEval : ∀ P (u : ComplexVec (M + 1)),
      aeval u (tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value2 (σ θ) (extractResidue b v0 u) P :=
    fun P u => by rw [aeval_triple_form, hGenMapC, extractResidue_apply]
  have hLin2 : ∀ u : ComplexVec (M + 1), ImportedLogarithmicSpecialAck.IsPointOf2 Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (fill_eq_zero_coord_of_swap_zero hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have hHyperbolic : importedHyperbolicModulo {u : ComplexVec (Y.M + 1) | ImportedLogarithmicSpecialAck.IsPointOf2 Y u ∧
      ∃ l, aeval u (tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine hyperbolic_modulo_of_linear_pullback (extractResidue b v0) hHyperbolicCone ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (eq_zero_of_representativeOrZero_eq_zero hb1 (hLin2 u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← hTripleEval]
        exact hu.2 _ _ (tripleForm_isHomogeneous b v0 _ (hE i).1) ((hEvalEq6 _).trans (hvBound i))
      · rwa [← hTripleEval]
    · rintro u - hu
      show aeval u _ = 0
      rw [hTripleEval]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := eq_zero_of_representativeOrZero_eq_zero (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, hLin2 q hq j hj, hLin2 p hp j hj])
        (by rw [← extractResidue_apply, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have hlog := log_lt_of_data (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) hDegreePos2 hTrdeg
    (fun l => tripleForm_isHomogeneous b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := hSomeNonzero
      exact ⟨j, fun h0 => hNonzero (hB j).1 hj ((hEvalEq6 (B j)).symm.trans h0)⟩)
    (tripleForm_isHomogeneous b v0 _ hh.1) (fun h0 => hNonzero hh.1 hyh ((hEvalEq6 h).symm.trans h0)) hHyperbolic
  exact hFramework (HyperbolicReduction.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => tripleForm b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (swapAndReplaceZeros b v0) hDegreePos2 hlog fun O pivotIndex8 hComponentAux incidentLineFiber => off_boundary_of_translated_unit b hB hz (fun j => hEvalEq6 (B j)) (swapAndReplaceZeros_mem_range hvb)
      hComponentAux.2.2 incidentLineFiber

end HyperbolicHeightReduction3

open HyperbolicHeightReduction3 in
theorem HyperbolicHeightReduction3 : HyperbolicHeightReduction2 := by
  intro _ log_lt_of_data hFramework G G' hLift2 hPBound2 g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ hZeroLocus3 y hy hyh
  obtain ⟨hy0, hEquationsVanish, hSomeNonzero⟩ := hy
  obtain ⟨b, hybNeZero⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := hybNeZero
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have hData6 : Data2 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => HyperbolicReduction.translateWitt M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨HyperbolicReduction.dim_add_mul_le_pow g M r hMr, fun j => ⟨HyperbolicReduction.translate_isHomogeneous _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (HyperbolicReduction.totalDegree_translate_le _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (HyperbolicReduction.coeffAbsSum_translate_le _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hPrimePos : HyperbolicReduction.lift M g b (θ : F) y 0 = 1 := by
    rw [← HyperbolicReduction.stepIndex_base M g b, HyperbolicReduction.lift_stepIndex]; simp [hb]
  have hExistsEval : ∃ j, aeval (HyperbolicReduction.lift M g b (θ : F) y)
      (HyperbolicReduction.translateWitt M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨hInvJNonneg, hj0⟩ := hSomeNonzero
    refine ⟨finProdFinEquiv (hInvJNonneg, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [HyperbolicReduction.aeval_lift_translate M g b b (θ : F) y (B hInvJNonneg) (hB hInvJNonneg)]
    simp [hb, hj0]
  rcases hPBound2 ((g + 2) ^ (g + 3)) (HyperbolicReduction.dim M g) (r * (M + 1)) _ _ hData6 F
      (HyperbolicReduction.lift M g b (θ : F) y) hPrimePos hExistsEval with key | ⟨X, hDegreePos2, -, hSpecialises12, hrel, hnot⟩
  swap
  · exact absurd (volume_control_of_hyperbolic_lift log_lt_of_data hFramework hE hB hh σ (θ : F) hθ hZeroLocus3 hEquationsVanish hSomeNonzero hyh hb hg2 X hDegreePos2 hSpecialises12 hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := HyperbolicReduction.growth_pow_add_le_of_lift G G' hLift2 g (finrank ℚ F) hd
  have hGBound : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, hGood⟩, hIterBound⟩ := hLift2
    have auxiliaryBlockCompatibility : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (hGood x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := hGood (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (hGood g))
    have hMon := hmono.monotone_iterate_of_le_map (auxiliaryBlockCompatibility g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := hMon (by norm_num)
      _ ≤ G' g := hIterBound g
  have hc := HyperbolicReduction.lifted_boundary_le_boundary g θ B (fun _ => e) hB y b hb hSomeNonzero
  have hLiftNonneg : 0 ≤ count2 (fun j : Fin (r * (M + 1)) => HyperbolicReduction.translateWitt M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (HyperbolicReduction.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (HyperbolicReduction.lift M g b (θ : F) y) :=
        HyperbolicReduction.logHeight_le_lift M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast hGBound) hc hLiftNonneg (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end ArithmeticCore.DoubleExpInput
