module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.RealisationAlmostEverywhere
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaPolynomialZeroSet
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.AnalyticZeroSetNull
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaAnalytic
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.ThetaLineDifferentiable
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.ThetaRelationsPrime
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

private lemma twistedThetaRelations_refl_one {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    twistedThetaRelations L i τ M (Equiv.refl _) (fun _ => 1) = thetaRelations L i τ M := by
  unfold twistedThetaRelations thetaRelations
  congr 2
  funext c z
  simp

private lemma setting_of_cone {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} (hρ : IsThetaCone L i τ M F ρ) :
    ThetaRealize.Setting i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (thetaAnalytic_holds g M τ hτ c).differentiableOn,
    thetaDenominatorsAeOf_holds thetaAnalytic_holds analyticZeroSetNull_holds g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (Characteristic g M) L' →ₐ[L'] F'}

private lemma polyValue_map (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    ThetaRealize.polyValue i' τ (MvPolynomial.map (algebraMap L L') P) z =
      ThetaRealize.polyValue i τ P z := by
  simp only [ThetaRealize.polyValue, twistedThetaValue, MvPolynomial.eval₂_map, hi]

private lemma map_mem_thetaRelations (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (Characteristic g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ thetaRelations L' i' τ M ↔
      P ∈ thetaRelations L i τ M := by
  simp only [thetaRelations, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma map_eq_zero_iff (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ')
    (P : MvPolynomial (Characteristic g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from hρ',
    show RingHom.ker ρ = _ from hρ]
  exact map_mem_thetaRelations hi P

private def liftFun (hM : 0 < M) (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (Characteristic g M) L' →ₐ[L'] F') (k : thetaFunctionField hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (ThetaRealize.exists_quotient k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (ThetaRealize.exists_quotient k).choose_spec.choose)

private lemma liftFun_eq {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ')
    (k : thetaFunctionField hM ρ) {P Q : MvPolynomial (Characteristic g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    liftFun hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold liftFun
  generalize_proofs h
  obtain ⟨hQ₀, hk₀⟩ := h.choose_spec.choose_spec
  have hQ₀' := (map_eq_zero_iff hi hρ hρ' h.choose_spec.choose).not.mpr hQ₀
  have hQ' := (map_eq_zero_iff hi hρ hρ' Q).not.mpr hQ
  rw [div_eq_div_iff hQ₀' hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff hQ₀ hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (map_eq_zero_iff hi hρ hρ' _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def liftHom {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ') :
    thetaFunctionField hM ρ →+* F' where
  toFun := liftFun hM ρ ρ'
  map_one' := by
    change liftFun hM ρ ρ' 1 = 1
    rw [liftFun_eq hi hρ hρ' 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change liftFun hM ρ ρ' (a * b) = liftFun hM ρ ρ' a * liftFun hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := ThetaRealize.exists_quotient a
    obtain ⟨P', Q', hQ', hb⟩ := ThetaRealize.exists_quotient b
    rw [liftFun_eq hi hρ hρ' a hQ ha, liftFun_eq hi hρ hρ' b hQ' hb,
      liftFun_eq hi hρ hρ' (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change liftFun hM ρ ρ' 0 = 0
    rw [liftFun_eq hi hρ hρ' 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change liftFun hM ρ ρ' (a + b) = liftFun hM ρ ρ' a + liftFun hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := ThetaRealize.exists_quotient a
    obtain ⟨P', Q', hQ', hb⟩ := ThetaRealize.exists_quotient b
    have hQm := (map_eq_zero_iff hi hρ hρ' Q).not.mpr hQ
    have hQm' := (map_eq_zero_iff hi hρ hρ' Q').not.mpr hQ'
    rw [liftFun_eq hi hρ hρ' a hQ ha, liftFun_eq hi hρ hρ' b hQ' hb,
      liftFun_eq hi hρ hρ' (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ hQm hQm']
    simp only [map_add, map_mul]
    ring

private lemma liftHom_algebraMap {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ') (a : L) :
    liftHom (hM := hM) hi hρ hρ' (algebraMap L (thetaFunctionField hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change liftFun hM ρ ρ' _ = _
  rw [liftFun_eq hi hρ hρ' _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma liftHom_ratio {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ') (c : Characteristic g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ thetaFunctionField hM ρ) :
    liftHom (hM := hM) hi hρ hρ' ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change liftFun hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (Characteristic g M) L) = 0
  · have h0' := (map_eq_zero_iff hi hρ hρ' _).mpr h0
    rw [MvPolynomial.map_X] at h0'
    rw [liftFun_eq hi hρ hρ' _ (P := 0) (Q := 1) (by simp) (by simp [h0]), h0']
    simp
  · rw [liftFun_eq hi hρ hρ' _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma liftHom_mem {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ')
    (k : thetaFunctionField hM ρ) : liftHom hi hρ hρ' k ∈ thetaFunctionField hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := liftHom_ratio (hM := hM) hi hρ hρ' c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        thetaFunctionField hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : thetaFunctionField hM ρ) =
      algebraMap L (thetaFunctionField hM ρ) a from rfl, liftHom_algebraMap hi hρ hρ']
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : thetaFunctionField hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : thetaFunctionField hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : thetaFunctionField hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def thetaFieldLift {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ') :
    thetaFunctionField hM ρ →+* thetaFunctionField hM ρ' :=
  (liftHom hi hρ hρ').codRestrict _ (liftHom_mem hi hρ hρ')

private lemma realize_thetaFieldLift {hM : 0 < M} (hτ : Siegel τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : IsThetaCone L i τ M F ρ) (hρ' : IsThetaCone L' i' τ M F' ρ')
    (k : thetaFunctionField hM ρ) :
    ∀ᵐ z, ThetaRealize.realizeFun i' τ ρ' ((thetaFieldLift hi hρ hρ' k : _) : F') z =
      ThetaRealize.realizeFun i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := ThetaRealize.exists_quotient k
  have hQ' := (map_eq_zero_iff hi hρ hρ' Q).not.mpr hQ
  have h1 := ThetaRealize.realizeFun_eq_div (setting_of_cone hτ hρ) hQ hk
  have h2 := ThetaRealize.realizeFun_eq_div (setting_of_cone hτ hρ') hQ'
    (k := ((thetaFieldLift hi hρ hρ' k : _) : F')) (liftFun_eq hi hρ hρ' k hQ hk)
  refine ThetaRealize.ae_of_openFull ?_
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz2.2, hz1.2, polyValue_map hi, polyValue_map hi]

end Lift

private lemma exists_relation_of_extension {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (hne : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  have halgL : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (halgL j₀)).mul (halgL j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ hj₀, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma finiteDimensional_of_adjoin {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma exists_cyclotomic_extension (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma exists_thetaCone {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (thetaRelations L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), IsThetaCone L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (Characteristic g M) L ⧸ thetaRelations L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (Characteristic g M) L ⧸ thetaRelations L i τ M)
      (FractionRing (MvPolynomial (Characteristic g M) L ⧸ thetaRelations L i τ M))).comp
      (Ideal.Quotient.mkₐ L (thetaRelations L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma realize_of_extension {g M : ℕ} (hM : 0 < M) (hAtM : RealizeIndependentAt g M hM)
    (hIsFiniteSubextensionGroup : ThetaRelationsOverL g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : Characteristic g M → L}
    (hy : ProportionalTo i (thetaConstant M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} (hρ : IsThetaCone L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (Characteristic g M) L' →ₐ[L'] F'} (hρ' : IsThetaCone L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : thetaFunctionField hM ρ) : F) z = 0) :
    ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : ProportionalTo i' (thetaConstant M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have hdef : ThetaRelationsDefinedOver L' i' τ M := by
    refine le_antisymm ?_ (hIsFiniteSubextensionGroup τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [thetaRelations, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * thetaRealize i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((thetaFieldLift hi hρ hρ' (r j) : thetaFunctionField hM ρ') : F') z = 0 := by
    have hall := ae_all_iff.mpr fun j => realize_thetaFieldLift hτ hi hρ hρ' (r j)
    filter_upwards [hz, hall] with z hz1 hz2
    simp only [ThetaRealize.realizeFun] at hz2
    simp only [hz2]
    exact hz1
  have hker : RingHom.ker ρ' = twistedThetaRelations L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [twistedThetaRelations_refl_one]
    exact hρ'
  obtain ⟨e', halg, hne, hsum⟩ := hAtM τ hτ L' i' _ hy' hdef F' ρ' hρ' i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) hker n (fun j => thetaFieldLift hi hρ hρ' (r j)) c hc hz'
  let _ : Algebra (thetaFunctionField hM ρ) (thetaFunctionField hM ρ') :=
    (thetaFieldLift hi hρ hρ').toAlgebra
  have hΦ : ∀ a, algebraMap (thetaFunctionField hM ρ) (thetaFunctionField hM ρ')
      (algebraMap L (thetaFunctionField hM ρ) a) =
      algebraMap L' (thetaFunctionField hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (liftHom_algebraMap hi hρ hρ' a)
  have htop : ∀ y : thetaFunctionField hM ρ', y ∈ IntermediateField.adjoin
      (thetaFunctionField hM ρ) (Set.range (algebraMap L' (thetaFunctionField hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ) using 1
      exact Subtype.ext (liftHom_ratio hi hρ hρ' c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := finiteDimensional_of_adjoin hΦ htop
  have : CharZero (thetaFunctionField hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (thetaFunctionField hM ρ)).injective
  exact exists_relation_of_extension hΦ r e' halg hne hsum

theorem realizeIndependentOf_holds : RealizeIndependentOf := by
  intro hAt hOver g
  obtain ⟨M₁, hM₁, hAtM⟩ := hAt g
  obtain ⟨M₂, hM₂, hIsFiniteSubextensionGroup⟩ := hOver g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := exists_cyclotomic_extension L i (M ^ 2)
  obtain ⟨F', _, _, ρ', hρ'⟩ := exists_thetaCone L' i' τ M
    (thetaRelationsIsPrimeOf_holds thetaLineDifferentiable_holds g M L' i' τ hτ)
  exact realize_of_extension hM (hAtM M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (hIsFiniteSubextensionGroup M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ hρ' r c hc hz

end AbcNumberFields.ThetaHeights
