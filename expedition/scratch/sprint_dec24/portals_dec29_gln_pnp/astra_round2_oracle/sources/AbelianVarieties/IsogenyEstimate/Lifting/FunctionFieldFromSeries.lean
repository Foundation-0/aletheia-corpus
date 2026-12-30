import Mathlib
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import AbelianVarieties.IsogenyEstimate.Lifting.LiftingRing
import AbelianVarieties.IsogenyEstimate.Lifting.FunctionField
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.L.TorsionDeformation

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem hom_aeval {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem D_map (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, ff, cY, VariableL, VariableA, VariableP, VariableQ, VariableR, MvPolynomial.pderiv_X]

theorem D_map_all (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, D_map n]

theorem D_iter_map (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D_map_all, ih]

theorem aeval_D_iter {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : FiveVariablePolynomialRing ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    D_iter_map, MvPolynomial.aeval_map_algebraMap]

theorem top_val {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem iterate_derivation_X_zero_eq_zero (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : FiveVariablePolynomialRing ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from D_l ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem from_series {F : Type} [Field F] [NumberField F] (N M : ℕ) (l0 : F) (y : Fin 5 → F)
    (hLeaf : Core.Leaf y M) (hy0 : y 0 = l0) (Φl Φx Φy : PowerSeries F) (Φv : Fin 5 → PowerSeries F)
    (hΦl : Φl = PowerSeries.C l0 + PowerSeries.X)
    (hT : (Leg (ToLaurentSeries Φl)).toAffine.Nonsingular (ToLaurentSeries Φx) (ToLaurentSeries Φy))
    (hord : addOrderOf (Point.some _ _ hT) = N) (hN5 : 5 ≤ N)
    (hvel1 : ∀ i, ToLaurentSeries (Φv i) = vel (ToLaurentSeries Φl) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (hvel2 : ∀ i, Φv i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := ToLaurentSeries Φl
  let TK : (Leg ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have hgC : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C l0 + Polynomial.X) = ℓ := by
      simp only [g, ℓ, hΦl, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C l0 + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, hgC, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, ToLaurentSeries Φx, ToLaurentSeries Φy}
  have hℓE : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : ToLaurentSeries Φx ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hyE : ToLaurentSeries Φy ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, hℓE⟩
  let xE : E := ⟨ToLaurentSeries Φx, hxE⟩
  let yE : E := ⟨ToLaurentSeries Φy, hyE⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (Leg lE).toAffine.Nonsingular xE yE := by
    have := map_nonsingular (Leg lE).toAffine (f := φ) Subtype.val_injective xE yE
    rw [show (Leg lE).toAffine.map φ = Leg ℓ by ext <;> simp [Leg, a2, φ, lE]] at this
    exact this.1 hT
  let TE : (Leg lE).toAffine.Point := Point.some xE yE hE
  obtain ⟨m, hinj, hpt⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom E (LaurentSeries F) φ lE
  have hmT : m TE = TK := by
    obtain ⟨h', e⟩ := hpt xE yE hE
    rw [e]; rfl
  have hTEord : addOrderOf TE = N := by
    rw [← addOrderOf_injective m hinj TE, hmT]; exact hord
  have hCmap : (AddSubgroup.zmultiples TE).map m = AddSubgroup.zmultiples TK := by
    rw [AddMonoidHom.map_zmultiples, hmT]; rfl
  haveI : Finite (AddSubgroup.zmultiples TE) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, hTEord ▸ addOrderOf_nsmul_eq_zero TE⟩).finite_zmultiples
  have hvelE : ∀ i, φ (vel lE (AddSubgroup.zmultiples TE) i) = vel ℓ (AddSubgroup.zmultiples TK) i := by
    intro i
    rw [← veluData_map φ lE m hpt hinj, hCmap]; rfl
  have hlE : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, xc TE, IsogenyEstimate.V.yc TE} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine L3_abs hlE TE N M hTEord (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, hG0, hGd, hGj⟩ := hLeaf i hi
  refine ⟨G, hG0, hGd, ?_⟩
  apply φ.injective
  rw [map_zero, hom_aeval φ]
  have hfun : φ ∘ ![lE, vel lE (AddSubgroup.zmultiples TE) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![Φl, Φv i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hvelE i]; exact (hvel1 i).symm
  rw [hfun, ← hom_aeval]
  suffices hps : MvPolynomial.aeval ![Φl, Φv i] G = 0 by rw [hps, map_zero]
  let α : FiveVariablePolynomialRing ℚ →+* F := (MvPolynomial.aeval y : FiveVariablePolynomialRing ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (IsogenyEstimate.G.G3i_holds (FiveVariablePolynomialRing ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have hΨ0 : Ψ (MvPolynomial.X 0) = Φl := by
    rw [hΨ, hΦl]
    ext j
    simp only [IsogenyEstimate.G.derivSeries, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from D_l ℚ]
    · rw [iterate_derivation_X_zero_eq_zero, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have hΨi : Ψ (MvPolynomial.X i) = Φv i := by
    rw [hΨ, hvel2 i]
    unfold IsogenyEstimate.G.derivSeries
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [aeval_D_iter]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [IsogenyEstimate.G.derivSeries, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [hGj j, smul_zero]
  rw [hom_aeval Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![Φl, Φv i] by
    funext k; fin_cases k
    · exact hΨ0
    · exact hΨi] at hz

end

end IsogenyEstimate.L.TorsionDeformation

namespace IsogenyEstimate.L

open Polynomial IntermediateField WeierstrassCurve.Affine TorsionDeformation

theorem L3_holds : L3 := by
  intro F _ _ _ N M l0 x1 y1 h hl0 hl1 hN5 hord hLeaf
  classical
  have hU : UnitsO (⊤ : ValuationSubring F) l0 N :=
    ⟨top_val _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), top_val _ three_ne_zero,
      top_val _ hl0, top_val _ (sub_ne_zero.2 (Ne.symm hl1))⟩
  obtain ⟨⟨DA, hDA, hDAl, hDAh⟩, hall⟩ := parameterDerivationExists_holds F l0 x1 y1 h N ⊤ hN5 hord hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top y1)
  have H := hall DA hDA hDAl hDAh
  dsimp only at H
  obtain ⟨-, hΦl, hT, hTord, hvel1, hvel2⟩ := H
  exact from_series N M l0 _ hLeaf rfl _ _ _ _ hΦl hT hTord hN5 hvel1 hvel2
