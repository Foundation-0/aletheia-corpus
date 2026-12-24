/- Reading edition
Combines bounded fiber witnesses, group, form-relation and further inputs to show growth
points carry expansion data with a tagged matrix limit.
-/

import P.PureShimura.C.ChartMapsAndEtaleDerivations
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.A.ArithmeticReductionStepStatements
import P.PureShimura.E.ExpansionAndTorusStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 TrivSqZeroExt
section
variable {p n l m : ℕ} {H : Transfer4.WeightedLieData n l} {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {a : LocalAlgebraicChart n m R}
end
theorem expansion_data_of_growth (output : boundedFiberWitnesses) (frobeniusLift_package_of_inputs : LiftAdmissibleAndUnique) (fb : FrobeniusStructureUnique) (exists_frobenius_compatible_eval : hasTranslationInvariantSize.etaleUnitMinorLifting) (grp : GroupStructureAndHeckeTori) (formRelation_main_properties : FormalNeighborRelationAxioms) : ExpansionDataFromGrowth := fun D C g hArg => by
  obtain ⟨c1, -, frobeniusLift_package_of_inputs⟩ := frobeniusLift_package_of_inputs D C g hArg
  obtain ⟨c2, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨fbConst, -, exists_frobenius_compatible_eval⟩ := exists_frobenius_compatible_eval D C g hArg
  obtain ⟨slotLabels, -, grp⟩ := grp D C g hArg
  obtain ⟨auxConst, -, formRelation_main_properties⟩ := formRelation_main_properties D C g hArg
  refine ⟨c1 + c2 + fbConst + slotLabels + auxConst + 1, by omega, fun p hp e eg hc y u ⟨hy, ⟨T, hT, hν⟩, hq⟩ m0 => ?_⟩
  obtain ⟨γ, hGammaMem, hGammaSpec⟩ := (grp p e eg (by omega)).2.2.2.1 _ _ _ m0
  replace frobeniusLift_package_of_inputs := frobeniusLift_package_of_inputs p e eg (by omega) 3
  replace exists_frobenius_compatible_eval := exists_frobenius_compatible_eval p e eg (by omega) 3
  replace formRelation_main_properties := (formRelation_main_properties p e eg (by omega)).2
  subst eg
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₁, h1⟩ := Function.ne_iff.1 (B.model.ne y hy)
  haveI : Nonempty _ := ⟨i₁⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => e.v.ν (C.θ 3 y i)
  have h2 : 0 < e.v.ν (C.θ 3 y i) := (e.v.ν.pos h1).trans_le (hi i₁)
  have h3 : ∀ j, e.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact div_le_one_of_le₀ (hi j) h2.le
  have ch : normProduct.LocalAlgebraicChart e.w C i y := ⟨hy, e.v.ν.pos_iff.1 h2, fun j => (e.hMemIff14 _).2 (h3 j), T, hT, fun j hj => e.one2 (by
    rw [Transfer4.digitIndex, (ciSup_le hi).antisymm (le_ciSup (Finite.bddAbove_range fun i => e.v.ν (C.θ 3 y i)) i),
      ← div_eq_one_iff_eq (pow_pos h2 _).ne', ← map_pow, ← map_div₀, ← Finset.prod_const, ← Finset.prod_div_distrib,
      ← Finset.mul_prod_erase _ _ hj, map_mul] at hν
    exact (h3 j).antisymm (hν.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _)
      ((e.hMemIff14 _).1 (prod_mem fun k _ => (e.hMemIff14 _).2 (h3 k))))))⟩
  have fx : ∀ i j, e.v.σ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j := fun i j => sub_eq_zero.1 (e.v.ν.eq_zero.1
    ((le_of_forall_pos_le_add fun ε h => by
      obtain ⟨q, k⟩ := hq i j _ (half_pos h)
      have := e.v.ν.sub_le (e.v.σ (C.θ 3 y i / C.θ 3 y j)) q (C.θ 3 y i / C.θ 3 y j)
      rw [e.v.ν.map_sub q, show ∀ a, e.v.σ a - (q : ℂ) = e.v.σ (a - q) from fun a => by rw [map_sub, map_ratCast], (e.v.fr _).1] at this
      linarith).antisymm (e.v.ν.nonneg _)))
  obtain ⟨a, ha, x, E, on, fr⟩ := e.approxData.hFrob3 1 i y one_pos ch fun j => e.lowerTail.2 (by
    have := (e.v.fr _).2 (h3 j)
    rw [pow_one]
    rwa [fx, e.v.ν.map_sub] at this)
  obtain ⟨i₀, f, co, -⟩ := e.approxData.fn 3 a ha
  let σ' : e.w.V →+* e.w.V := (e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
    (e.hMemIff14 _).2 ((e.v.fr _).1.trans_le ((e.hMemIff14 _).1 a.2))
  have hSigmaFix : σ'.comp x = x := by
    obtain ⟨y₁, E₁, hOneLeI⟩ := e.approxData.all a ha (σ'.comp x)
    have k := co _ _ _ on
    have hAdjPairs := co _ _ _ hOneLeI
    obtain ⟨γ₀, hGammaZero, e0⟩ := (B.sep y₁ hAdjPairs.1.1 y hy).1 ⟨_, div_ne_zero k.1.2.1 hAdjPairs.1.2.1, funext fun j => by
      have : C.θ 3 y₁ j / C.θ 3 y₁ i₀ = C.θ 3 y j / C.θ 3 y i₀ := by rw [← hAdjPairs.2, ← fx, ← k.2]; rfl
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ k.1.2.1]⟩
    refine ((a.additional_joint_input_proof x y E on y).1 ⟨i, ch, ch, fun _ _ _ => by simp⟩).unique ⟨⟨E₁ * normProduct.ratMatrixToComplex (castMap2 γ₀)⁻¹, ((a.fr _ _ _ hOneLeI).2.2 _ _).2
      ⟨γ₀, hGammaZero, e0, by rw [← K.complexCast_castInt, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, K.admissible_inv_mul (K.height_of_mem_congruence hGammaZero), rat_cast_single_one, Matrix.mul_one]⟩⟩, fun r => ?_⟩
      ⟨⟨E, on⟩, fun _ => by simp⟩
    have := Valuation.map_add_lt _ (fr r) (e.lowerTail.2 ((e.v.fr _).2 ((e.hMemIff14 _).1 (x r).2)))
    rw [pow_one, sub_add_sub_cancel', Valuation.map_sub_swap] at this
    exact this
  obtain ⟨h, h4, h5⟩ := e.approxData.eta 3 a ha i₀ f co
  have p0 : (p : IsLocalRing.ResidueField e.w.V) = 0 := (map_natCast (IsLocalRing.residue _) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((e.w.V.valuation_lt_one_iff _).2 e.w.lt))
  obtain ⟨s, hs⟩ := base_scale_input ((IsLocalRing.residue _).comp x) a.d a.t a.dt (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp [p0]) f h h4 h5
  obtain ⟨ξ, rfl⟩ := exists_frobenius_compatible_eval a ha x (fun j => f (s j)) ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs) fun j =>
    ⟨⟨⟨x (f (s j)), (e.hK.2 _).2 fun ε h => ((co _ _ _ on).2 (s j)).symm ▸ (hq _ _ ε h).elim fun q k =>
      ⟨q, SubfieldClass.ratCast_mem _ q, k⟩⟩, (x _).2⟩, rfl⟩
  have hCompEq : e.frobeniusOnValuationRing.comp ξ = ξ := RingHom.ext fun r => Subtype.ext (Subtype.ext ((e.hK.1 _).trans
    (congrArg Subtype.val (DFunLike.congr_fun hSigmaFix r))))
  obtain ⟨φ, hφ⟩ := (frobeniusLift_package_of_inputs a ha).1
  obtain ⟨⟨G, hScaledFixed, hMapFixed⟩, hWittCoeff⟩ := fb ⊤ p e.μ hp.out (by omega) (fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    show |e.H.wt i ⬝ᵥ e.μ| ≤ 1
    rw [abs_le]
    omega) _ _ _ ((frobeniusLift_package_of_inputs a ha).2 φ hφ).1 _ e.frobeniusOnValuationRing ξ (output.2 p e.toLoc).2.1 (output.2 p e.toLoc).2.2.2.1
  have hGMapEq : G.map e.frobeniusOnValuationRing = G := hMapFixed _ (by have := hScaledFixed.map e.frobeniusOnValuationRing rfl; rwa [hCompEq] at this)
  have u : IsUnit (G.map e.W.subtype) := by
    obtain ⟨k, a, rfl⟩ := (hWittCoeff G hScaledFixed).1
    rw [Matrix.map_mul, hCofWeight, diagonal_map (map_zero _)]
    refine (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit ?_)).mul (a.1.1.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hWittRel : ∀ k ∈ levelCongruenceSet D p 3, ∀ h, h = 1 → FieldInequalityAt (⟨y, k, E⟩ : CoordinateFamily e) a (e.ι.comp ξ) h := fun k hk h e1 =>
    ⟨ha, ⟨⟨i, ch⟩, hk.1⟩, _, Eq.rfl' _, hk, E, on, by rw [e1, Matrix.one_mul]⟩
  have mk : CombinedMaskIndex (⟨y, 1, E⟩ : CoordinateFamily e) 1 ((p : e.K) • (G.map e.W.subtype)⁻¹) := ⟨one_mem _, a, ξ,
    hWittRel 1 K.one_mem_levelSet _ (Matrix.map_one _ (map_zero _) (map_one _)), φ, G, hφ, hScaledFixed, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.smul_mul, (mul_inv_and_inv_mul u).2]⟩
  have wn := (formRelation_main_properties _ _ _ mk).2.1
  rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at wn
  refine ⟨E, _, γ, hGammaSpec, rfl, ⟨1, one_mem _, isUnit_one, mem_cone_iff.2 blockTriangular_one, mk⟩, ?_, hGammaMem, ⟨a, _, _, 1, hWittRel 1 K.one_mem_levelSet _ rfl,
    hWittRel _ (K.levelSet_mul_mem K.one_mem_levelSet hGammaMem) _ (Matrix.map_one _ (map_zero _) (map_one _)),
    fun r => (congrArg Subtype.val (DFunLike.congr_fun hSigmaFix r)).symm, y, _, γ, E, m0, hGammaSpec, ?_⟩, wn⟩
  · rw [Nat.cast_smul_eq_nsmul]
    refine (map_nsmul e.σ.toRingHom.mapMatrix p _).trans (congrArg (p • ·) ((map_inv' u e.σ.toRingHom).trans (congrArg _ ?_)))
    exact congrArg (·.map e.W.subtype) hGMapEq
  · rw [show γ * (1 : SquareMatrix D.n (HasBoundedProjectiveCoords p)) = 1 * γ by simp]
    exact Eq.rfl' _
end PureShimura2.LatticeModel
