/- Reading edition
Combines explicit tower bounds on structure constant size with field goodness results to
establish several group theoretic statements with constants bounded by explicit functions
of the input size.
-/

import P.SpecialPoints.F.FactorialUnitThresholds
import P.PureShimura.C.ChevalleyStatementsAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.reg2 : HoldsAt (AuxiliaryBounds · 4) GramDeterminantAndGenerationBounds rfl := by
  intro n l H σ R₀ hR sz
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c₀, _, hc₀⟩ := exists_strong_unit_bound σ sz hT.1
  choose op hab2 hKillingNe using σ.of_equiv2
  have hKillingNe2 : ∀ i, PureShimura2.killingMatrix2 H.L ℤ i (op i) ≠ 0 := fun i h => hKillingNe i (by
    have : PureShimura2.killingMatrix2 H.L ℝ i (op i) = ((PureShimura2.killingMatrix2 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [PureShimura2.killingMatrix2]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ AuxiliaryBounds R₀ 3, ∀ i : Fin n, (PureShimura2.killingMatrix2 H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.killingMatrix2 _ _).slotDegree hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : AdmissibleRing H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura2.killingMatrix2 H.L O i (op i)) := fun i _ => by
    have : PureShimura2.killingMatrix2 H.L O i (op i) = ((PureShimura2.killingMatrix2 H.L ℤ i (op i) : ℤ) : O) := by simp [PureShimura2.killingMatrix2]
    rw [this]
    exact det_unit_and_eq_inv_mul_vec hu (hKillingNe2 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => exists_conj_to_torus_of_regular γ hab2 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact exists_conj_into_cartan I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing PowerSeries
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.exists_factorial_bound_good_field {n l : ℕ} {H : WeightedLieData n l} (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds2.ScaleAtLeast65536 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ AuxiliaryBounds R₀ 3 + AuxiliaryBounds R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    IsGoodRing H k ∧ AdmissibleRing H k ∧ ∀ Λ, powerSeriesHenselProperty H k Λ :=
  let ⟨c, p, a, b⟩ := exists_factorial_unit_bound σ sz (PureShimuraBounds2.FiniteGrowthAlgebra.ninety_nine_le_of_large hR); let ⟨d, q, _, e⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.reg2 n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (SecondAuxIndex.withinBounds_top_of_factorial (SecondAuxIndex.factorial_le_tensorPow (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open PureShimuraBounds2.FiniteGrowthAlgebra (exists_factorial_bound_good_field)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.hSignSq : HoldsAt (AuxiliaryBounds · 5) tripleNormLimit rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, c0, hc⟩ := exists_factorial_bound_good_field σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, hFlatRep⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.exists_jordan_conj δ (hFlatRep Λ), fun y h => K_eq_G_top γ.two ▸ γ.exists_conj_mem_cartan_of_semisimple δ (hFlatRep Λ) h,
    fun t a t' b h c e => (γ.exists_weyl_conj_of_torus_conj δ a b c e).imp fun s f => ⟨γ.mem_normalizer2 f.1, f.2⟩⟩
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open PureShimuraBounds2.FiniteGrowthAlgebra (exists_factorial_bound_good_field)
open IsLocalRing MvPolynomial
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.inv2 : HoldsAt (AuxiliaryBounds · 5) InvariantsSeparateCartanOrbits rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_bound_good_field σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_factorial_unit_bound σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : Vec2 n k, ∃ t, ConjugateToCartanPlusPositive H y t := fun k _ _ u y =>
    let ⟨γ, δ, hFlatRep⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.exists_conj_into_nonpos δ (hFlatRep ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hKCond := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom hKCond.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((map_orbitPoly _ _ _).trans (ht.model_hom_ext_of_projection hKCond this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := map_orbitPoly (integralClosure A K).val.toRingHom (σ.weylGroup_finite (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact pairEval_single j t ▸ e ▸ ht.int _ hKCond.toTaggedIndex b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : Vec2 n k) s, ConjugateToCartanPlusPositive H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, b1, b2⟩ := exists_valuationSubring_residue_lift (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := exists_algClosure_lift (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (b1 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using b2 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := ConjugateToCartanPlusPositive.val δ (y := β' ∘ X) (by
      have := ht.map e hKCond.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have hResidueComm := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at hResidueComm
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, map_orbitPoly, map_orbitPoly, t1]), map_orbitPoly, map_orbitPoly]
    exact (hs.map lam (h2 k u).1.two).model_hom_ext_of_projection (γ.map (residue O)) hResidueComm
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (map_mem_group φ γ.two ((K_eq_G_top γ.two).le hg)), by
      rwa [← mulVec_mulVec, mapMatrix_mulVec_comp2]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.ad_weight_zero_eq_diagonal (y := y) a
  obtain ⟨s', hs'⟩ := σ.ad_weight_zero_eq_diagonal (y := y') a'
  obtain ⟨ω, hOmegaEq, hOmegaSpec⟩ := exists_weyl_of_orbitPoly_eq (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.exists_monomial_of_lattice (Λ := ⊤) (by simpa using hOmegaEq)
  obtain ⟨g', -, hGPrimeSpec, -⟩ := γ.G_le_units g1
  refine ⟨g, γ.mem_normalizer2 ⟨g1, w, g2, by simpa using hOmegaEq⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [ad_sub, (γ.G_le_heightSubmodule g1).1.ad_mulVec_eq_conj hGPrimeSpec, hs, hs', show g * degree4 H s = degree4 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, hGPrimeSpec, mul_one, sub_self]
  rw [degree4, degree4, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (hOmegaSpec _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open PureShimuraBounds2.FiniteGrowthAlgebra (exists_factorial_bound_good_field)
open IsLocalRing
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.pairModel_property : HoldsAt (AuxiliaryBounds · 5) KummerInertiaRootGeneration rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_bound_good_field σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_factorial_unit_bound σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok hCond pr hTraceBounds t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', hFlatRep⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have hResidueComm : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ hCond.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← digitIndex_eq_prod_map] at hn
  obtain ⟨h, a1, _, a2, u, a3, hIterAckFour, hIterAckFive⟩ := γ'.exists_jordan_conj δ' (hFlatRep Λ) (map_mem_group _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 a2
  obtain ⟨-, b1, b2⟩ := γ'.eq_one_of_lower_torus_upper (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, digitIndex (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [digitIndex, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow hIterAckFive, ← (γ'.mem_lieAut_of_mem_G a1).1.mul_left_inj, ← (SemiconjBy.pow_right hIterAckFour e).eq, ← q, ← map_twistedNorm hResidueComm, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (eq_zero_of_mem_all_levels (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.mem_upper_iff.1 a3).2 fun j ih => by
    have := mem_affineLineGrading_of_le (mul_mem_affineLineGrading (SecondAuxIndex.lattice_add_mem2 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.mem_upper_iff.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, b2, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [SecondAuxIndex.torusElement2, diagonal_pow, f, SecondAuxIndex.unitPow_single] using congrFun₂ b1 b b)
  replace a1 := group_le_map _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have hZetaFixed : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← hResidueComm, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, hTraceBounds]; simp)))))
  obtain ⟨d, d1, d2, d3, hDPow⟩ : ∃ d, d = H.scale2 (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _), by rw [mapMatrix_tensorPow, hZetaFixed], by rw [tensorPow_pow, hTraceBounds, tensorPow_one]⟩
  obtain ⟨d', hCombinedCost, hDerivSixZero, -⟩ := γ.G_le_units d2
  obtain ⟨k, hAdjointPairs, -, hKAddTwo⟩ := γ.exists_twisted_conj δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.G_le_heightSubmodule d2).1 hDerivSixZero
    (fun _ a => mulVec_mem_supportedOn_of_graded (γ.G_le_heightSubmodule d2).2 a (SecondAuxIndex.lattice_add_mem2 Λ)) (mul_mem hg hCombinedCost) (fun A _ _ J ρ sj r1 _ hImageEq hImageSpec y theta_mem_projective_cone p p' p1 p2 => by
      have hGammaMap := γ.map (algebraMap O A)
      have s2 := map_mem_group (algebraMap O A) γ.two d2
      have hDMap := congrArg (algebraMap O A).mapMatrix d3
      have hMapEq54 := congrArg (algebraMap O A).mapMatrix hDPow
      have hLift := twistedNorm_conj (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← map_twistedNorm r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at hLift
      rw [mul_supported, ← r1, ← mul_supported] at hDMap
      rw [map_pow, map_one] at hMapEq54
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → Vec2 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ idealSupportedVectors H Λ J ∧ digitIndex ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [digitIndex, S, ad_zero]⟩ fun m ih =>
          have a := twisted_mulVec_mem_idealSupported ρ hImageSpec (fun _ a => mulVec_mem_supportedOn_of_graded (hGammaMap.G_le_heightSubmodule s2).2 a (SecondAuxIndex.lattice_add_mem2 Λ)) ih.1
          ⟨add_mem theta_mem_projective_cone a, by
            rw [digitIndex, ih.2, map_mul, map_pow, hDMap, map_add, map_one, ad_map_ringHom, mul_assoc, ← mul_assoc D, mul_add, (hGammaMap.G_le_heightSubmodule s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, one_add_ad_mul_one_add_ad hImageEq theta_mem_projective_cone a, mul_assoc, pow_succ']⟩
      have hSZero : S e = 0 := hGammaMap.inj (add_eq_left.1 (((S1 e).2.trans (by rw [hMapEq54, mul_one])).symm.trans (hLift.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ hCond.map (algebraMap O A)).exists_left_inv
      have hSumShift := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [hSZero, show S 0 = 0 from rfl, add_zero, add_zero] at hSumShift
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, hSumShift]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (congrMod_iff_quotient_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, hIterAckFour, mul_one, mul_supported, ← hResidueComm, d1, mapMatrix_tensorPow, SecondAuxIndex.tensorPow_eq_torusElt]
        exact congrArg (SecondAuxIndex.torusElement2 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, hAdjointPairs, _, d1 ▸ hKAddTwo⟩
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing MvPolynomial PureShimura2.E.FrobeniusTwistIntegrality
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.frobeniusTwistedSurjectivity_bound : HoldsAt (AuxiliaryBounds · 4) FrobeniusTwistedSurjectivity rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_unit_bound σ sz hT.1
  obtain ⟨c2, _, h2⟩ := exists_control_unit_bound σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut hCond2 g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have hThetaMem : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ PrimeFieldClosure2 H A Λ ∧ φ.mapMatrix θ ∈ PrimeFieldClosure2 H A (Λ : Set _)ᶜ := fun φ =>
    ⟨mem_stabilizer_iff_entries_zero.2 fun a b p q => (congrArg φ (by_contra fun z => p ((hCond2 a b z).2 q))).trans (map_zero φ),
      mem_stabilizer_iff_entries_zero.2 fun a b p q => (congrArg φ (by_contra fun z => q ((hCond2 a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : SquareMatrix n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.iInf_ker_eval_isPrime (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := exists_twisted_conjugate γ'.G_le_units (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.mem_G_of_forall_eval_eq_zero (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := group_le_map (residue O) γ.two residue_surjective b
      exact γ'.conj_mem_G_of_preserves (δ.map (residue O)) μ (homRep_map (residue O) aut.2) e1 (hThetaMem (residue O)).1 (hThetaMem (residue O)).2
        (by rw [fr]; exact map_mem_group _ γ.two (map_mem_group τ γ.two c))) (map_mem_group (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := group_le_map (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.exists_twisted_conj δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (hThetaMem (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ hMapEq54 y theta_mem_projective_cone _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (idealSupportedVectors H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (idealSupportedVectors H Λ J).restrictScalars O →+ (idealSupportedVectors H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, twisted_mulVec_mem_idealSupported ρ hMapEq54 (hThetaMem (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, hVSpec⟩ := exists_semilinear_solution f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, theta_mem_projective_cone⟩
      exact ⟨v, v.2, (congrArg Subtype.val hVSpec).trans (hf v)⟩) a3 (congrMod_iff_quotient_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.empty2 : HoldsAt (AuxiliaryBounds · 3) IntegralSemisimpleConjugacy rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := lie_dimension_and_power_scale_bounds hR sz; omega : 1 ≤ AuxiliaryBounds _ 3), one_pos, (integral_semisimple_conjugacy n l H σ).choose_spec.2⟩
end PureShimura2.FiniteGrowthAlgebra
