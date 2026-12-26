/- Reading edition
Realizes chart coordinates as polynomial images, defines evaluation at a point on the
variety, identifies the local ring as a localization, and assembles local inputs to extend
the point to a place.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace point_extends_to_place

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aeval_mul_of_is_homogeneous8 {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdSum : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdSum]
  ring

theorem sub_eval_mem_span_X_sub_C {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def chartCoordEval (V : ImportedModel L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.chart2 b :=
  aeval fun a => ⟨V.x a / V.x b, coord_ratio_mem_chart V b a⟩

theorem coordMap_apply (V : ImportedModel L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (chartCoordEval V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, chartCoordEval, comp_aeval]
  rfl

theorem coordMap_surjective (V : ImportedModel L K) (b : Fin (V.M + 1)) (c : V.chart2 b) : ∃ P, chartCoordEval V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [coordMap_apply]; exact hP)⟩

section ev

variable {V : ImportedModel L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def chartEval6 (c : V.chart2 b) : L := aeval (fun a => y a / y b) (coordMap_surjective V b c).choose

include hcp in
theorem evalAux_coordMap (P : MvPolynomial (Fin (V.M + 1)) L) :
    chartEval6 y (chartCoordEval V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (coordMap_surjective V b (chartCoordEval V b P)).choose_spec
  have h := hcp ((coordMap_surjective V b (chartCoordEval V b P)).choose - P) (by
    rw [map_sub, ← coordMap_apply, ← coordMap_apply, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def chartEvalAlgHom2 : V.chart2 b →ₐ[L] L where
  toFun := chartEval6 y
  map_one' := by rw [← map_one (chartCoordEval V b), evalAux_coordMap hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := coordMap_surjective V b c
    obtain ⟨Q, rfl⟩ := coordMap_surjective V b d
    rw [← map_mul, evalAux_coordMap hcp, evalAux_coordMap hcp, evalAux_coordMap hcp, map_mul]
  map_zero' := by rw [← map_zero (chartCoordEval V b), evalAux_coordMap hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := coordMap_surjective V b c
    obtain ⟨Q, rfl⟩ := coordMap_surjective V b d
    rw [← map_add, evalAux_coordMap hcp, evalAux_coordMap hcp, evalAux_coordMap hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (chartCoordEval V b) r, evalAux_coordMap hcp, AlgHom.commutes]

theorem pointEval_coordMap (P : MvPolynomial (Fin (V.M + 1)) L) :
    chartEvalAlgHom2 hcp (chartCoordEval V b P) = aeval (fun a => y a / y b) P :=
  evalAux_coordMap hcp P

def chartEvalPrime : PrimeSpectrum (V.chart2 b) := ⟨RingHom.ker (chartEvalAlgHom2 hcp), RingHom.ker_isPrime _⟩

theorem mem_pointPrime_iff (c : V.chart2 b) : c ∈ (chartEvalPrime hcp).asIdeal ↔ chartEvalAlgHom2 hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : ImportedModel L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.chart2 b))

theorem chart_le_local_ring : V.chart2 b ≤ localRingSubalgebra q := fun _ h => mem_local_ring_of_mem_chart q h

def chartLocalAlgebra : Algebra (V.chart2 b) (localRingSubalgebra q) := (Subalgebra.inclusion (chart_le_local_ring q)).toRingHom.toAlgebra

attribute [local instance] chartLocalAlgebra

theorem is_scalar_tower_chart_local_ring : IsScalarTower L (V.chart2 b) (localRingSubalgebra q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem localRing_isLocalization : IsLocalization q.asIdeal.primeCompl (localRingSubalgebra q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.chart2 b) : K)⁻¹, inv_mem_local_ring_of_not_mem_prime s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (ne_zero_of_notMem s.2))⟩
  · obtain ⟨s, hs, h⟩ := mem_localization_iff_mem_local_ring.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : localRingSubalgebra q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] chartLocalAlgebra

theorem point_construction_of_chart_relations (hCoordinates2 : ExistsLocalDualDerivations) (hRegularPlace : RegularLocalPlaceExists) (hChartPoint : AffineRelationSpecialization) : PointExtendsToPlace := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => hChartPoint L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := chartEvalPrime hcp with hq
  have := localRing_isLocalization q
  have := is_scalar_tower_chart_local_ring q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (chartEvalAlgHom2 hcp (s : V.chart2 b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((mem_pointPrime_iff hcp _).2 h)
  let evalHom : localRingSubalgebra q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have hEvalAlgebraMap : ∀ c, evalHom (algebraMap (V.chart2 b) (localRingSubalgebra q) c) = chartEvalAlgHom2 hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : localRingSubalgebra q) (s c : V.chart2 b), (s : K) * r = c → evalHom r * chartEvalAlgHom2 hcp s = chartEvalAlgHom2 hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (localRingSubalgebra q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← hEvalAlgebraMap, ← hEvalAlgebraMap, ← map_mul, h']
  let evalMap6 : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] localRingSubalgebra q :=
    (IsScalarTower.toAlgHom L (V.chart2 b) (localRingSubalgebra q)).comp (chartCoordEval V b)
  have hEvalMapCoe : ∀ P, (evalMap6 P : K) = aeval f P := fun P => coordMap_apply V b P
  have hEvalMapComp : ∀ P, evalHom (evalMap6 P) = aeval g P := fun P => (hEvalAlgebraMap _).trans (pointEval_coordMap hcp P)
  have hunit : ∀ r : localRingSubalgebra q, evalHom r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := mem_localization_iff_mem_local_ring.1 r.2
    have hs' : chartEvalAlgHom2 hcp s ≠ 0 := fun h' => hs ((mem_pointPrime_iff hcp _).2 h')
    have hc : chartEvalAlgHom2 hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have hNotMemIdeal : (⟨_, hsr⟩ : V.chart2 b) ∉ q.asIdeal := fun h' => hc ((mem_pointPrime_iff hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => ne_zero_of_notMem hNotMemIdeal (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, mem_localization_iff_mem_local_ring.2 ⟨⟨_, hsr⟩, hNotMemIdeal, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.chart2 b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → localRingSubalgebra q := fun j => evalMap6 (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have hKerSpan : ∀ r : localRingSubalgebra q, evalHom r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := mem_localization_iff_mem_local_ring.1 r.2
      obtain ⟨P, hP⟩ := coordMap_surjective V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, pointEval_coordMap] at h1
        exact h1.symm
      have hDiffEq := sub_eval_mem_span_X_sub_C g P
      rw [hPz, map_zero, sub_zero] at hDiffEq
      have h1 : evalMap6 P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem evalMap6 hDiffEq
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨leadCoeff, coeffFamily, hsP, hEvalRest⟩ := hrel i
        have hQ : evalMap6 (leadCoeff * (X i - C (y i / y b)) - ∑ j, coeffFamily j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [hEvalMapCoe]; exact hEvalRest)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (evalMap6 leadCoeff) (by rw [hEvalMapComp]; exact hsP)).exists_left_inv
        have h3 : evalMap6 (X i - C (g i)) = w * ∑ j, evalMap6 (coeffFamily j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (localRingSubalgebra q) s = evalMap6 P := Subtype.ext (by
        rw [hEvalMapCoe, ← coordMap_apply, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (localRingSubalgebra q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = evalMap6 P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker evalHom := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, hEvalMapComp]
      exact hle h
  have hMemIff : ∀ r : localRingSubalgebra q, (r : K) ∈ localMaximalIdeal V b q ↔ evalHom r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(mem_pointPrime_iff hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((mem_pointPrime_iff hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := mem_localization_iff_mem_local_ring.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (mem_pointPrime_iff hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have hEqIdeal : spanOver (V.localRing2 b q) z = localMaximalIdeal V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → localRingSubalgebra q := fun i => ⟨c i, mem_localization_iff_mem_local_ring.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : localRingSubalgebra q) : K) := by
        simp [cr, z]
      rw [h1, hMemIff]
      exact (hKerSpan _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have hwMem : w ∈ localRingSubalgebra q := localIdeal_subset_localRing q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((hKerSpan ⟨w, hwMem⟩).1 ((hMemIff ⟨w, hwMem⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (chartEvalAlgHom2 hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, hDSpec, hpres⟩ := hCoordinates2 L K V n b q z hn hmax hEqIdeal
  let derivFamily : Fin n → Derivation L (localRingSubalgebra q) (localRingSubalgebra q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, mem_localization_iff_mem_local_ring.2 (hpres q le_rfl i r (mem_localization_iff_mem_local_ring.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have hDerivBasis : ∀ a i, derivFamily a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : localRingSubalgebra q) else 0 : localRingSubalgebra q) : K)
    rw [hDSpec.1 a i]
    split_ifs <;> rfl
  have hNoetherian : IsNoetherianRing (V.chart2 b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (localRingSubalgebra q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (localRingSubalgebra q) hNoetherian
  obtain ⟨-, hK⟩ := hRegularPlace n L (localRingSubalgebra q) evalHom t derivFamily hunit hKerSpan hDerivBasis
  have : IsFractionRing (localRingSubalgebra q) K := IsFractionRing.of_field (R := localRingSubalgebra q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := exists_eq_div_of_mem_chart V b w
    exact ⟨⟨a, chart_le_local_ring q ha⟩, ⟨s, chart_le_local_ring q hs⟩, rfl⟩
  obtain ⟨A, φ, hPhiSpec, hHeightSpec⟩ := hK K
  refine ⟨A, φ, hPhiSpec, fun G H e hG hH hHeightEq => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have hXG : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact aeval_mul_of_is_homogeneous8 hG _ _
  have hXH : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact aeval_mul_of_is_homogeneous8 hH _ _
  have hYG : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact aeval_mul_of_is_homogeneous8 hG _ _
  have hYH : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact aeval_mul_of_is_homogeneous8 hH _ _
  have hgHNe : aeval g H ≠ 0 := by
    rw [hYH] at hHeightEq
    exact right_ne_zero_of_mul hHeightEq
  obtain ⟨v, hInvMul⟩ := (hunit (evalMap6 H) (by rw [hEvalMapComp]; exact hgHNe)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← hEvalMapCoe]
    exact congrArg Subtype.val hInvMul
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have hvEq : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((evalMap6 G * v : localRingSubalgebra q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, hEvalMapCoe, hvEq, hXG, hXH]
    field_simp [pow_ne_zero e hxb]
  have hMulInv : evalHom (evalMap6 H) * evalHom v = 1 := by rw [← map_mul, hInvMul, map_one]
  rw [hEvalMapComp] at hMulInv
  have hEvalQuot : evalHom (evalMap6 G * v) = aeval y G / aeval y H := by
    rw [map_mul, hEvalMapComp, eq_inv_of_mul_eq_one_right hMulInv, hYG, hYH]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := hHeightSpec (evalMap6 G * v)
  rw [← hr]
  exact ⟨h, hφ.trans hEvalQuot⟩

end point_extends_to_place

theorem point_extends_to_place : PlaceExtensionStep := fun hCoordinates2 hRegularPlace hChartPoint =>
  point_extends_to_place.point_construction_of_chart_relations hCoordinates2 hRegularPlace hChartPoint

end ArithmeticCore.PluriformRegularity
