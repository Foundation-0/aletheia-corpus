/- Reading edition
Combines general type sections, primality criteria, base change, height bounds,
projections and integral model witnesses to prove that integral models yield relations of
bounded height.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial NumberField SmoothHypersurfaces2 ProjectiveVarieties2.E ProjectiveVarieties2.B

theorem SizeBound2.exists_fin_transcendenceBasis {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ y : Fin n → R, IsTranscendenceBasis k y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans h)
  exact ⟨_, hs.comp_equiv e.symm⟩

theorem SizeBound2.up {N n c c' : ℕ} {B B' : ℝ} {K : Type} [Field K] [NumberField K] {I : Ideal (Poly2 N K)} (l : c ≤ c') (l' : B ≤ B') :
    HasBoundedHeightRelation n c B I → HasBoundedHeightRelation n c' B' I := fun ⟨L, R, hOneLeITwo, hAlphaLe, hOneLeCTwo, hScaledCTwoLe, hCubicLe, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, hOneLeITwo, hAlphaLe, hOneLeCTwo, hScaledCTwoLe, hCubicLe, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => (h α).trans l'⟩

theorem SizeBound2.saturation_map_saturation_eq (o : CoreFoundations) {N : ℕ} {K L J : Type} [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → Poly2 N K) :
    hom_isSaturated ((hom_isSaturated (gen G)).map (map φ)) = hom_isSaturated (gen (quarterMin φ G)) := by
  let _ := φ.toAlgebra
  rw [((o.gen N K J G).2.2.2 L φ).1]
  exact (congrArg hom_isSaturated (o.field N K L (gen G)).2.1.symm).trans (o.sat N L _).2.1

theorem integral_model_height_relation : CoreFoundations → GeneralTypeYieldsSections → PrimeIffPrimeToDegree → ApproachBaseChangeIff → ApproachHeightBound → ProjectionHeightModel → IntegralModelWitnesses → UniformlyBounded2 FiltrationYieldsApproach → IntegralModelHeightRelation := by
  rintro o ⟨cm, pm, hm⟩ ir hHeightOffdiag ⟨E, pE, ch, twistedBlock, hh⟩ ⟨finalCost, pb, hb⟩ ⟨r1, ce, hCeComputable, r2⟩ hUniformApproach
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.addClosure _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := hUniformApproach (fun σ k => E (σ + k + k))
    (pE.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) Primrec.snd).to_comp)
  obtain ⟨g, hgVal, hgBound, hgRest⟩ := o.valuationInput ch twistedBlock
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, hCeComputable.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => finalCost (s₂ σ) * (g (s₂ σ) + 1), ((o.addClosure _ _).2 (pb.comp p2) (ad (hgVal.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 hKSpec gt go
  have nN := ((o.additionLawsExistIff N n K _).2 ((o.additionLawsExistIff N n K _).1 d 0 0 hKSpec).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, hRest⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have hR1 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [rangeWithZero, Set.image_insert_eq, map_zero, ← Set.range_comp] at hR1
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have hSat := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 hKSpec
  rw [SizeBound2.saturation_map_saturation_eq o] at hSat
  have pr : (hom_isSaturated (gen (quarterMin φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := hKSpec.integral ℂ φ
    rwa [← SizeBound2.saturation_map_saturation_eq o, ← show P = hom_isSaturated _ from Ideal.ext b]
  have ga : HasSeparatingSections n d (cm σ) e (quarterMin φ G) := by
    obtain ⟨extField, R, _, _, x, g1, g2, hGtSpec, hGtRest⟩ := gt
    obtain ⟨⟨R', _, _, j, hSpec⟩, up⟩ := (o.areaExport N d K R _ G x extField.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j hGtSpec hSpec
    obtain ⟨z, hz⟩ := SizeBound2.exists_fin_transcendenceBasis (hSpec.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.latticeInput ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.areaExport N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) hSat (b.2 hGtRest) e fun l => ?_
    obtain ⟨q, -, u⟩ := hR1.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, hkBound, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), quarterMin φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.isSmooth_iff_imported N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga hR1
  obtain ⟨τ, rfl, hTau⟩ := (hHeightOffdiag _ K ℂ φ _ k p y τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := hh (s₁ σ + k + k) k _ p M K y τ (by omega) M0 hTau hRest
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine SizeBound2.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((hgRest (s₁ σ + k + k)).trans (hgBound (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))

end ProjectiveVarieties2.C
