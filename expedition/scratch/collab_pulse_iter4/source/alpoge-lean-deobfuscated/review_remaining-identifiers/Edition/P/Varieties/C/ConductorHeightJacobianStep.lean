/- Reading edition
Combines the general position bound with integral
models and height estimates for the projection
to bound height in terms of the conductor.
-/

import P.Varieties.F.FinitenessReductionRoadmap
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B ProjectiveVarieties2.C ProjectiveVarieties2.K.GeneralPosition2

namespace ProjectiveVarieties2.L

theorem conductor_height_bound_of_inputs : CoreFoundations → GeneralTypeYieldsSections → PrimeIffPrimeToDegree → JacobianParameterHeightBound → projectionHeightBound → IntegralModelWitnesses → UniformlyBounded2 GeneralPositionStatement → conductorHeightBound2 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, hChProp, hh⟩ ⟨hBase, pb, hb⟩ ⟨r1, ce, hCeComputable, r2⟩ hFix
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.addClosure _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := hFix (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, hCeComputable.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => hBase (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (hChProp.comp p2), ?_⟩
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
  obtain ⟨τ, rfl, hTransfer⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact SizeBound2.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 hTransfer hRest))

end ProjectiveVarieties2.L
