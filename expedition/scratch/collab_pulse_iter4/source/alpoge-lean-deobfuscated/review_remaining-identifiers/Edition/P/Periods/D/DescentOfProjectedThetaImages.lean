/- Reading edition
Constructs a lower-dimensional abelian variety whose geometric points map onto all
algebraic points in a Galois-stable projected theta image under the stated lattice
hypotheses.
-/

import P.Periods.T.ThetaUniformizationAndProjectiveFibres
import P.Periods.A.AbelianSubvarietiesAndDenseMultiples
import P.Periods.T.ThetaVanishingSubgroupIndexBound
import P.Periods.A.AbelianVarietyFromThetaCoordinates
import P.Periods.A.AbelianVarietyIsomorphismFromCharts

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyGalois CategoryTheory
open private exists_morphism_matching_evaluations from P.Periods.A.AbelianVarietyIsomorphismFromCharts

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k N m : ℕ}

section
variable {c δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

open Matrix in
private theorem IsIntegralSymplecticEmbedding.injective5 (h : IsIntegralSymplecticEmbedding Ω Ω' T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun a e => ?_
  have e' := h.form a (-a.2, a.1)
  rw [e] at e'
  simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
  have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

private theorem ThetaUniformization3.exists_forms_of_symplectic_embedding {σ : K →+* ℂ} (X : ThetaUniformization3 A σ g k N m) (N₀ : N ≠ 0)
    (hN : Even N) (h : IsIntegralSymplecticEmbedding X.Ω Ω' T) (δ₀ : δ ≠ 0) (exponent : ∀ l, δ • localShiftPoint l ∈ latticePreimage T) :
    ∃ f Λ, IsProjectiveLatticeEmbedding f Λ ∧ (∀ a, remaining_condition Ω' a ∈ Λ ↔ X.uniformizationHom (T a) = 0) ∧
      ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · (T a)) = κ • f (remaining_condition Ω' a) := by
  obtain ⟨f, Λ, E, mem, value⟩ := X.exists_transported_theta_immersion N₀ hN
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  obtain ⟨Q, hQ⟩ := h.siegelProof.exists_differential_equiv_rat
  obtain ⟨M, hM⟩ := h.linear
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := M.mulVecLin.toContinuousLinearMap
  have hB (a) : B (remaining_condition Ω' a) = remaining_condition X.Ω (T a) := (hM a).symm
  have mem' (a) : B (remaining_condition Ω' a) ∈ Λ ↔ X.uniformizationHom (T a) = 0 := hB a ▸ mem _
  refine ⟨f ∘ B, Λ.comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ q => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (k * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem',
    fun a => by simpa only [Function.comp_apply, hB] using value (T a)⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at q
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.hNondegenerate16 _ _ _ q
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, map_eq_zero_iff _ h.injective5] at e
    rw [e, map_zero]
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < k * δ := by have := X.ne_zero; positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((k : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((k : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      refine mul_le_of_le_one_right p.le (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le
    · obtain ⟨l, hl⟩ := mem_latticePreimage.1 (exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      have e : a - (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)) =
          localShiftPoint (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋) := by ext <;> simp [localShiftPoint]
      rw [← map_sub, ← smul_sub, e, hQ]
      refine (mem' _).2 ?_
      rw [mul_smul, map_smul, Nat.cast_smul_eq_nsmul ℝ δ, hl, X.uniformization_k_smul_int_eq_zero]

end

private theorem ThetaUniformization3.exists_point_of_matchesClassValue (X : ThetaUniformization3 A (e.comp (algebraMap K AlgNumbers)) g k N m) {y : Fin m → AlgNumbers} {x}
    (h : LatticeDescription e y (X.form · x)) : ∃ P : GeometricPoint2 A, X.toChartAtlas.IsChartCoordinates P.schemeHom y := by
  obtain ⟨u, u₀, q⟩ := h
  let c := X.toChartAtlas
  let d : Torsion5.ProjectiveCoordCover A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  exact (Torsion5.ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective d (algebraMap K AlgNumbers) e (P := (X.uniformizationHom x).hom) ((Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul d (X.unitFactor2 x)).2
    ⟨Units.mk0 u⁻¹ (inv_ne_zero u₀), (eq_inv_smul_iff₀ u₀).2 q.symm⟩)).imp fun _ => And.left

theorem ThetaUniformization3.exists_lower_dim_of_stable_projection [NumberField K] (X : ThetaUniformization3 A (e.comp (algebraMap K AlgNumbers)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {p : V (Fin g) →ₗ[ℝ] V (Fin g)} {δ : ℕ} (hp : IsSymplecticProjection X.Ω p) (ne : p ≠ LinearMap.id)
    (δ₀ : δ ≠ 0) (hLattice10 : ∀ l, ∃ l', δ • p (localShiftPoint l) = localShiftPoint l')
    (bounded_images_form_sublattice : ∀ (τ : RingAut ℂ) h x, ∃ x', CoordinateFamily.map A (τ : ℂ →+* ℂ) h (X.uniformizationHom (p x)) = X.uniformizationHom (p x')) :
    ∃ (B : AbelianVariety3 K) (φ : GeometricPoint2 B →+ GeometricPoint2 A), IsGeometricEmbedding φ ∧ dim B < g ∧
      ∀ (Q : GeometricPoint2 A) x, CoordinateFamily.map A e rfl Q = X.uniformizationHom (p x) → Q ∈ φ.range := by
  obtain ⟨c, le, Ω', T, hT, range⟩ := hp.exists_subvariety_of_projection X.siegelProof δ₀ hLattice10
  have lt : c < g := le.lt_of_ne fun q => by
    subst q
    refine ne (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range p := range ▸ LinearMap.injective_iff_surjective.1 hT.injective5 x
    exact hp.idempotent y
  obtain ⟨f, Λ, embeds, mem, value⟩ := X.exists_forms_of_symplectic_embedding N₀ hN hT δ₀ (hT.scaled_lattice_mem_and_dual_preimage hp δ₀ hLattice10 range).1
  obtain ⟨W, hW⟩ := hT.siegelProof.exists_differential_equiv_rat
  rw [← hW] at mem value
  have rep {y : Fin m → AlgNumbers} (a) : LatticeDescription e y (X.form · (T a)) ↔ LatticeDescription e y (f (W a)) := by
    obtain ⟨κ, hKappaNe6, q⟩ := value a
    exact ⟨fun ⟨u, u₀, r⟩ => ⟨κ⁻¹ * u, by positivity, by rw [mul_smul, ← r, q, inv_smul_smul₀ hKappaNe6]⟩,
      fun ⟨u, u₀, r⟩ => ⟨κ * u, by positivity, by rw [mul_smul, ← r, q]⟩⟩
  have point (P : GeometricPoint2 A) (a) (h : CoordinateFamily.map A e rfl P = X.uniformizationHom (T a)) : ∃ y, LatticeDescription e y (f (W a)) :=
    (X.exists_chart_coordinates P).imp fun y k => (rep a).1 ((X.map_eq_uniformization_iff_matches e rfl k _).1 h)
  have conj {τ : RingAut ℂ} {h} {a a'} (q : CoordinateFamily.map A (τ : ℂ →+* ℂ) h (X.uniformizationHom (T a)) = X.uniformizationHom (T a')) :
      ∃ t : ℂ, τ ∘ f (W a) = t • f (W a') := by
    obtain ⟨u, u₀, r⟩ := (X.map_eq_uniformization_iff_matches _ h (P := X.uniformizationHom (T a)) (X.unitFactor2 (T a)) _).1 q
    obtain ⟨κ, hKappaNe6, s⟩ := value a
    obtain ⟨κ', -, s'⟩ := value a'
    have := (map_ne_zero τ).2 hKappaNe6
    refine ⟨κ' / (u * τ κ), funext fun i => ?_⟩
    have := congrFun (s'.symm.trans (r.trans (congrArg (u • τ ∘ ·) s))) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul] at this ⊢
    rw [div_mul_eq_mul_div, this]
    field_simp
  obtain ⟨B, F, ch, S, ker, hKerSpec, coord, -⟩ := galois_action_criterion K (e := e) embeds (fun n z n₀ q => by
      obtain ⟨a, rfl⟩ := W.surjective z
      rw [← map_nsmul, mem, map_nsmul, map_nsmul] at q
      obtain ⟨P, hP⟩ := Hypotheses.exists_geometric_torsion_lift (A := diagonalEqualizer.stepFiber.model5 A) (Hypotheses.torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl n₀ q
      exact point P a hP) fun σ => by
    have h : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgNumbers)) = e.comp (algebraMap K AlgNumbers) :=
      RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩
    refine ⟨map_zero W ▸ conj (h := h) (by simp only [map_zero]), fun z => ?_⟩
    obtain ⟨a, rfl⟩ := W.surjective z
    obtain ⟨x, hx⟩ : T a ∈ LinearMap.range p := range ▸ ⟨a, rfl⟩
    obtain ⟨x', q⟩ := bounded_images_form_sublattice σ.1 h x
    obtain ⟨a', ha'⟩ : p x' ∈ LinearMap.range T := range ▸ ⟨x', rfl⟩
    exact ⟨W a', conj (hx ▸ ha' ▸ q)⟩
  have inj (C : AbelianVariety3 K) : Function.Injective (CoordinateFamily.map C (i := algebraMap K AlgNumbers) e rfl) :=
    Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 C) e rfl
  have param (R : GeometricPoint2 B) : ∃ a, CoordinateFamily.map B e rfl R = F.exp (S (W a)) :=
    ((F.uniformization2.surj.comp (S.surjective.comp W.surjective)) _).imp fun _ => Eq.symm
  obtain ⟨u, hu⟩ := exists_morphism_matching_evaluations ch X.toChartAtlas fun y R k => (param R).elim fun a ha =>
    X.exists_point_of_matchesClassValue ((rep a).2 ((coord R y _ ha).1 k))
  let φ (R : GeometricPoint2 B) : GeometricPoint2 A := Additive.ofMul (R.hom ≫ u)
  have key {R : GeometricPoint2 B} {a} (h : CoordinateFamily.map B e rfl R = F.exp (S (W a))) : CoordinateFamily.map A e rfl (φ R) = X.uniformizationHom (T a) := by
    obtain ⟨y, k⟩ : ∃ y, ch.IsChartCoordinates R.schemeHom y :=
      Torsion5.ProjectiveCoordCover.exists_coords_of_local_ring ⟨ch.1, ch.2, ch.3, ch.4, ch.5, ch.6, ch.7, ch.8⟩ R.schemeHom
    have r := (rep a).2 ((coord R y _ h).1 k)
    obtain ⟨P, k'⟩ := X.exists_point_of_matchesClassValue r
    rw [show φ R = P from hu y R P k k']
    exact (X.map_eq_uniformization_iff_matches e rfl k' _).2 r
  refine ⟨B, .mk' φ fun R R' => inj A ?_, ⟨(injective_iff_map_eq_zero _).2 fun R q => inj B ?_, u, fun _ => rfl⟩,
    F.dim_eq ▸ lt, fun P x h => ?_⟩
  · obtain ⟨a, ha⟩ := param R
    obtain ⟨a', ha'⟩ := param R'
    rw [map_add, key ha, key ha', key (a := a + a') (by simp only [map_add, ha, ha']), map_add, map_add]
  · obtain ⟨a, ha⟩ := param R
    rw [ha, map_zero, ker, mem, ← key ha]
    exact (congrArg _ q).trans (map_zero _)
  · obtain ⟨a, ha⟩ : p x ∈ LinearMap.range T := range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := point P a (ha ▸ h)
    obtain ⟨R, hR⟩ := hKerSpec y _ hy
    exact ⟨R, inj A ((key hR).trans (ha ▸ h.symm))⟩

end PeriodLatticeRealization
