/- Reading edition
Constructs an abelian variety and compatible uniformization from a standard certificate
satisfying vanishing conditions, with the prescribed complex embedding of a primitive
root.
-/

import P.Periods.P.ProjectiveCoordinatesAndTorsionIndices
import P.Periods.C.ComputableThetaTableRealizability
import P.Periods.G.GaloisCompatiblePeriodRepresentations
import P.Periods.T.ThetaSpanningProof

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix AbelianVarietyGalois

open CategoryTheory in
private theorem exists_galois_action_on_points {K : ComplexSubfield} (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) :
    ∃ φ : AbelianVarietyGalois.Invariant2 (e '' K) →* Module.End ℤ (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))),
      ∀ σ P, (φ σ P).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ P.schemeHom :=
  ⟨{ toFun σ := (CoordinateFamily.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (A := diagonalEqualizer.stepFiber.model5 A) (by
       change Hypotheses.specMap2 (RingHom.id ℂ) ≫ P.schemeHom = _
       simp [Hypotheses.specMap2]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (A := diagonalEqualizer.stepFiber.model5 A) (by
       change Hypotheses.specMap2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeHom =
         Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 (τ.1 : ℂ →+* ℂ) ≫ P.schemeHom
       simp [Hypotheses.specMap2]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem exists_abelianVariety_of_galois_stable_theta (K : ComplexSubfield) [NumberField K] {e : AlgNumbers →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : Torsion5.ThetaCoordinateProperties e Λ f) (bounded_images_form_sublattice : ∀ σ : AbelianVarietyGalois.Invariant2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AbelianVariety3 K) (F : UniformizationData A e g) (c : importedCharts A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, LatticeDescription e y (f z) → ∃ P, CoordinateFamily.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : GeometricPoint2 A) y z, CoordinateFamily.map A e rfl P = F.exp (T z) → (c.IsChartCoordinates P.schemeHom y ↔ LatticeDescription e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).schemeHom = specMap2 σ ≫ (F.exp (T z)).schemeHom →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelian_variety_uniformization K fun σ hσ => by
    let τ : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_quotient_hom tor (bounded_images_form_sublattice τ).2 (fun w => ?_) (bounded_images_form_sublattice τ).1
    obtain ⟨z, a, q⟩ := (bounded_images_form_sublattice τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (Torsion5.aut_scale_ne_zero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.exists_geometric_point_iff_algebraic_coords z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (Torsion5.ProjectiveCoordCover.FieldInequalityAt.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (algebraMap K AlgNumbers) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := Torsion5.map_injective_of_injective2 B e ((Hypotheses.CoordinateFamily.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := Torsion5.ProjectiveCoordCover.FieldInequalityAt.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.FieldInequalityAt (u z').schemeHom _ from (congrArg (c.FieldInequalityAt · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem ThetaCertificate.IsValidCertificate2.exists_embedded_cover_of_isStandard {K : ComplexSubfield} [NumberField K] {g k m n q R : ℕ} {c : ThetaCertificate g k m} {ζ : AlgNumbers}
    (v : c.IsValidCertificate2 K n) (hCertificate2 : c.TableCompatibility2 ζ q R) {e : AlgNumbers →+* ℂ} (he : e ζ = ex (1 / (certificateDenominator g k : ℂ) ^ 2)) :
    ∃ (A : AbelianVariety3 K) (F : UniformizationData A e g) (Y : ThetaEmbeddedCover g q m _ _),
      c.PresentsVariety A ∧ F.IsAdapted5 Y ∧ Y.RealizesCertificateValues e c := by
  have k₀ := v.ne_zero
  have M₀ : certificateDenominator g k ≠ 0 := by
    unfold certificateDenominator relationDegree2
    positivity
  obtain ⟨Ω, κ, hPeriod, hPeriodMod, table⟩ := hCertificate2.table.exists_period_matrix_of_lattice M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * certificateDenominator g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : scaledShiftPoint (certificateDenominator g k) (up (0 : LayeredIndex (Fin g) (16 * k * certificateDenominator g k))) = 0 :=
    (congrArg _ latticePoint_zero).trans (smul_zero _)
  have hy (b) : PeriodLatticeRealization.thetaNullValue 8 Ω b = κ * e (c.thetaNullValue b) := by
    obtain ⟨b', q⟩ := exists_rescaled_characteristic (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_const_eq_translate hPeriod, translateWitt, sym_zero_right, zero_add, torsionPoint_eq_inv_smul b', q,
      show localShiftPoint ((2 * k) • up b) = (2 * k) • localShiftPoint (up b) from map_nsmul (latticeHom g) _ _, PeriodLatticeRealization.thetaNullValue, torsionPoint_eq_inv_smul]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := periodRepresentationOfLattice hPeriod k₀ (L := c.classLattice) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.exists_theta_basis hPeriodMod M₀ (dvd_mul_right _ _) (fun b => by
    rw [show PeriodLatticeRealization.thetaNullValue 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ hPeriodMod]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.hSpan35.trans (by
      simp only [c.class_iff_mem_scaled_lattice k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have cone := @h.span_relations_iff _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := hPeriod.exists_differential_equiv_rat
  have hOrigin : LatticeDescription e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : AbelianVarietyGalois.Invariant2 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, exists_geometric_point_iff_algebraic_coords, coord, conj⟩ := exists_abelianVariety_of_galois_stable_theta K tor
    fun σ => ⟨hOrigin.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.hLattice10.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.hLattice10.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have hJSurj : Function.Surjective j := F.uniformization2.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans hCertificate2.dvd
  have exponent (l) : j (q • localShiftPoint l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := reduce2 (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : LayeredIndex (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, hCertificate2.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (latticeHom g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := ThetaCoverData.ofTrivialAction hPeriod (left_ne_zero_of_mul (hr ▸ k₀)) j hJSurj (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.IsThetaForm2 G ↔ X.IsThetaForm2 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := exists_galois_action_on_points A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).galois_one σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.hSpan35)
      (lattice_theta_spanning _ _ _ _ X _ (theta.1 (ThetaCoverData.is_lattice_theta_translate_value b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 hOrigin, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg CoordinateFamily.schemeHom q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (remaining_condition Ω a) = _ from hb, show f (remaining_condition Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have equations3 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.equations3, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := hJSurj (CoordinateFamily.map A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (equations3 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (equations3 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : LatticeDescription e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (exists_geometric_point_iff_algebraic_coords _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end PeriodLatticeRealization
