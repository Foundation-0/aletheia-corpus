/- Reading edition
Evaluate sections in the residue field at a point, characterize basic opens by
invertibility and compare projective coordinates. For a scheme locally of finite type
over a field, points over an algebraically closed extension meet every nonempty open.
-/

import P.AdditionalResults.P.ProjectiveCoversAndDensityDefs

namespace Torsion5

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AbelianVarietyArithmetic Hypotheses
namespace SchemePointEval

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

noncomputable def evalRingHom2 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem ev_eq_eval_hom (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : ev P U s = evalRingHom2 h s := dif_pos h

theorem top_le_preimage_and_ev_spec_map (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (specMap2 w ≫ P) ⁻¹ᵁ U ∧ ∀ s, ev (specMap2 w ≫ P) U s = w (ev P U s) := by
  have h' : ⊤ ≤ (specMap2 w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap2 w x))
  refine ⟨h', fun s => ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (specMap2 w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem rep (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) : specMap2 (evalRingHom2 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem ext (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, ev P U s = ev Q U s) : P = Q := by
  rw [← rep hU h, ← rep hU h', show evalRingHom2 h = evalRingHom2 h' from RingHom.ext fun s => by
    rw [← ev_eq_eval_hom, ← ev_eq_eval_hom, e]]

theorem ev_spec_map_from_spec (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap2 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, ev (specMap2 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap2 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (rep hU h))
  rw [ev_eq_eval_hom h]
  exact congrArg (fun f => f.hom s) this

theorem preimage_basic_open_iff_is_unit (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (ev P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end SchemePointEval

open SchemePointEval
variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : ProjectiveCoordCover X ι)

theorem ProjectiveCoordCover.exists_coords_of_local_ring {R : Type} [CommRing R] [IsLocalRing R] (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.FieldInequalityAt P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ev_eq_eval_hom h, map_one]
  exact ⟨fun i => ev P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem ProjectiveCoordCover.FieldInequalityAt.chart2 {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι → R}
    (h : c.FieldInequalityAt P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * ev P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← preimage_basic_open_iff_is_unit h1, ← c.inf, Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem ProjectiveCoordCover.FieldInequalityAt.smul {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x y : ι → R}
    (h : c.FieldInequalityAt P x) : c.FieldInequalityAt P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨hChartIffUnit, hCoordFormula⟩ := h.chart2 c j
    obtain ⟨a, ha⟩ := hChartIffUnit.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, hCoordFormula ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem ProjectiveCoordCover.FieldInequalityAt.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.FieldInequalityAt P x) :
    c.FieldInequalityAt (specMap2 ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨hCoordEq26, hRemaining2⟩ := top_le_preimage_and_ev_spec_map h1 ψ
  exact ⟨j, hCoordEq26, h2.map ψ, fun i => by rw [hRemaining2, ← map_mul, ← h3]⟩

theorem ProjectiveCoordCover.FieldInequalityAt.ext {R : Type} [CommRing R] {e : K →+* R} {P Q : spec e ⟶ X} {x : ι → R}
    (h : c.FieldInequalityAt P.left x) (k : c.FieldInequalityAt Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨hCoordEq26, hRemaining2⟩ := k.chart2 c j
  refine Over.OverMorphism.ext (SchemePointEval.ext (c.isAffineOpen_chart j) h1 (hCoordEq26.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (hCoordEq26.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (hRemaining2 h2 i)))

theorem ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective {F Ω : Type} [Field F] [Field Ω] (e : K →+* F) (ψ : F →+* Ω)
    {P : spec (ψ.comp e) ⟶ X} {x : ι → F} (h : c.FieldInequalityAt P.left fun i => ψ (x i)) :
    ∃ Q : spec e ⟶ X, c.FieldInequalityAt Q.left x ∧ specMap2 ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = evalRingHom2 h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← ev_eq_eval_hom, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨hCoordEq26, hRemaining2⟩ := ev_spec_map_from_spec (c.isAffineOpen_chart j) φ
  have e2 : specMap2 ψ ≫ specMap2 φ ≫ (c.isAffineOpen_chart j).fromSpec = P.left := by
    rw [← rep (c.isAffineOpen_chart j) h1, show evalRingHom2 h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (specMap2 φ ≫ (c.isAffineOpen_chart j).fromSpec) ?_, ⟨j, hCoordEq26, ?_, fun i => ψ.injective ?_⟩, e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((specMap2 φ ≫ (c.isAffineOpen_chart j).fromSpec) ≫ X.hom)
    have hSpecMap : Spec.map (g ≫ CommRingCat.ofHom ψ) = specMap2 (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have hGEq : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective hSpecMap)))
    exact hg.symm.trans (congrArg Spec.map hGEq)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, ev_eq_eval_hom h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (hRemaining2 _).symm

theorem alg_closed_points_very_dense {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω) (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : HitsLocallyClosed (Set.range fun P : spec e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (specMap2 l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (specMap2 l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end Torsion5
