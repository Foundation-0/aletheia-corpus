/- Reading edition
Constructs abelian varieties with projective coordinates from theta-type parametrizations,
both over ℂ and over algebraically closed fields, and checks that conjugated period data
gives a full lattice.
-/

import P.AdditionalResults.L.LocalProjectiveSubtractionCoordinates
import P.AdditionalResults.R.ReducedSchemeMorphismGluing
import P.AdditionalResults.G.GaloisDescentOfProjectiveModels
import P.AdditionalResults.P.ProjectiveTorusTorsionDensity
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.T.ThetaLevelStructuresUnderConjugation
import P.AdditionalResults.H.HolomorphicSurjectionFromEtaleChart
import P.AdditionalResults.T.TorsionDescentBySpecialization

namespace Jacobian2.J

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : ComplexSubfield}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open CategoryTheory AlgebraicGeometry Limits Hypotheses MonoidalCategory CartesianMonoidalCategory MonObj in
theorem exists_abelian_variety_of_theta_coords {F k G J : Type} [Field F] [Field k] [IsAlgClosed k] [CharZero k] (i : F →+* k)
    (hi : ∀ z : k, IsAlgebraic i.fieldRange z) [Finite J] [AddCommGroup G] {x : G → J → k}
    (h : HasPermutationExpansion x) (ρ : AbelianVarietyArithmetic.Invariant2 (Set.range i) → G →+ G)
    (hρ : ∀ g a, ∃ c : k, (fun j => g.1 (x a j)) = c • x (ρ g a)) (law : Sub (RingHom.id k) x) :
    ∃ (A : AbelianVariety3 F) (c : ProjectiveCoordCover A.X J) (Θ : Hypotheses.CoordinateFamily A i ≃+ G), ∀ P, c.FieldInequalityAt P.schemeHom (x (Θ P)) := by
  let _ := i.toAlgebra
  have : CharZero F := i.charZero
  have : Algebra.IsAlgebraic F k := ⟨fun z => (hi z).ringHom_of_comp_eq
    i.rangeRestrictFieldEquiv.symm (RingHom.id k) (RingEquiv.injective _) (RingHom.ext fun y =>
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply y))⟩
  have : IsAlgClosure F k := ⟨inferInstance, this⟩
  have : IsGalois F k := IsAlgClosure.isGalois F k
  let f : (k ≃ₐ[F] k) → AbelianVarietyArithmetic.Invariant2 (Set.range i) := fun g => ⟨g.toRingEquiv, by
    rintro _ ⟨y, rfl⟩
    exact g.commutes y⟩
  have hGalAction : ∀ g a, ∃ u : k, u ≠ 0 ∧ (fun j => g.1 (x a j)) = u • x (ρ g a) :=
    fun g a => (hρ g a).imp fun u hu => ⟨fun z => h.ne a (funext fun j => by
      simpa [z] using congrFun hu j), hu⟩
  have hRhoInv : ∀ (g : k ≃ₐ[F] k) a, ρ (f g) (ρ (f g.symm) a) = a := fun g a => by
    obtain ⟨u, -, hu⟩ := hGalAction (f g.symm) a
    obtain ⟨v, -, hVSpec⟩ := hGalAction (f g) (ρ (f g.symm) a)
    refine (h.inj _ _ (g u * v) (funext fun j => ?_)).symm
    have := congrArg g (congrFun hu j)
    rw [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [mul_smul, ← hVSpec]
    exact (g.apply_symm_apply _).symm.trans this
  have hGalInv : ∀ (g : k ≃ₐ[F] k) a, ∃ u : k, u ≠ 0 ∧ (fun j => g (x (ρ (f g.symm) a) j)) = u • x a :=
    fun g a => by
      have := hGalAction (f g) (ρ (f g.symm) a)
      rwa [hRhoInv] at this
  obtain ⟨X, _, _, c, θ, h₁, -⟩ := exists_proper_integral_projective_model (k := F) h fun g a => ⟨_, hρ (f g) a⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := integral_finite_type_product X X
  obtain ⟨_, _⟩ := integral_finite_type_product (X ⊗ X) X
  have hLaw : ∀ (T : Over (Spec (.of F))) [LocallyOfFiniteType T.hom],
      HitsLocallyClosed ((·.left) '' (Set.univ : Set (spec i ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact alg_closed_points_very_dense _ T
  have hSymLaw := descend_projective_laws (k := F) law fun g a => ⟨(ρ (f g.symm) a.1, ρ (f g.symm) a.2), fun j => by
    fin_cases j
    · exact hGalInv g a.1
    · exact hGalInv g a.2, by
    simpa only [← map_sub] using (hGalInv g (a.1 - a.2)).imp fun _ h => h.2⟩
  obtain ⟨s, hs⟩ := exists_hom_of_points c (hLaw (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (exists_local_subtraction_sections h₁ ![fst X X, snd X X] hSymLaw P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝟙_ (Over (Spec (.of F))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne 0)
    choose y hy using fun l => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
      (x 0 l / x 0 j)).2 fun g => by
        obtain ⟨u, u0, hu⟩ := hGalAction (f g) 0
        rw [map_div₀]
        rw [map_zero] at hu
        exact (congrArg₂ (· / ·) (congrFun hu l) (congrFun hu j)).trans (mul_div_mul_left _ _ u0))
    have a := h₁ (θ.symm 0)
    rw [Equiv.apply_symm_apply] at a
    obtain ⟨Q, -, hQ⟩ := ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (RingHom.id F) (algebraMap F k) (P := θ.symm 0)
      (x := y) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
        simp [hy, div_eq_inv_mul, Units.smul_def]⟩)
    have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
    refine ⟨Over.homMk Q.left w, ?_⟩
    rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
      Equiv.apply_symm_apply]
  obtain ⟨grp, hg⟩ := exists_group_object_of_subtraction θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => ext4 (hLaw X) fun P _ => e P) fun f g e => ext4 (hLaw _) fun P _ => e P
  exact ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨Additive.toMul.trans θ, hg⟩, h₁⟩

open MvPolynomial in
theorem exists_abelian_variety_of_torus_param {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype J] {Λ : AddSubgroup E} {X : E → J → ℂ} (h : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ X) :
    ∃ (A : AbelianVariety3 ℂ) (c : ProjectiveCoordCover A.X J) (u : E →+ Hypotheses.CoordinateFamily A (RingHom.id ℂ)), Function.Surjective u ∧
      u.ker = Λ ∧ ∀ z, c.FieldInequalityAt (u z).schemeHom (X z) := by
  have o : ∀ z : E, ∃ c : ℂ, c ≠ 0 ∧ X z = c • X (z : E ⧸ Λ).out := fun z =>
    ((h.inj _ _).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm)).imp
      fun c e => ⟨fun k => h.ne z (by simp [e, k]), e⟩
  have v : ∀ p : MvPolynomial J ℂ, (∀ (a : E ⧸ Λ) (c : ℂ), eval (c • X a.out) p = 0) →
      ∀ z (c : ℂ), eval (c • X z) p = 0 := fun p k z c => by
    obtain ⟨d, -, e⟩ := o z
    rw [e, smul_smul, k]
  obtain ⟨A, c, Θ, k⟩ := exists_abelian_variety_of_theta_coords (G := E ⧸ Λ) (x := fun a => X a.out) (RingHom.id ℂ)
    (fun z => isAlgebraic_algebraMap (⟨z, z, rfl⟩ : (RingHom.id ℂ).fieldRange))
    ⟨fun _ => h.ne _, fun a b c e => by
      rw [← a.out_eq', ← b.out_eq']
      exact QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨c, e⟩), fun y hy H => by
      obtain ⟨z, c, e⟩ := h.closure_subset2 hy fun p d hp k => H p fun a c =>
        (eval2_smul_of_homogeneous hp (RingHom.id ℂ) c _).trans (by rw [k, mul_zero])
      obtain ⟨d, -, e'⟩ := o z
      exact ⟨z, c * d, by rw [e, mul_smul, ← e']⟩, fun p q H => by
      by_contra! k
      obtain ⟨⟨a, c, hCoordEq26⟩, b, d, hRemaining2⟩ := k
      obtain ⟨z, -, c, -, -, e⟩ := h.exists_torsion_mul_eval_ne_zero ⟨_, c, hCoordEq26⟩ ⟨_, d, hRemaining2⟩
      exact e (v _ H z c)⟩ (fun _ => AddMonoidHom.id _)
    (fun g a => ⟨1, funext fun j => (g.2 _ ⟨_, rfl⟩).trans (one_mul _).symm⟩) fun a₀ => by
      obtain ⟨p, d, p1, p2, hAddLaw⟩ := h.hasMultihomogeneousRepresentation_comp_linear (J := Fin 2) (.proj 0 - .proj 1)
        (fun z k => sub_mem (k 0) (k 1)) fun j => (![a₀.1, a₀.2] j).out
      refine ⟨p, d, p1, p2, fun a => ?_⟩
      obtain ⟨c, e⟩ := hAddLaw fun j => (![a.1, a.2] j).out
      obtain ⟨c', -, e'⟩ := o (a.1.out - a.2.out)
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at e'
      exact ⟨c * c', e.trans (by rw [mul_smul, ← e']; rfl)⟩
  refine ⟨A, c, Θ.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' Λ),
    Θ.symm.surjective.comp (QuotientAddGroup.mk'_surjective Λ), AddSubgroup.ext fun z =>
      Θ.symm.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff z), fun z => ?_⟩
  obtain ⟨d, d0, e⟩ := o z
  have := k (Θ.symm z)
  rw [Θ.apply_symm_apply] at this
  exact this.smul.2 ⟨Units.mk0 d d0, e⟩

theorem full_lattice_of_period_membership (h : CellAssignment Ω) (k : ∀ a, remaining_condition Ω a ∈ Λ ↔ a ∈ standardLattice2 g) : IsFullLattice2 Λ := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  rw [← hP] at k
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, top_unique ?_⟩
  · refine isOpen_induced_iff.2 ⟨{z | ‖P.symm z‖ < 1}, isOpen_lt (by fun_prop) continuous_const,
      Set.ext fun ⟨z, hz⟩ => ⟨fun e => ?_, fun e => by simp [show z = 0 from congrArg Subtype.val e]⟩⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨l, rfl⟩ := LevelFourTheta.mem_lattice_iff_exists_shift.1 ((k a).1 hz)
    have e' : ‖localShiftPoint l‖ < 1 := by simpa using e
    have z : ∀ n : ℤ, ‖(n : ℝ)‖ < 1 → (n : ℝ) = 0 := fun n c => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at c
      simp [c]
    exact Subtype.ext (P.map_eq_zero_iff.2 (Prod.ext
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e'))
      (funext fun i => z _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e'))))
  · rw [← (((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map P.toLinearEquiv).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i | i, rfl⟩ <;> refine (k _).2 (LevelFourTheta.mem_lattice_iff_exists_shift.2 ?_)
    · exact ⟨(Pi.single i 1, 0), by ext j <;> simp [localShiftPoint, Pi.single_apply]⟩
    · exact ⟨(0, Pi.single i 1), by ext j <;> simp [localShiftPoint, Pi.single_apply]⟩

open CategoryTheory in
theorem exists_conjugate_theta_data2 (h : CellAssignment Ω) (σ : RingAut ℂ) : ∃ Λ G, ConjugateThetaData Ω σ Λ (standardLattice2 g) G := by
  obtain ⟨Λ, k, hLambda⟩ := exists_level_four_parametrization h
  obtain ⟨A, c, u₀, u1, rfl, hRest⟩ := exists_abelian_variety_of_torus_param hLambda
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨n, ⟨C⟩⟩ := Hypotheses.ComplexUniformization.exists_etale_identity_chart A
  obtain ⟨u, hu, hCoordEq26, hRemaining2, hConj⟩ := Hypotheses.ComplexUniformization.exists_holomorphic_lattice_cover C (σ : ℂ →+* ℂ)
  let m := Hypotheses.CoordinateFamily.map A (i := RingHom.id ℂ) (σ : ℂ →+* ℂ) rfl
  have m1 : Function.Injective m := Hypotheses.map_injective_of_field A _ rfl
  have hSurj : Function.Surjective m := fun Q =>
    ⟨Hypotheses.CoordinateFamily.map A (σ.symm : ℂ →+* ℂ) (RingHom.ext σ.symm_apply_apply) Q, Hypotheses.CoordinateFamily.ext (by
      change Hypotheses.specMap2 _ ≫ Hypotheses.specMap2 _ ≫ Q.schemeHom = Q.schemeHom
      rw [← CategoryTheory.Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
        ← CommRingCat.ofHom_comp, RingEquiv.comp_symm, CommRingCat.ofHom_id,
        AlgebraicGeometry.Spec.map_id, CategoryTheory.Category.id_comp])⟩
  have km : (m.comp u₀).ker = u₀.ker := AddSubgroup.ext fun z => map_eq_zero_iff m m1
  obtain rfl : n = g := by
    have a := (Hypotheses.TorsionDescent.nsmul_surjective_of_lattice_quotient hu hCoordEq26 hRemaining2 two_ne_zero).2
    have b := (Hypotheses.TorsionDescent.nsmul_surjective_of_lattice_quotient (u := m.comp u₀) (hSurj.comp u1) (km ▸ (full_lattice_of_period_membership h k).1)
      (km ▸ (full_lattice_of_period_membership h k).2) two_ne_zero).2
    have := Nat.pow_right_injective le_rfl (a.symm.trans b)
    simpa using this
  let ψ := (m.comp u₀).comp (P : V (Fin n) →+ Fin n → ℂ)
  refine ⟨u.ker, (u.comp (.fst _ _)).eqLocus (ψ.comp (.snd _ _)), h, ⟨hCoordEq26, hRemaining2⟩,
    ⟨le_rfl, 1, one_ne_zero, fun l hl => by rwa [one_smul]⟩,
    fun z => (((hSurj.comp u1).comp P.surjective) (u z)).imp fun _ => Eq.symm, fun a => hu (ψ a),
    fun z => ?_, fun a => ?_, fun x => ?_⟩
  · exact ⟨fun e => Eq.trans e ψ.map_zero, fun e => Eq.trans e ψ.map_zero.symm⟩
  · rw [← k, ← km, ← hP]
    exact ⟨fun e => Eq.trans (Eq.symm e) u.map_zero, fun e => u.map_zero.trans (Eq.symm e)⟩
  obtain ⟨y, j, hj, -⟩ := c.exists_coords_of_local_ring (u x).schemeHom
  refine ⟨fun z b => Hypotheses.ev (u z).schemeHom (c.U j) (c.t j b), ?_⟩
  filter_upwards [(hConj x _ (c.t j j) hj).1] with z hz
  refine ⟨differentiableAt_pi.2 fun b => (hConj z _ (c.t j b) hz).2, fun a e => ?_⟩
  have e' : (u z).schemeHom = Hypotheses.specMap2 (σ : ℂ →+* ℂ) ≫ (u₀ (P a)).schemeHom := congrArg Hypotheses.CoordinateFamily.schemeHom e
  have := (e' ▸ (hRest (P a)).map c (σ : ℂ →+* ℂ)).chart2 c j
  rw [h.shifted_eq_exp_smul, ← hP]
  generalize ex _ = t
  refine ⟨σ t * σ (thetaLevel 4 Ω (P a) j), funext fun b => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (this.2 (this.1.1 hz) b)

end Jacobian2.J
