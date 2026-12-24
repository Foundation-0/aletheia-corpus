/- Reading edition
Uses specialization of finitely generated subalgebras to descend division points and
transfer torsion counts from complex uniformizations to algebraically closed extensions.
-/

import P.AdditionalResults.S.SpectrumCompositionAndPointStructure
import P.AdditionalResults.G.GeometricMultiplicationAndTorsion
import P.AdditionalResults.P.PointBaseChangeAndTorsionLifting

namespace Hypotheses

open CategoryTheory AlgebraicGeometry NumberField AbelianVarietyArithmetic
namespace TorsionDescent

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem exists_alg_hom_of_fg {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem exists_alg_hom_ne_zero_of_fg {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := exists_alg_hom_of_fg (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have hCoordEq26 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← hCoordEq26, map_mul]
  exact mul_eq_zero_of_left e _

theorem mem_base_of_finite_eval_range {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := exists_alg_hom_ne_zero_of_fg h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : ComplexSubfield} {X : AbelianVariety3 K}

theorem map_map_comp2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : CoordinateFamily X i) :
    CoordinateFamily.map X ψ h' (CoordinateFamily.map X φ h P) = CoordinateFamily.map X χ h'' P := by
  apply CoordinateFamily.ext
  rw [map_point_morphism, map_point_morphism, map_point_morphism, ← Category.assoc, PointMorphisms.specMap_comp, e]

theorem map_id2 {R : Type} [CommRing R] {i : K →+* R} (h) (P : CoordinateFamily X i) :
    CoordinateFamily.map X (RingHom.id R) h P = P := by
  apply CoordinateFamily.ext
  rw [map_point_morphism]
  simp [specMap2]

theorem map_injective_of_injective2 {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (CoordinateFamily.map X φ h) := by
  intro P Q e
  have : IsDominant (specMap2 φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact CoordinateFamily.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((PointMorphisms.point_comp_structure_map P).trans (PointMorphisms.point_comp_structure_map Q).symm) (specMap2 φ) (congrArg CoordinateFamily.schemeHom e))

variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

noncomputable abbrev baseRingHom (K : ComplexSubfield) (R : Type) [CommRing R] [Algebra AlgNumbers R] : K →+* R :=
  (algebraMap AlgNumbers R).comp (algebraMap K AlgNumbers)

theorem alg_hom_comp_base_map {R S : Type} [CommRing R] [CommRing S] [Algebra AlgNumbers R] [Algebra AlgNumbers S]
    (s : R →ₐ[AlgNumbers] S) : (s : R →+* S).comp (baseRingHom K R) = baseRingHom K S :=
  RingHom.ext fun _ => s.commutes _

theorem patchState (Q : CoordinateFamily X (baseRingHom K Ω)) : ∃ (S : Subalgebra AlgNumbers Ω) (_ : S.FG) (Q' : CoordinateFamily X (baseRingHom K S)),
    CoordinateFamily.map X (S.val : S →+* Ω) (alg_hom_comp_base_map _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[AlgNumbers] AlgNumbers => CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s) Q').Finite →
      ∃ P : GeometricPoint2 X, CoordinateFamily.map X (algebraMap AlgNumbers Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.schemeHom x))
  have hr : Set.range Q.schemeHom ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.schemeHom hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.schemeHom := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (baseRingHom K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact PointMorphisms.point_comp_structure_map Q
  have hab' : ∀ y : K, a (b y) = algebraMap AlgNumbers Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin AlgNumbers (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : CoordinateFamily X i, P.schemeHom = specMap2 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMap2 c ≫ j) ?_), rfl⟩
    change (specMap2 c ≫ j) ≫ X.X.hom = specMap2 i
    rw [Category.assoc, ← hb, ← hc, ← PointMorphisms.specMap_comp]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := baseRingHom K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', CoordinateFamily.ext ?_, fun hf => ?_⟩
  · rw [map_point_morphism, hQ', ← Category.assoc, PointMorphisms.specMap_comp, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[AlgNumbers] AlgNumbers, (CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s) Q').schemeHom =
        specMap2 ((s : S →+* AlgNumbers).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [map_point_morphism, hQ', ← Category.assoc, PointMorphisms.specMap_comp]
    have k : ∀ z, ∃ c, algebraMap AlgNumbers S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine mem_base_of_finite_eval_range ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[AlgNumbers] AlgNumbers => CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s) Q')
        fun s : S →ₐ[AlgNumbers] AlgNumbers => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg CoordinateFamily.schemeHom h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of AlgNumbers => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := exists_alg_hom_of_fg (S := S) ⟨_, rfl⟩
    refine ⟨CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s) Q', CoordinateFamily.ext ?_⟩
    rw [map_point_morphism]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, PointMorphisms.specMap_comp, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap AlgNumbers Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem exists_factor_of_surjective {n : ℕ} {P : GeometricPoint2 X} {Q : CoordinateFamily X (baseRingHom K Ω)}
    (h : n • Q = CoordinateFamily.map X (algebraMap AlgNumbers Ω) rfl P) : ∃ Q₀ : GeometricPoint2 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := patchState Q
  obtain ⟨s⟩ := exists_alg_hom_of_fg hS
  have k : n • Q' = CoordinateFamily.map X (algebraMap AlgNumbers S) rfl P := by
    apply map_injective_of_injective2 (φ := (S.val : S →+* Ω)) Subtype.val_injective (alg_hom_comp_base_map _)
    rw [map_nsmul, e, h, map_map_comp2 _ _ _ _ (χ := algebraMap AlgNumbers Ω) rfl]
  refine ⟨CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s) Q', ?_⟩
  have := congrArg (CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s)) k
  rw [map_nsmul] at this
  exact this.trans ((map_map_comp2 _ (s : S →+* AlgNumbers) _ _ (χ := RingHom.id AlgNumbers) (RingHom.ext s.commutes)
    rfl P).trans (map_id2 _ P))

theorem torsion_card_eq_of_base_change {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := GeometricPoint2 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := GeometricPoint2 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := CoordinateFamily X (baseRingHom K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨CoordinateFamily.map X (algebraMap AlgNumbers Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (map_injective_of_field X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • CoordinateFamily.map X (algebraMap AlgNumbers Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := patchState Q.1
    have k : n • Q' = 0 := by
      apply map_injective_of_injective2 (φ := (S.val : S →+* Ω)) Subtype.val_injective (alg_hom_comp_base_map _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := GeometricPoint2 X) n).ker : Set (GeometricPoint2 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (CoordinateFamily.map X (s : S →+* AlgNumbers) (alg_hom_comp_base_map s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, map_injective_of_field X (algebraMap AlgNumbers Ω) rfl ?_⟩, Subtype.ext hP⟩
    show CoordinateFamily.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem nsmul_surjective_of_lattice_quotient {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end TorsionDescent

theorem geometric_torsion_of_uniformization (h₁ : HasUniformizationCoordinates) (h₂ : ExponentialKernelIsLattice) : GeometricDivisibilityAndTorsion := by
  intro K X n hn
  obtain ⟨e⟩ := nonempty_ringHom_complex
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (TorsionDescent.baseRingHom K ℂ)
  obtain ⟨hCoordEq26, hSecond⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := TorsionDescent.nsmul_surjective_of_lattice_quotient hu.surj hCoordEq26 hSecond hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := CoordinateFamily X (TorsionDescent.baseRingHom K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (TorsionDescent.torsion_card_eq_of_base_change ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (CoordinateFamily.map X (algebraMap AlgNumbers ℂ) rfl P)
    exact TorsionDescent.exists_factor_of_surjective hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := CoordinateFamily X (TorsionDescent.baseRingHom K ℂ)) n).ker)
      (fun P => ⟨CoordinateFamily.map X (algebraMap AlgNumbers ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (map_injective_of_field X _ rfl (congrArg Subtype.val e))
    show n • CoordinateFamily.map X (algebraMap AlgNumbers ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem torsion_card_of_geometric_torsion (h : GeometricDivisibilityAndTorsion) : AlgebraicallyClosedTorsionCard := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* Ω, e.comp (algebraMap K AlgNumbers) = i := by
    let _ := i.toAlgebra
    let e : AlgNumbers →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (TorsionDescent.torsion_card_eq_of_base_change (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end Hypotheses
