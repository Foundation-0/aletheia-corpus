/- Reading edition
Uses a period realization hypothesis to derive an isomorphism from a complex linear
equivalence compatible with kernels and Galois actions, then transports bounded projective
presentations across isomorphisms.
-/

import P.Periods.T.ThetaCoversAndHeightBoundedValues
import P.Periods.P.PolarizedEndomorphismTraceLemmas
import P.Periods.P.PeriodMatricesAndGaloisHomomorphisms
import P.Periods.A.AlgebraicPeriodLatticeRealization

namespace PeriodLatticeRealization

open AbelianVarietyGalois CategoryTheory

variable {K : ComplexSubfield} [NumberField K] {A A' : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ} {ι : Type}

section
open Matrix

omit [NumberField K] in
private theorem UniformizationData.exists_int_matrix_of_kernel_map (F : UniformizationData A e g) (F' : UniformizationData A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : symplecticIndex g => (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

private theorem IsComplexStructure.eq_one_of_mul_eq_self {P : Matrix (Fin g) (symplecticIndex g) ℂ} {j : Matrix (symplecticIndex g) (symplecticIndex g) ℝ} (p : IsComplexStructure P j)
    {c : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i => ((1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
private theorem UniformizationData.is_of_fin_add_order_torsion (F : UniformizationData A e g) (N : ℕ+) (m : symplecticIndex g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (CoordinateFamily.map A e rfl : GeometricPoint2 A →+ _) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem TateIsogenyStatement.isomorphic_of_equivariant_period_equiv (h : TateIsogenyStatement) (F : UniformizationData A e g) (F' : UniformizationData A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : absoluteGaloisGroup K) (P : GeometricPoint2 A) (P' : GeometricPoint2 A') z w, IsOfFinAddOrder P → CoordinateFamily.map A e rfl P = F.exp z →
      CoordinateFamily.map A' e rfl P' = F'.exp (T z) → CoordinateFamily.map A e rfl (s • P) = F.exp w → CoordinateFamily.map A' e rfl (s • P') = F'.exp (T w)) :
    Isomorphic2 A A' := by
  obtain ⟨a, ha⟩ := F.exists_int_matrix_of_kernel_map F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.exists_int_matrix_of_kernel_map F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.periodLattice4.eq_one_of_mul_eq_self ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (intertwiner_iff_period_matrix_map F.periodLattice4 F'.periodLattice4).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_hom_of_complex_intertwiner F' linear
  have value : ∀ q, CoordinateFamily.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (CoordinateFamily.map A' e rfl : GeometricPoint2 A' →+ _) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (UniformizationData.galois_compat_iff_torsion_action hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.torsionSmulIff s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.is_of_fin_add_order_torsion N m) (F.map_torsion _) (value _) (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

private theorem ev_app_eq_ev_comp {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : ev P (f ⁻¹ᵁ U) (f.app U s) = ev (P ≫ f) U s := by
  unfold ev
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : importedCharts Y ι) (f : X ≅ Y)

private instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

private noncomputable def importedCharts.comap2 : importedCharts X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  ratio_self2 j := by rw [c.ratio_self2, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [ev_app_eq_ev_comp, ev_app_eq_ev_comp, ev_app_eq_ev_comp]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [ev_app_eq_ev_comp]
    exact hp R e (P ≫ f.hom) hP

private theorem importedCharts.has_chart_coordinates_comap_iff {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) :
    (c.comap2 f).IsChartCoordinates P x ↔ c.IsChartCoordinates (P ≫ f.hom.left) x := by
  simp only [importedCharts.IsChartCoordinates, importedCharts.comap2, ev_app_eq_ev_comp]
  rfl

end

omit [NumberField K] in
theorem HasBoundedProjectivePresentation.of_isomorphic {H : ℕ} {p : K → Prop} (h : HasBoundedProjectivePresentation H p A') (i : Isomorphic2 A A') :
    HasBoundedProjectivePresentation H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : GeometricPoint2 A, (φ P).schemeHom = P.schemeHom ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.comap2 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.has_chart_coordinates_comap_iff, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.has_chart_coordinates_comap_iff f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (c.has_chart_coordinates_comap_iff f _ y).2 ?_⟩
    have : P.schemeHom = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end PeriodLatticeRealization
