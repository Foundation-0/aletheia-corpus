/- Reading edition
Establishes scaling and base change of homogeneous components, finite homogeneous
generators, affine charts with nonvanishing minors, local complete intersection criteria,
and integral derivative bases.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.S.SaturationAndTangentSpaceLaws

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2.D.HomogeneousIdealCharts

variable {N n : ℕ} {A : Type} [CommRing A] {J : Ideal (Poly2 N A)}

theorem eval2_smul_of_isHomogeneous2 {B : Type} [CommRing B] (φ : A →+* B) (c : B) (x : Fin N → B) {f : Poly2 N A} {m : ℕ} (h : f.IsHomogeneous m) :
    eval₂ φ (c • x) f = c ^ m * eval₂ φ x f := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hs, mul_left_comm]

theorem map_homogeneousComponent2 {B : Type} [CommRing B] (φ : A →+* B) (m : ℕ) (f : Poly2 N A) :
    map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := by
  ext α
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite φ, map_zero]

theorem all (hIndexJ : ∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J) {P : Ideal (Poly2 N A)}
    (h : ∀ f ∈ J, ∀ m, f.IsHomogeneous m → f ∈ P) : J ≤ P := fun f hf =>
  sum_homogeneousComponent f ▸ P.sum_mem fun m _ => h _ (hIndexJ f hf m) m (homogeneousComponent_isHomogeneous m f)

variable {k : Type} [Field k]

theorem exists_homogeneous_generators_saturation_map (φ : A →+* k) (hIndexJ : ∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J) : ∃ (T : Type) (_ : Fintype T) (d : ℕ)
    (G : T → Poly2 N A), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous d) ∧ hom_isSaturated (gen (quarterMin φ G)) = hom_isSaturated (J.map (map φ)) := by
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Poly2 N k)
    (map φ '' {g | g ∈ J ∧ ∃ m, g.IsHomogeneous m})).1 (IsNoetherian.noetherian _)
  choose g g1 g2 using fun t : s => s1 t.2
  choose m hm using fun t => (g1 t).2
  obtain ⟨d, hd⟩ := Finite.exists_le m
  refine ⟨s × Fin N, inferInstance, d, fun u => X u.2 ^ (d - m u.1) * g u.1, fun u => ⟨J.mul_mem_left _ (g1 _).1, ?_⟩,
    le_antisymm (TangentIdeal.saturation_mono2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun u =>
      Ideal.mem_map_of_mem _ (J.mul_mem_left _ (g1 u.1).1)))) ((TangentIdeal.saturation_mono2 ?_).trans (TangentIdeal.saturation_idem2 _).le)⟩
  · have h := ((isHomogeneous_X A u.2).pow (d - m u.1)).mul (hm u.1)
    rwa [one_mul, Nat.sub_add_cancel (hd _)] at h
  · refine (Ideal.map_le_iff_le_comap.2 (all hIndexJ fun f hf m h => Ideal.mem_comap.2
      (s2.le (Submodule.subset_span ⟨f, ⟨hf, m, h⟩, rfl⟩)))).trans
      (Ideal.span_le.2 fun t ht l => ⟨d - m ⟨t, ht⟩, Ideal.subset_span ⟨(⟨t, ht⟩, l), ?_⟩⟩)
    simp only [quarterMin, map_mul, map_pow, map_X, g2]

theorem isCanonical_map2 (φ : A →+* k) {a b e : ℕ} {γ : ChartPolynomialFamily N n a A} (h : DeterminantChartData n a b e J γ) {I : Ideal (Poly2 N k)}
    (q : hom_isSaturated I = hom_isSaturated (J.map (map φ))) : DeterminantChartData n a b e I fun l S => map φ (γ l S) :=
  (TangentIdeal.isCanonical_saturation_iff _ _).1 (q ▸ (TangentIdeal.isCanonical_saturation_iff _ _).2 (TangentIdeal.isCanonical_map φ J γ h))

theorem chart2 (hReduction51 : LocalChartUnitExists) (gb : GeneratorLaws) (φ : A →+* k) (hIndexJ : ∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J)
    {a b e : ℕ} {γ : ChartPolynomialFamily N n a A} (h : DeterminantChartData n a b e J γ) (x : Fin N → k) (l : Fin N) (h0 : x l ≠ 0)
    (hx : ∀ f ∈ J, eval₂ φ x f = 0) : ∃ (d : ℕ) (F : Fin (N - (n + 1)) → Poly2 N A) (S : Fin n → Fin N)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d) ∧ eval₂ φ x (jacobianMinor F id κ) ≠ 0 ∧
        ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
  obtain ⟨T, _, d, G, g1, g2⟩ := exists_homogeneous_generators_saturation_map φ hIndexJ
  obtain ⟨S, ι, κ, -, u, r⟩ := hReduction51 N n a b e d k k T (RingHom.id k) (quarterMin φ G) _ l ((x l)⁻¹ • x) (fun j => (g1 j).2.map φ)
    (isCanonical_map2 φ h g2) (inv_mul_cancel₀ h0) fun j => by
      rw [quarterMin, eval₂_map, RingHom.id_comp, eval2_smul_of_isHomogeneous2 φ _ _ (g1 j).2, hx _ (g1 j).1, mul_zero]
  rw [((gb N A T G).2.2.2 k φ).2.1, eval₂_map, RingHom.id_comp,
    eval2_smul_of_isHomogeneous2 φ _ _ ((gb N A T G).2.2.1 d _ (fun j => (g1 j).2) ι κ)] at u
  exact ⟨d, G ∘ ι, S, κ, fun j => g1 _, right_ne_zero_of_mul u.ne_zero, r⟩

theorem isLocalCompleteIntersection_of_isCanonical [CharZero k] (gb : GeneratorLaws) (ge : CompleteIntersectionCriterion) {T R : Type} [Fintype T] [Field R] [Algebra k R] {d a b e : ℕ}
    {G : T → Poly2 N k} {γ : ChartPolynomialFamily N n a k} (hd : ∀ j, (G j).IsHomogeneous d) (h : DeterminantChartData n a b e (gen G) γ)
    {x : Fin N → R} (g : IsGenericPoint4 G x) : IsLocalCompleteIntersection (N - (n + 1)) G := by
  have fr : ∀ (L : Type) [Field L] (φ : k →+* L) y, On2 (gen G) φ y →
      (∃ (ι : Fin (N - (n + 1)) → T) (κ : _), eval₂ φ y (jacobianMinor G ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → T) (κ : _), eval₂ φ y (jacobianMinor G ι κ) = 0 := fun L _ φ y hy => by
    obtain ⟨w, -, h1, h2, -⟩ := h.2 L φ y hy.1 hy.2
    exact ((((gb N k _ G).1 L φ y).2 hy).2 n w ⟨h1, h2⟩).2
  exact ge N _ k T G (fun L _ φ y hy => (fr L φ y hy).1) fun ι κ => (g.2 _ _ ((gb N k T G).2.2.1 d _ hd ι κ)).2
    ((fr R _ x (((gb N k T G).1 R _ x).1.2 ⟨g.1, fun j => (g.2 _ d (hd j)).1
      (TangentIdeal.le_saturation2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩)).2 ι κ)

variable {R : Type} [Field R] [Algebra k R] {V : ValuationSubring R}

theorem mem_of_mul_unit_mem {a u : R} (h : V.valuation u = 1) (m : a * u ∈ V) : a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, mul_one, V.valuation_le_one_iff] at m

theorem exists_integral_nonzero_jacobian2 (D : Fin n → Derivation k R R) (h : ∀ w : R, ∃ (c : k) (u : R), u ∈ V ∧ w = algebraMap k R c * u)
    {y : Fin n → R} (du : ∀ a b, D a (y b) = if a = b then 1 else 0) :
    ∃ u : Fin n → R, (∀ i, u i ∈ V) ∧ (Matrix.of fun a b => D a (u b)).det ≠ 0 := by
  choose c u u1 hLeMul3 using fun i => h (y i)
  refine ⟨u, u1, fun e => one_ne_zero (α := R) ?_⟩
  have q : (1 : Matrix (Fin n) (Fin n) R) = Matrix.of fun a b => algebraMap k R (c b) * (Matrix.of fun a b => D a (u b)) a b :=
    Matrix.ext fun a b => by
      rw [Matrix.one_apply, ← du, hLeMul3, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
      rfl
  rw [← Matrix.det_one (n := Fin n), q, Matrix.det_mul_row, e, mul_zero]

end ProjectiveVarieties2.D.HomogeneousIdealCharts
