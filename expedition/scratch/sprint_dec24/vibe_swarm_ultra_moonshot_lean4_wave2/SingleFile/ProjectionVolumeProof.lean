import Mathlib

/- uncompiled_source
   Single-file edition, Apache-2.0, openai/math. The lower modules are
   in dependency order with their original namespace boundaries. -/

-- openai/math, lean/OAI/Geometry/ProjectionVolume/Model.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Paper092

noncomputable def simplexConstant (d : ℕ) : ℝ :=
  (d + 1) * (d : ℝ) ^ d / d.factorial

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalHyperplane {n : ℕ} (u : Euclidean n) : Submodule ℝ (Euclidean n) :=
  (Submodule.span ℝ ({u} : Set (Euclidean n)))ᗮ

def projectionVolume {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) : ENNReal :=
  (volume : Measure (normalHyperplane u))
    ((normalHyperplane u).orthogonalProjectionOnto '' K)

def brightness {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) : ℝ :=
  ‖u‖ * (projectionVolume K u).toReal

def projectionBody {n : ℕ} (K : Set (Euclidean n)) : Set (Euclidean n) :=
  {y | ∀ u, ⟪u, y⟫ ≤ brightness K u}

def normalizedProjectionVolume {n : ℕ} (K : Set (Euclidean n)) : ℝ :=
  (volume (projectionBody K)).toReal / (volume K).toReal ^ (n - 1)

def standardSimplex (n : ℕ) : Set (Euclidean n) :=
  convexHull ℝ (insert 0 (Set.range fun i : Fin n => EuclideanSpace.single i (1 : ℝ)))

def firstBlock (x : Euclidean 20) : Euclidean 10 :=
  WithLp.toLp 2 (fun i : Fin 10 => x (Fin.castAdd 10 i))

def secondBlock (x : Euclidean 20) : Euclidean 10 :=
  WithLp.toLp 2 (fun i : Fin 10 => x (Fin.natAdd 10 i))

def productWitness : Set (Euclidean 20) :=
  {x | firstBlock x ∈ standardSimplex 10 ∧ secondBlock x ∈ standardSimplex 10}

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/Arithmetic.lean
namespace OAI

namespace Paper092

theorem simplex_constant_product_ratio (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    simplexConstant r * simplexConstant s / simplexConstant (r + s) =
      ((r + 1 : ℝ) * (s + 1) / (r + s + 1)) * (Nat.choose (r + s) r : ℝ) *
        ((r : ℝ) ^ r * (s : ℝ) ^ s / ((r + s : ℕ) : ℝ) ^ (r + s)) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + s by omega)
  simp only [Nat.add_sub_cancel_left] at hfac
  have hfac' : (Nat.choose (r + s) r : ℝ) * r.factorial * s.factorial =
      ((r + s).factorial : ℝ) := by exact_mod_cast hfac
  have hr0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hs0 : (s.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hrs0 : ((r + s : ℕ) : ℝ) ≠ 0 := by positivity
  have hrs1 : (r : ℝ) + s + 1 ≠ 0 := by positivity
  have hfrs0 : ((r + s).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (r + s)
  unfold simplexConstant
  push_cast
  field_simp
  nlinarith [hfac']

theorem dimension_twenty_ratio :
    simplexConstant 10 * simplexConstant 10 / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 := by
  norm_num [simplexConstant, Nat.factorial]

theorem dimension_twenty_strict :
    simplexConstant 20 < simplexConstant 10 * simplexConstant 10 := by
  norm_num [simplexConstant, Nat.factorial]

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/Basic.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Paper092

theorem normalHyperplane_volume_is_canonical {n : ℕ} (u : Euclidean n) :
    (volume : Measure (normalHyperplane u)) =
      (stdOrthonormalBasis ℝ (normalHyperplane u)).toBasis.addHaar := rfl

theorem normalHyperplane_finrank {n : ℕ} (u : Euclidean n) (hu : u ≠ 0) :
    Module.finrank ℝ (normalHyperplane u) = n - 1 := by
  have h := (Submodule.span ℝ ({u} : Set (Euclidean n))).finrank_add_finrank_orthogonal
  simp only [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ ((Submodule.span ℝ ({u} : Set (Euclidean n)))ᗮ) = n - 1
  omega

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SimplexGeometry.lean
namespace OAI

noncomputable section

open Set MeasureTheory

namespace Paper092

theorem standardSimplex_isCompact (n : ℕ) : IsCompact (standardSimplex n) :=
  ((Set.finite_range _).insert 0).isCompact_convexHull ℝ

theorem standardSimplex_convex (n : ℕ) : Convex ℝ (standardSimplex n) :=
  convex_convexHull ℝ _

theorem standardSimplex_interior_nonempty (n : ℕ) :
    (interior (standardSimplex n)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  have hspan : Submodule.span ℝ
      (range fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) = ⊤ := by
    have hfun : (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) =
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
      funext i
      simp
    rw [hfun]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq
  apply SetLike.coe_injective
  rw [affineSpan_insert_zero, hspan]
  rfl

def splitBlocks : Euclidean 20 ≃L[ℝ] Euclidean 10 × Euclidean 10 :=
  (((WithLp.linearEquiv 2 ℝ (Fin 20 → ℝ)).trans
      (LinearEquiv.piCongrLeft ℝ (fun _ : Fin 20 => ℝ)
        (finSumFinEquiv : Fin 10 ⊕ Fin 10 ≃ Fin 20)).symm).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin 10) (Fin 10) ℝ ℝ) |>.trans
      (LinearEquiv.prodCongr (WithLp.linearEquiv 2 ℝ (Fin 10 → ℝ)).symm
        (WithLp.linearEquiv 2 ℝ (Fin 10 → ℝ)).symm)).toContinuousLinearEquiv

theorem splitBlocks_apply (x : Euclidean 20) :
    splitBlocks x = (firstBlock x, secondBlock x) := rfl

theorem productWitness_eq_preimage :
    productWitness = splitBlocks ⁻¹' (standardSimplex 10 ×ˢ standardSimplex 10) := rfl

theorem productWitness_isCompact : IsCompact productWitness := by
  rw [productWitness_eq_preimage]
  exact splitBlocks.toHomeomorph.isCompact_preimage.mpr
    ((standardSimplex_isCompact 10).prod (standardSimplex_isCompact 10))

theorem productWitness_convex : Convex ℝ productWitness := by
  rw [productWitness_eq_preimage]
  exact ((standardSimplex_convex 10).prod (standardSimplex_convex 10)).linear_preimage
    splitBlocks.toLinearMap

theorem productWitness_interior_nonempty : (interior productWitness).Nonempty := by
  rw [productWitness_eq_preimage]
  change (interior (splitBlocks.toHomeomorph ⁻¹'
    (standardSimplex 10 ×ˢ standardSimplex 10))).Nonempty
  rw [← splitBlocks.toHomeomorph.preimage_interior, interior_prod_eq]
  exact ((standardSimplex_interior_nonempty 10).prod
    (standardSimplex_interior_nonempty 10)).preimage splitBlocks.surjective

theorem productWitness_is_convex_body :
    IsCompact productWitness ∧ Convex ℝ productWitness ∧ (interior productWitness).Nonempty :=
  ⟨productWitness_isCompact, productWitness_convex, productWitness_interior_nonempty⟩

theorem productWitness_volume_pos : 0 < (volume productWitness).toReal :=
  ENNReal.toReal_pos (ne_of_gt (Measure.measure_pos_of_nonempty_interior volume
    productWitness_interior_nonempty)) productWitness_isCompact.measure_lt_top.ne

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SimplexCoordinates.lean
namespace OAI

noncomputable section

open Set
open scoped BigOperators

namespace Paper092

theorem mem_standardSimplex_iff {n : ℕ} (x : Euclidean n) :
    x ∈ standardSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  constructor
  · intro hx
    have hsubset : standardSimplex n ⊆
        {y : Euclidean n | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
      apply convexHull_min
      · rintro y (rfl | ⟨i, rfl⟩)
        · simp
        · constructor
          · intro j
            simp only [PiLp.single_apply]
            split_ifs <;> norm_num
          · simp [PiLp.single_apply]
      · intro u hu v hv a b ha hb hab
        constructor
        · intro i
          change 0 ≤ a * u i + b * v i
          exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
        · change ∑ i, (a * u i + b * v i) ≤ 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          calc
            a * ∑ i, u i + b * ∑ i, v i ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
                (mul_le_mul_of_nonneg_left hv.2 hb)
            _ = 1 := by simpa using hab
    exact hsubset hx
  · rintro ⟨hpos, hsum⟩
    let w : Option (Fin n) → ℝ
      | none => 1 - ∑ i, x i
      | some i => x i
    let v : Option (Fin n) → Euclidean n
      | none => 0
      | some i => EuclideanSpace.single i 1
    refine mem_convexHull_of_exists_fintype w v ?_ ?_ ?_ ?_
    · intro i
      cases i with
      | none => exact sub_nonneg.mpr hsum
      | some i => exact hpos i
    · simp [w, Fintype.sum_option]
    · intro i
      cases i with
      | none => exact mem_insert 0 _
      | some i => exact mem_insert_of_mem 0 (mem_range_self i)
    · ext j
      simp [w, v, Fintype.sum_option, Pi.single_apply]

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SimplexProjection.lean
namespace OAI

universe uι

open Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Paper092

theorem projection_eq_iff_parallel {d : ℕ} (u x z : Euclidean d) :
    (normalHyperplane u).orthogonalProjectionOnto x =
      (normalHyperplane u).orthogonalProjectionOnto z ↔
        ∃ t : ℝ, x = z + t • u := by
  rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  rw [normalHyperplane, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht]
    abel
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

theorem mem_projection_iff_line_meets {d : ℕ} (u : Euclidean d)
    (K : Set (Euclidean d)) (y : normalHyperplane u) :
    y ∈ (normalHyperplane u).orthogonalProjectionOnto '' K ↔
      ∃ t : ℝ, (y : Euclidean d) + t • u ∈ K := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hp : (normalHyperplane u).orthogonalProjectionOnto x =
        (normalHyperplane u).orthogonalProjectionOnto (y : Euclidean d) := by
      simpa using hxy
    obtain ⟨t, rfl⟩ := (projection_eq_iff_parallel u x y).mp hp
    exact ⟨t, hx⟩
  · rintro ⟨t, ht⟩
    refine ⟨(y : Euclidean d) + t • u, ht, ?_⟩
    have hp := (projection_eq_iff_parallel u ((y : Euclidean d) + t • u) y).mpr ⟨t, rfl⟩
    simpa using hp

theorem exists_step_to_boundary {ι : Type uι} [Fintype ι] (q v : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hv : ∃ i, v i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ q i + t * v i) ∧
      ∃ i, v i < 0 ∧ q i + t * v i = 0 := by
  classical
  let s := Finset.univ.filter (fun i => v i < 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => q j / (-v j)) hs
  have hi0 : v i < 0 := (Finset.mem_filter.mp hi).2
  have hneg : 0 < -v i := neg_pos.mpr hi0
  have ht : 0 ≤ q i / (-v i) := div_nonneg (hq i) hneg.le
  have heq : q i + q i / (-v i) * v i = 0 := by
    have hmul := div_mul_cancel₀ (q i) (ne_of_gt hneg)
    linarith
  refine ⟨q i / (-v i), ht, ?_, i, hi0, heq⟩
  intro j
  by_cases hj : v j < 0
  · have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hle := (le_div_iff₀ (neg_pos.mpr hj)).mp (hmin j hjmem)
    linarith
  · exact add_nonneg (hq j) (mul_nonneg ht (le_of_not_gt hj))

def simplexCoordinates {d : ℕ} (x : Euclidean d) : Option (Fin d) → ℝ
  | none => 1 - ∑ i, x i
  | some i => x i

def simplexVelocity {d : ℕ} (u : Euclidean d) : Option (Fin d) → ℝ
  | none => -∑ i, u i
  | some i => u i

theorem simplexCoordinates_nonneg_iff {d : ℕ} (x : Euclidean d) :
    (∀ a, 0 ≤ simplexCoordinates x a) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  constructor
  · intro h
    exact ⟨fun i => h (some i), sub_nonneg.mp (h none)⟩
  · rintro ⟨h0, h1⟩ a
    cases a with
    | none => exact sub_nonneg.mpr h1
    | some i => exact h0 i

theorem simplexCoordinates_add_smul {d : ℕ} (x u : Euclidean d) (t : ℝ)
    (a : Option (Fin d)) :
    simplexCoordinates (x + t • u) a =
      simplexCoordinates x a + t * simplexVelocity u a := by
  cases a with
  | none =>
    simp only [simplexCoordinates, simplexVelocity, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  | some i => rfl

theorem simplexVelocity_neg_exists {d : ℕ} (u : Euclidean d) (hu : u ≠ 0) :
    ∃ a, simplexVelocity u a < 0 := by
  by_contra h
  push Not at h
  have h0 : ∀ i, 0 ≤ u i := fun i => h (some i)
  have hsum : ∑ i, u i ≤ 0 := by
    simpa only [simplexVelocity, neg_nonneg] using h none
  apply hu
  ext i
  apply le_antisymm
  · exact (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans hsum
  · exact h0 i

theorem exists_simplex_front_point {d : ℕ} (x u : Euclidean d) (hu : u ≠ 0)
    (hx : ∀ a, 0 ≤ simplexCoordinates x a) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ a, 0 ≤ simplexCoordinates (x + t • u) a) ∧
      ∃ a, simplexVelocity u a < 0 ∧ simplexCoordinates (x + t • u) a = 0 := by
  obtain ⟨t, ht, hq, a, ha, hqa⟩ :=
    exists_step_to_boundary (simplexCoordinates x) (simplexVelocity u) hx
      (simplexVelocity_neg_exists u hu)
  refine ⟨t, ht, ?_, a, ha, ?_⟩
  · simpa only [simplexCoordinates_add_smul] using hq
  · simpa only [simplexCoordinates_add_smul] using hqa

theorem projection_injective_on_simplex_front {d : ℕ} (u x z : Euclidean d)
    (hx : ∀ a, 0 ≤ simplexCoordinates x a) (hz : ∀ a, 0 ≤ simplexCoordinates z a)
    (hxf : ∃ a, simplexVelocity u a < 0 ∧ simplexCoordinates x a = 0)
    (hzf : ∃ a, simplexVelocity u a < 0 ∧ simplexCoordinates z a = 0)
    (hp : (normalHyperplane u).orthogonalProjectionOnto x =
      (normalHyperplane u).orthogonalProjectionOnto z) : x = z := by
  obtain ⟨t, rfl⟩ := (projection_eq_iff_parallel u x z).mp hp
  obtain ⟨a, ha, hxa⟩ := hxf
  obtain ⟨b, hb, hzb⟩ := hzf
  rw [simplexCoordinates_add_smul] at hxa
  have ht0 : 0 ≤ t := by
    by_contra ht
    have hprod := mul_pos_of_neg_of_neg (lt_of_not_ge ht) ha
    linarith [hz a]
  have ht1 : t ≤ 0 := by
    by_contra ht
    have hprod := mul_neg_of_pos_of_neg (lt_of_not_ge ht) hb
    have hxb := hx b
    rw [simplexCoordinates_add_smul, hzb] at hxb
    linarith
  simp [le_antisymm ht1 ht0]

theorem mem_standardSimplex_iff_coordinates {d : ℕ} (x : Euclidean d) :
    x ∈ standardSimplex d ↔ ∀ a, 0 ≤ simplexCoordinates x a :=
  (mem_standardSimplex_iff x).trans (simplexCoordinates_nonneg_iff x).symm

theorem mem_simplex_projection_iff {d : ℕ} (u : Euclidean d) (y : normalHyperplane u) :
    y ∈ (normalHyperplane u).orthogonalProjectionOnto '' standardSimplex d ↔
      ∃ t : ℝ, (∀ i, 0 ≤ y.val i + t * u i) ∧
        (∑ i, y.val i) + t * (∑ i, u i) ≤ 1 := by
  rw [mem_projection_iff_line_meets]
  simp only [mem_standardSimplex_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]

def simplexFacet (d : ℕ) (a : Option (Fin d)) : Set (Euclidean d) :=
  {x | x ∈ standardSimplex d ∧ simplexCoordinates x a = 0}

theorem simplex_projection_eq_front_cover {d : ℕ} (u : Euclidean d) (hu : u ≠ 0) :
    (normalHyperplane u).orthogonalProjectionOnto '' standardSimplex d =
      ⋃ a : {a : Option (Fin d) // simplexVelocity u a < 0},
        (normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a.val := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, _, hq, a, ha, hqa⟩ :=
      exists_simplex_front_point x u hu ((mem_standardSimplex_iff_coordinates x).mp hx)
    refine mem_iUnion.mpr ⟨⟨a, ha⟩, x + t • u, ?_, ?_⟩
    · exact ⟨(mem_standardSimplex_iff_coordinates _).mpr hq, hqa⟩
    · exact (projection_eq_iff_parallel u (x + t • u) x).mpr ⟨t, rfl⟩
  · intro hy
    obtain ⟨a, x, hx, hpx⟩ := mem_iUnion.mp hy
    exact ⟨x, hx.1, hpx⟩

theorem front_facets_projection_inter_eq {d : ℕ} (u : Euclidean d)
    (a b : Option (Fin d)) (ha : simplexVelocity u a < 0)
    (hb : simplexVelocity u b < 0) :
    ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a) ∩
      ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d b) =
        (normalHyperplane u).orthogonalProjectionOnto '' (simplexFacet d a ∩ simplexFacet d b) := by
  apply le_antisymm
  · rintro y ⟨⟨x, hx, hpx⟩, ⟨z, hz, hpz⟩⟩
    have heq : x = z := projection_injective_on_simplex_front u x z
      ((mem_standardSimplex_iff_coordinates x).mp hx.1)
      ((mem_standardSimplex_iff_coordinates z).mp hz.1)
      ⟨a, ha, hx.2⟩ ⟨b, hb, hz.2⟩ (hpx.trans hpz.symm)
    subst z
    exact ⟨x, ⟨hx, hz⟩, hpx⟩
  · exact image_inter_subset _ _ _

def simplexCoordinateAffine {d : ℕ} : Option (Fin d) → Euclidean d →ᵃ[ℝ] ℝ
  | none => AffineMap.const ℝ (Euclidean d) 1 -
      (∑ i : Fin d, (PiLp.projₗ 2 (fun _ : Fin d => ℝ) i : Euclidean d →ₗ[ℝ] ℝ)).toAffineMap
  | some i => (PiLp.projₗ 2 (fun _ : Fin d => ℝ) i : Euclidean d →ₗ[ℝ] ℝ).toAffineMap

theorem simplexCoordinateAffine_apply {d : ℕ} (a : Option (Fin d)) (x : Euclidean d) :
    simplexCoordinateAffine a x = simplexCoordinates x a := by
  cases a <;> simp [simplexCoordinateAffine, simplexCoordinates]

def simplexVertex {d : ℕ} : Option (Fin d) → Euclidean d
  | none => 0
  | some i => EuclideanSpace.single i 1

theorem simplexCoordinates_vertex {d : ℕ} (a b : Option (Fin d)) :
    simplexCoordinates (simplexVertex a) b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [simplexVertex, simplexCoordinates, PiLp.single_apply, eq_comm]

theorem facet_seam_projection_invariant {d : ℕ} (u x : Euclidean d)
    (a b : Option (Fin d)) :
    simplexVelocity u b * simplexCoordinates
        ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean d) a -
      simplexVelocity u a * simplexCoordinates
        ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean d) b =
      simplexVelocity u b * simplexCoordinates x a -
        simplexVelocity u a * simplexCoordinates x b := by
  obtain ⟨t, ht⟩ := (projection_eq_iff_parallel u x
    ((normalHyperplane u).orthogonalProjectionOnto x)).mp
      ((normalHyperplane u).orthogonalProjectionOnto_mem_subspace_eq_self
        ((normalHyperplane u).orthogonalProjectionOnto x)).symm
  conv_rhs => rw [ht, simplexCoordinates_add_smul, simplexCoordinates_add_smul]
  ring

theorem projected_facet_seam_null {d : ℕ} (u : Euclidean d) (a b : Option (Fin d))
    (hab : a ≠ b) (hb : simplexVelocity u b ≠ 0) :
    volume {y : normalHyperplane u |
      simplexVelocity u b * simplexCoordinates y.val a -
        simplexVelocity u a * simplexCoordinates y.val b = 0} = 0 := by
  let f : normalHyperplane u →ᵃ[ℝ] ℝ :=
    simplexVelocity u b • ((simplexCoordinateAffine a).comp
      (normalHyperplane u).subtype.toAffineMap) -
    simplexVelocity u a • ((simplexCoordinateAffine b).comp
      (normalHyperplane u).subtype.toAffineMap)
  let S : AffineSubspace ℝ (normalHyperplane u) :=
    (affineSpan ℝ ({0} : Set ℝ)).comap f
  have hmem (y : normalHyperplane u) : y ∈ S ↔
      simplexVelocity u b * simplexCoordinates y.val a -
        simplexVelocity u a * simplexCoordinates y.val b = 0 := by
    simp [S, f, simplexCoordinateAffine_apply, smul_eq_mul]
  have hproper : S ≠ ⊤ := by
    intro htop
    have hy : (normalHyperplane u).orthogonalProjectionOnto (simplexVertex a) ∈ S := by
      rw [htop]
      exact AffineSubspace.mem_top ℝ _ _
    have hz := (hmem _).mp hy
    rw [facet_seam_projection_invariant] at hz
    simp only [simplexCoordinates_vertex, ite_true, ite_eq_right hab, mul_one, mul_zero,
      sub_zero] at hz
    exact hb hz
  have hset : {y : normalHyperplane u |
      simplexVelocity u b * simplexCoordinates y.val a -
        simplexVelocity u a * simplexCoordinates y.val b = 0} = S := by
    ext y
    exact (hmem y).symm
  rw [hset]
  exact Measure.addHaar_affineSubspace volume S hproper

theorem projected_front_facets_aedisjoint {d : ℕ} (u : Euclidean d)
    (a b : Option (Fin d)) (hab : a ≠ b)
    (ha : simplexVelocity u a < 0) (hb : simplexVelocity u b < 0) :
    AEDisjoint volume
      ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a)
      ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d b) := by
  rw [AEDisjoint, front_facets_projection_inter_eq u a b ha hb]
  apply measure_mono_null _ (projected_facet_seam_null u a b hab (ne_of_lt hb))
  rintro y ⟨x, hx, rfl⟩
  change simplexVelocity u b * simplexCoordinates
      ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean d) a -
    simplexVelocity u a * simplexCoordinates
      ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean d) b = 0
  rw [facet_seam_projection_invariant, hx.1.2, hx.2.2]
  simp

theorem simplexFacet_isCompact (d : ℕ) (a : Option (Fin d)) :
    IsCompact (simplexFacet d a) := by
  have hfun : (fun x : Euclidean d => simplexCoordinates x a) = simplexCoordinateAffine a := by
    funext x
    exact (simplexCoordinateAffine_apply a x).symm
  have hc : Continuous (fun x : Euclidean d => simplexCoordinates x a) := by
    rw [hfun]
    exact (simplexCoordinateAffine a).continuous_of_finiteDimensional
  exact (standardSimplex_isCompact d).inter_right (isClosed_eq hc continuous_const)

theorem projected_simplexFacet_isCompact {d : ℕ} (u : Euclidean d) (a : Option (Fin d)) :
    IsCompact ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a) :=
  (simplexFacet_isCompact d a).image (normalHyperplane u).orthogonalProjectionOnto.continuous

theorem projectionVolume_simplex_eq_front_sum {d : ℕ} (u : Euclidean d) (hu : u ≠ 0) :
    projectionVolume (standardSimplex d) u =
      ∑ a : {a : Option (Fin d) // simplexVelocity u a < 0},
        volume ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a.val) := by
  unfold projectionVolume
  rw [simplex_projection_eq_front_cover u hu]
  have hd : Pairwise (fun a b : {a : Option (Fin d) // simplexVelocity u a < 0} =>
      AEDisjoint volume
        ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a.val)
        ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d b.val)) := by
    intro a b hab
    exact projected_front_facets_aedisjoint u a.val b.val (Subtype.coe_injective.ne hab)
      a.property b.property
  rw [measure_iUnion₀ hd (fun a =>
    (projected_simplexFacet_isCompact u a.val).measurableSet.nullMeasurableSet)]
  exact tsum_fintype _

theorem brightness_simplex_eq_front_sum {d : ℕ} (u : Euclidean d) (hu : u ≠ 0) :
    brightness (standardSimplex d) u = ‖u‖ *
      ∑ a : {a : Option (Fin d) // simplexVelocity u a < 0},
        (volume ((normalHyperplane u).orthogonalProjectionOnto '' simplexFacet d a.val)).toReal := by
  unfold brightness
  rw [projectionVolume_simplex_eq_front_sum u hu, ENNReal.toReal_sum]
  intro a _
  exact (projected_simplexFacet_isCompact u a.val).measure_lt_top.ne

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductProjection.lean
namespace OAI

noncomputable section

open Set MeasureTheory

namespace Paper092

abbrev ProductFacetIndex := Option (Fin 10) ⊕ Option (Fin 10)

def productCoordinates (x : Euclidean 20) : ProductFacetIndex → ℝ
  | .inl a => simplexCoordinates (firstBlock x) a
  | .inr a => simplexCoordinates (secondBlock x) a

def productVelocity (u : Euclidean 20) : ProductFacetIndex → ℝ
  | .inl a => simplexVelocity (firstBlock u) a
  | .inr a => simplexVelocity (secondBlock u) a

theorem productCoordinates_add_smul (x u : Euclidean 20) (t : ℝ) (a : ProductFacetIndex) :
    productCoordinates (x + t • u) a = productCoordinates x a + t * productVelocity u a := by
  cases a with
  | inl a => exact simplexCoordinates_add_smul (firstBlock x) (firstBlock u) t a
  | inr a => exact simplexCoordinates_add_smul (secondBlock x) (secondBlock u) t a

theorem mem_productWitness_iff_coordinates (x : Euclidean 20) :
    x ∈ productWitness ↔ ∀ a, 0 ≤ productCoordinates x a := by
  change (firstBlock x ∈ standardSimplex 10 ∧ secondBlock x ∈ standardSimplex 10) ↔ _
  rw [mem_standardSimplex_iff_coordinates, mem_standardSimplex_iff_coordinates]
  constructor
  · rintro ⟨h1, h2⟩ a
    cases a with
    | inl a => exact h1 a
    | inr a => exact h2 a
  · intro h
    exact ⟨fun a => h (.inl a), fun a => h (.inr a)⟩

theorem productVelocity_neg_exists (u : Euclidean 20) (hu : u ≠ 0) :
    ∃ a, productVelocity u a < 0 := by
  by_cases h1 : firstBlock u = 0
  · have h2 : secondBlock u ≠ 0 := by
      intro h2
      apply hu
      apply splitBlocks.injective
      change (firstBlock u, secondBlock u) = (firstBlock 0, secondBlock 0)
      rw [h1, h2]
      rfl
    obtain ⟨a, ha⟩ := simplexVelocity_neg_exists (secondBlock u) h2
    exact ⟨.inr a, ha⟩
  · obtain ⟨a, ha⟩ := simplexVelocity_neg_exists (firstBlock u) h1
    exact ⟨.inl a, ha⟩

theorem exists_product_front_point (x u : Euclidean 20) (hu : u ≠ 0)
    (hx : ∀ a, 0 ≤ productCoordinates x a) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ a, 0 ≤ productCoordinates (x + t • u) a) ∧
      ∃ a, productVelocity u a < 0 ∧ productCoordinates (x + t • u) a = 0 := by
  obtain ⟨t, ht, hq, a, ha, hqa⟩ :=
    exists_step_to_boundary (productCoordinates x) (productVelocity u) hx
      (productVelocity_neg_exists u hu)
  refine ⟨t, ht, ?_, a, ha, ?_⟩
  · simpa only [productCoordinates_add_smul] using hq
  · simpa only [productCoordinates_add_smul] using hqa

theorem projection_injective_on_product_front (u x z : Euclidean 20)
    (hx : ∀ a, 0 ≤ productCoordinates x a) (hz : ∀ a, 0 ≤ productCoordinates z a)
    (hxf : ∃ a, productVelocity u a < 0 ∧ productCoordinates x a = 0)
    (hzf : ∃ a, productVelocity u a < 0 ∧ productCoordinates z a = 0)
    (hp : (normalHyperplane u).orthogonalProjectionOnto x =
      (normalHyperplane u).orthogonalProjectionOnto z) : x = z := by
  obtain ⟨t, rfl⟩ := (projection_eq_iff_parallel u x z).mp hp
  obtain ⟨a, ha, hxa⟩ := hxf
  obtain ⟨b, hb, hzb⟩ := hzf
  rw [productCoordinates_add_smul] at hxa
  have ht0 : 0 ≤ t := by
    by_contra ht
    have hprod := mul_pos_of_neg_of_neg (lt_of_not_ge ht) ha
    linarith [hz a]
  have ht1 : t ≤ 0 := by
    by_contra ht
    have hprod := mul_neg_of_pos_of_neg (lt_of_not_ge ht) hb
    have hxb := hx b
    rw [productCoordinates_add_smul, hzb] at hxb
    linarith
  simp [le_antisymm ht1 ht0]

def productFacet (a : ProductFacetIndex) : Set (Euclidean 20) :=
  {x | x ∈ productWitness ∧ productCoordinates x a = 0}

theorem product_projection_eq_front_cover (u : Euclidean 20) (hu : u ≠ 0) :
    (normalHyperplane u).orthogonalProjectionOnto '' productWitness =
      ⋃ a : {a : ProductFacetIndex // productVelocity u a < 0},
        (normalHyperplane u).orthogonalProjectionOnto '' productFacet a.val := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, _, hq, a, ha, hqa⟩ :=
      exists_product_front_point x u hu ((mem_productWitness_iff_coordinates x).mp hx)
    refine mem_iUnion.mpr ⟨⟨a, ha⟩, x + t • u, ?_, ?_⟩
    · exact ⟨(mem_productWitness_iff_coordinates _).mpr hq, hqa⟩
    · exact (projection_eq_iff_parallel u (x + t • u) x).mpr ⟨t, rfl⟩
  · intro hy
    obtain ⟨a, x, hx, hpx⟩ := mem_iUnion.mp hy
    exact ⟨x, hx.1, hpx⟩

theorem product_front_facets_projection_inter_eq (u : Euclidean 20)
    (a b : ProductFacetIndex) (ha : productVelocity u a < 0)
    (hb : productVelocity u b < 0) :
    ((normalHyperplane u).orthogonalProjectionOnto '' productFacet a) ∩
      ((normalHyperplane u).orthogonalProjectionOnto '' productFacet b) =
        (normalHyperplane u).orthogonalProjectionOnto '' (productFacet a ∩ productFacet b) := by
  apply le_antisymm
  · rintro y ⟨⟨x, hx, hpx⟩, ⟨z, hz, hpz⟩⟩
    have heq : x = z := projection_injective_on_product_front u x z
      ((mem_productWitness_iff_coordinates x).mp hx.1)
      ((mem_productWitness_iff_coordinates z).mp hz.1)
      ⟨a, ha, hx.2⟩ ⟨b, hb, hz.2⟩ (hpx.trans hpz.symm)
    subst z
    exact ⟨x, ⟨hx, hz⟩, hpx⟩
  · exact image_inter_subset _ _ _

def productCoordinateAffine : ProductFacetIndex → Euclidean 20 →ᵃ[ℝ] ℝ
  | .inl a => (simplexCoordinateAffine a).comp
      (((LinearMap.fst ℝ (Euclidean 10) (Euclidean 10)).comp splitBlocks.toLinearMap).toAffineMap)
  | .inr a => (simplexCoordinateAffine a).comp
      (((LinearMap.snd ℝ (Euclidean 10) (Euclidean 10)).comp splitBlocks.toLinearMap).toAffineMap)

theorem productCoordinateAffine_apply (a : ProductFacetIndex) (x : Euclidean 20) :
    productCoordinateAffine a x = productCoordinates x a := by
  cases a with
  | inl a => exact simplexCoordinateAffine_apply a (firstBlock x)
  | inr a => exact simplexCoordinateAffine_apply a (secondBlock x)

def productVertex (a b : Option (Fin 10)) : Euclidean 20 :=
  splitBlocks.symm (simplexVertex a, simplexVertex b)

theorem firstBlock_productVertex (a b : Option (Fin 10)) :
    firstBlock (productVertex a b) = simplexVertex a := by
  change (splitBlocks (splitBlocks.symm _)).1 = _
  simp

theorem secondBlock_productVertex (a b : Option (Fin 10)) :
    secondBlock (productVertex a b) = simplexVertex b := by
  change (splitBlocks (splitBlocks.symm _)).2 = _
  simp

theorem exists_product_coordinate_separator (a b : ProductFacetIndex) (hab : a ≠ b) :
    ∃ x : Euclidean 20, productCoordinates x a = 1 ∧ productCoordinates x b = 0 := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      refine ⟨productVertex a none, ?_⟩
      simp_all [productCoordinates, firstBlock_productVertex, simplexCoordinates_vertex]
    | inr b =>
      obtain ⟨c, hc⟩ := exists_ne b
      refine ⟨productVertex a c, ?_⟩
      simp [productCoordinates, firstBlock_productVertex, secondBlock_productVertex,
        simplexCoordinates_vertex, hc]
  | inr a =>
    cases b with
    | inl b =>
      obtain ⟨c, hc⟩ := exists_ne b
      refine ⟨productVertex c a, ?_⟩
      simp [productCoordinates, firstBlock_productVertex, secondBlock_productVertex,
        simplexCoordinates_vertex, hc]
    | inr b =>
      refine ⟨productVertex none a, ?_⟩
      simp_all [productCoordinates, secondBlock_productVertex, simplexCoordinates_vertex]

theorem product_facet_seam_projection_invariant (u x : Euclidean 20)
    (a b : ProductFacetIndex) :
    productVelocity u b * productCoordinates
        ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean 20) a -
      productVelocity u a * productCoordinates
        ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean 20) b =
      productVelocity u b * productCoordinates x a -
        productVelocity u a * productCoordinates x b := by
  obtain ⟨t, ht⟩ := (projection_eq_iff_parallel u x
    ((normalHyperplane u).orthogonalProjectionOnto x)).mp
      ((normalHyperplane u).orthogonalProjectionOnto_mem_subspace_eq_self
        ((normalHyperplane u).orthogonalProjectionOnto x)).symm
  conv_rhs => rw [ht, productCoordinates_add_smul, productCoordinates_add_smul]
  ring

theorem projected_product_facet_seam_null (u : Euclidean 20) (a b : ProductFacetIndex)
    (hab : a ≠ b) (hb : productVelocity u b ≠ 0) :
    volume {y : normalHyperplane u |
      productVelocity u b * productCoordinates y.val a -
        productVelocity u a * productCoordinates y.val b = 0} = 0 := by
  let f : normalHyperplane u →ᵃ[ℝ] ℝ :=
    productVelocity u b • ((productCoordinateAffine a).comp
      (normalHyperplane u).subtype.toAffineMap) -
    productVelocity u a • ((productCoordinateAffine b).comp
      (normalHyperplane u).subtype.toAffineMap)
  let S : AffineSubspace ℝ (normalHyperplane u) :=
    (affineSpan ℝ ({0} : Set ℝ)).comap f
  have hmem (y : normalHyperplane u) : y ∈ S ↔
      productVelocity u b * productCoordinates y.val a -
        productVelocity u a * productCoordinates y.val b = 0 := by
    simp [S, f, productCoordinateAffine_apply, smul_eq_mul]
  have hproper : S ≠ ⊤ := by
    intro htop
    obtain ⟨x, hxa, hxb⟩ := exists_product_coordinate_separator a b hab
    have hy : (normalHyperplane u).orthogonalProjectionOnto x ∈ S := by
      rw [htop]
      exact AffineSubspace.mem_top ℝ _ _
    have hz := (hmem _).mp hy
    rw [product_facet_seam_projection_invariant, hxa, hxb] at hz
    simp only [mul_one, mul_zero, sub_zero] at hz
    exact hb hz
  have hset : {y : normalHyperplane u |
      productVelocity u b * productCoordinates y.val a -
        productVelocity u a * productCoordinates y.val b = 0} = S := by
    ext y
    exact (hmem y).symm
  rw [hset]
  exact Measure.addHaar_affineSubspace volume S hproper

theorem projected_product_front_facets_aedisjoint (u : Euclidean 20)
    (a b : ProductFacetIndex) (hab : a ≠ b)
    (ha : productVelocity u a < 0) (hb : productVelocity u b < 0) :
    AEDisjoint volume
      ((normalHyperplane u).orthogonalProjectionOnto '' productFacet a)
      ((normalHyperplane u).orthogonalProjectionOnto '' productFacet b) := by
  rw [AEDisjoint, product_front_facets_projection_inter_eq u a b ha hb]
  apply measure_mono_null _ (projected_product_facet_seam_null u a b hab (ne_of_lt hb))
  rintro y ⟨x, hx, rfl⟩
  change productVelocity u b * productCoordinates
      ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean 20) a -
    productVelocity u a * productCoordinates
      ((normalHyperplane u).orthogonalProjectionOnto x : Euclidean 20) b = 0
  rw [product_facet_seam_projection_invariant, hx.1.2, hx.2.2]
  simp

theorem productFacet_isCompact (a : ProductFacetIndex) : IsCompact (productFacet a) := by
  have hfun : (fun x : Euclidean 20 => productCoordinates x a) = productCoordinateAffine a := by
    funext x
    exact (productCoordinateAffine_apply a x).symm
  have hc : Continuous (fun x : Euclidean 20 => productCoordinates x a) := by
    rw [hfun]
    exact (productCoordinateAffine a).continuous_of_finiteDimensional
  exact productWitness_isCompact.inter_right (isClosed_eq hc continuous_const)

theorem projected_productFacet_isCompact (u : Euclidean 20) (a : ProductFacetIndex) :
    IsCompact ((normalHyperplane u).orthogonalProjectionOnto '' productFacet a) :=
  (productFacet_isCompact a).image (normalHyperplane u).orthogonalProjectionOnto.continuous

theorem projectionVolume_product_eq_front_sum (u : Euclidean 20) (hu : u ≠ 0) :
    projectionVolume productWitness u =
      ∑ a : {a : ProductFacetIndex // productVelocity u a < 0},
        volume ((normalHyperplane u).orthogonalProjectionOnto '' productFacet a.val) := by
  unfold projectionVolume
  rw [product_projection_eq_front_cover u hu]
  have hd : Pairwise (fun a b : {a : ProductFacetIndex // productVelocity u a < 0} =>
      AEDisjoint volume
        ((normalHyperplane u).orthogonalProjectionOnto '' productFacet a.val)
        ((normalHyperplane u).orthogonalProjectionOnto '' productFacet b.val)) := by
    intro a b hab
    exact projected_product_front_facets_aedisjoint u a.val b.val (Subtype.coe_injective.ne hab)
      a.property b.property
  rw [measure_iUnion₀ hd (fun a =>
    (projected_productFacet_isCompact u a.val).measurableSet.nullMeasurableSet)]
  exact tsum_fintype _

theorem brightness_product_eq_front_sum (u : Euclidean 20) (hu : u ≠ 0) :
    brightness productWitness u = ‖u‖ *
      ∑ a : {a : ProductFacetIndex // productVelocity u a < 0},
        (volume ((normalHyperplane u).orthogonalProjectionOnto '' productFacet a.val)).toReal := by
  unfold brightness
  rw [projectionVolume_product_eq_front_sum u hu, ENNReal.toReal_sum]
  intro a _
  exact (projected_productFacet_isCompact u a.val).measure_lt_top.ne

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProjectionCoefficients.lean
namespace OAI

universe uι

open scoped BigOperators

namespace Paper092

theorem twice_sum_negative_eq_sum_abs {ι : Type uι} [Fintype ι] (v : ι → ℝ)
    (hv : ∑ i, v i = 0) :
    2 * (∑ i : {i // v i < 0}, -v i.val) = ∑ i, |v i| := by
  classical
  have hpoint (i : ι) : 2 * (if v i < 0 then -v i else 0) = |v i| - v i := by
    by_cases hi : v i < 0
    · simp [hi, abs_of_neg hi]
      ring
    · simp [hi, abs_of_nonneg (le_of_not_gt hi)]
  have hsum := congrArg (fun f : ι → ℝ => ∑ i, f i) (funext hpoint)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hv, sub_zero] at hsum
  convert hsum using 1
  congr 1
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i => v i < 0)) (by simp)
    (fun i => -v i)).symm

theorem simplexVelocity_sum {d : ℕ} (u : Euclidean d) :
    ∑ a, simplexVelocity u a = 0 := by
  simp [simplexVelocity, Fintype.sum_option]

theorem simplex_front_coefficient {d : ℕ} (u : Euclidean d) :
    (∑ a : {a : Option (Fin d) // simplexVelocity u a < 0}, -simplexVelocity u a.val) =
      ((∑ i, |u i|) + |∑ i, u i|) / 2 := by
  have h := twice_sum_negative_eq_sum_abs (simplexVelocity u) (simplexVelocity_sum u)
  have habs : (∑ a, |simplexVelocity u a|) = |∑ i, u i| + ∑ i, |u i| := by
    simp only [Fintype.sum_option, simplexVelocity, abs_neg]
  rw [habs] at h
  linarith

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SimplexNormals.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Paper092

def diagonalVector (d : ℕ) : Euclidean d := WithLp.toLp 2 (1 : Fin d → ℝ)

def diagonalUnitNormal (d : ℕ) : Euclidean d :=
  (Real.sqrt d)⁻¹ • diagonalVector d

theorem diagonalVector_inner {d : ℕ} (u : Euclidean d) :
    ⟪diagonalVector d, u⟫ = ∑ i, u i := by
  simp [diagonalVector, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem inner_diagonalVector {d : ℕ} (u : Euclidean d) :
    ⟪u, diagonalVector d⟫ = ∑ i, u i := by
  rw [real_inner_comm, diagonalVector_inner]

theorem diagonalVector_norm (d : ℕ) : ‖diagonalVector d‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, diagonalVector_inner]
  simp [diagonalVector]

theorem diagonalUnitNormal_norm (d : ℕ) (hd : 0 < d) : ‖diagonalUnitNormal d‖ = 1 := by
  rw [diagonalUnitNormal, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), diagonalVector_norm]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hd)))

theorem diagonalUnitNormal_inner {d : ℕ} (x : Euclidean d) :
    ⟪diagonalUnitNormal d, x⟫ = (∑ i, x i) / Real.sqrt d := by
  rw [diagonalUnitNormal, real_inner_smul_left, diagonalVector_inner]
  ring

theorem inner_diagonalUnitNormal {d : ℕ} (u : Euclidean d) :
    ⟪u, diagonalUnitNormal d⟫ = (∑ i, u i) / Real.sqrt d := by
  rw [real_inner_comm, diagonalUnitNormal_inner]

theorem coordinate_normal_norm {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp

theorem simplexFacet_coordinate_plane {d : ℕ} (i : Fin d) (x : Euclidean d)
    (hx : x ∈ simplexFacet d (some i)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = 0 := by
  simpa [EuclideanSpace.inner_single_left, simplexCoordinates] using hx.2

theorem simplexFacet_diagonal_plane {d : ℕ} (x : Euclidean d)
    (hx : x ∈ simplexFacet d none) :
    ⟪diagonalUnitNormal d, x⟫ = (Real.sqrt d)⁻¹ := by
  have hsum : ∑ i, x i = 1 := by
    have h := hx.2
    change 1 - ∑ i, x i = 0 at h
    linarith
  rw [diagonalUnitNormal_inner, hsum, one_div]

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductNormals.lean
namespace OAI

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Paper092

theorem inner_splitBlocks (x y : Euclidean 20) :
    ⟪x, y⟫ = ⟪firstBlock x, firstBlock y⟫ + ⟪secondBlock x, secondBlock y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Fin.sum_univ_add (fun i : Fin (10 + 10) => y i * star (x i))

def liftFirst (x : Euclidean 10) : Euclidean 20 := splitBlocks.symm (x, 0)
def liftSecond (x : Euclidean 10) : Euclidean 20 := splitBlocks.symm (0, x)

theorem firstBlock_liftFirst (x : Euclidean 10) : firstBlock (liftFirst x) = x := by
  change (splitBlocks (splitBlocks.symm (x, 0))).1 = x
  simp

theorem secondBlock_liftFirst (x : Euclidean 10) : secondBlock (liftFirst x) = 0 := by
  change (splitBlocks (splitBlocks.symm (x, 0))).2 = 0
  simp

theorem firstBlock_liftSecond (x : Euclidean 10) : firstBlock (liftSecond x) = 0 := by
  change (splitBlocks (splitBlocks.symm (0, x))).1 = 0
  simp

theorem secondBlock_liftSecond (x : Euclidean 10) : secondBlock (liftSecond x) = x := by
  change (splitBlocks (splitBlocks.symm (0, x))).2 = x
  simp

theorem inner_liftFirst (x : Euclidean 20) (y : Euclidean 10) :
    ⟪x, liftFirst y⟫ = ⟪firstBlock x, y⟫ := by
  rw [inner_splitBlocks, firstBlock_liftFirst, secondBlock_liftFirst, inner_zero_right, add_zero]

theorem inner_liftSecond (x : Euclidean 20) (y : Euclidean 10) :
    ⟪x, liftSecond y⟫ = ⟪secondBlock x, y⟫ := by
  rw [inner_splitBlocks, firstBlock_liftSecond, secondBlock_liftSecond, inner_zero_right, zero_add]

theorem liftFirst_norm (x : Euclidean 10) : ‖liftFirst x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_liftFirst, firstBlock_liftFirst,
    real_inner_self_eq_norm_sq]

theorem liftSecond_norm (x : Euclidean 10) : ‖liftSecond x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_liftSecond, secondBlock_liftSecond,
    real_inner_self_eq_norm_sq]

theorem productFacet_left_coordinate_plane (i : Fin 10) (x : Euclidean 20)
    (hx : x ∈ productFacet (.inl (some i))) :
    ⟪liftFirst (EuclideanSpace.single i (1 : ℝ)), x⟫ = 0 := by
  rw [real_inner_comm, inner_liftFirst, real_inner_comm]
  exact simplexFacet_coordinate_plane i (firstBlock x) ⟨hx.1.1, hx.2⟩

theorem productFacet_right_coordinate_plane (i : Fin 10) (x : Euclidean 20)
    (hx : x ∈ productFacet (.inr (some i))) :
    ⟪liftSecond (EuclideanSpace.single i (1 : ℝ)), x⟫ = 0 := by
  rw [real_inner_comm, inner_liftSecond, real_inner_comm]
  exact simplexFacet_coordinate_plane i (secondBlock x) ⟨hx.1.2, hx.2⟩

theorem productFacet_left_diagonal_plane (x : Euclidean 20)
    (hx : x ∈ productFacet (.inl none)) :
    ⟪liftFirst (diagonalUnitNormal 10), x⟫ = (Real.sqrt 10)⁻¹ := by
  rw [real_inner_comm, inner_liftFirst, real_inner_comm]
  exact simplexFacet_diagonal_plane (firstBlock x) ⟨hx.1.1, hx.2⟩

theorem productFacet_right_diagonal_plane (x : Euclidean 20)
    (hx : x ∈ productFacet (.inr none)) :
    ⟪liftSecond (diagonalUnitNormal 10), x⟫ = (Real.sqrt 10)⁻¹ := by
  rw [real_inner_comm, inner_liftSecond, real_inner_comm]
  exact simplexFacet_diagonal_plane (secondBlock x) ⟨hx.1.2, hx.2⟩

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductCoefficients.lean
namespace OAI

open scoped BigOperators

namespace Paper092

theorem productVelocity_sum (u : Euclidean 20) :
    ∑ a, productVelocity u a = 0 := by
  simp only [Fintype.sum_sum_type, productVelocity, simplexVelocity_sum, add_zero]

theorem product_front_coefficient (u : Euclidean 20) :
    (∑ a : {a : ProductFacetIndex // productVelocity u a < 0}, -productVelocity u a.val) =
      ((∑ i, |firstBlock u i|) + |∑ i, firstBlock u i| +
        (∑ i, |secondBlock u i|) + |∑ i, secondBlock u i|) / 2 := by
  have h := twice_sum_negative_eq_sum_abs (productVelocity u) (productVelocity_sum u)
  have habs : (∑ a, |productVelocity u a|) =
      (|∑ i, firstBlock u i| + ∑ i, |firstBlock u i|) +
        (|∑ i, secondBlock u i| + ∑ i, |secondBlock u i|) := by
    simp only [Fintype.sum_sum_type, productVelocity, Fintype.sum_option, simplexVelocity, abs_neg]
  rw [habs] at h
  linarith

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SimplexVolume.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace Paper092

def coordinateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem measurableSet_coordinateSimplex (n : ℕ) : MeasurableSet (coordinateSimplex n) := by
  change MeasurableSet ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
  refine MeasurableSet.inter ?_ ?_
  · rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · exact measurableSet_le (by fun_prop) measurable_const

theorem coordinateSimplex_volume_eq (n : ℕ) :
    volume (coordinateSimplex n) = volume (standardSimplex n) := by
  have hset : coordinateSimplex n =
      (WithLp.toLp 2) ⁻¹' standardSimplex n := by
    ext x
    exact (mem_standardSimplex_iff (WithLp.toLp 2 x)).symm
  rw [hset]
  exact (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (standardSimplex_isCompact n).measurableSet.nullMeasurableSet

def signChange {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if s i then x i else -x i

theorem signChange_abs {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) :
    |signChange s x i| = |x i| := by
  cases hs : s i <;> simp [signChange, hs]

theorem signChange_measurePreserving {n : ℕ} (s : Fin n → Bool) :
    MeasurePreserving (signChange s) volume volume := by
  change MeasurePreserving (fun (x : Fin n → ℝ) i => if s i then x i else -x i) volume volume
  apply volume_preserving_pi (f := fun i (x : ℝ) => if s i then x else -x)
  intro i
  cases hs : s i
  · simpa only [hs, Bool.false_eq_true, ↓reduceIte] using
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  · simp only [↓reduceIte]
    constructor
    · fun_prop
    · ext a ha
      rw [Measure.map_apply (by fun_prop) ha]
      rfl

def signedSimplex {n : ℕ} (s : Fin n → Bool) : Set (Fin n → ℝ) :=
  signChange s ⁻¹' coordinateSimplex n

theorem measurableSet_signedSimplex {n : ℕ} (s : Fin n → Bool) :
    MeasurableSet (signedSimplex s) :=
  (measurableSet_coordinateSimplex n).preimage (signChange_measurePreserving s).measurable

theorem signedSimplex_volume {n : ℕ} (s : Fin n → Bool) :
    volume (signedSimplex s) = volume (coordinateSimplex n) :=
  (signChange_measurePreserving s).measure_preimage
    (measurableSet_coordinateSimplex n).nullMeasurableSet

theorem signedSimplex_union (n : ℕ) :
    (⋃ s : Fin n → Bool, signedSimplex s) = {x : Fin n → ℝ | ∑ i, |x i| ≤ 1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    change (∀ i, 0 ≤ signChange s x i) ∧ ∑ i, signChange s x i ≤ 1 at hs
    change ∑ i, |x i| ≤ 1
    calc
      ∑ i, |x i| = ∑ i, signChange s x i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← signChange_abs s x i, abs_of_nonneg (hs.1 i)]
      _ ≤ 1 := hs.2
  · intro hx
    let s : Fin n → Bool := fun i => decide (0 ≤ x i)
    have hs (i : Fin n) : signChange s x i = |x i| := by
      by_cases h : 0 ≤ x i
      · simp [signChange, s, h, abs_of_nonneg h]
      · simp [signChange, s, h, abs_of_neg (lt_of_not_ge h)]
    apply mem_iUnion.mpr
    refine ⟨s, ?_⟩
    change (∀ i, 0 ≤ signChange s x i) ∧ ∑ i, signChange s x i ≤ 1
    simp_rw [hs]
    exact ⟨fun i => abs_nonneg _, hx⟩

theorem signedSimplex_pairwise_aedisjoint (n : ℕ) :
    Pairwise (fun s t : Fin n → Bool => AEDisjoint volume (signedSimplex s) (signedSimplex t)) := by
  intro s t hst
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := Function.ne_iff.mp hst
  change volume (signedSimplex s ∩ signedSimplex t) = 0
  apply measure_mono_null (t := {x : Fin n → ℝ | x i = 0})
  · intro x hx
    have hs : 0 ≤ signChange s x i := hx.1.1 i
    have ht : 0 ≤ signChange t x i := hx.2.1 i
    change x i = 0
    cases hsi : s i <;> cases hti : t i <;>
      simp only [hsi, hti] at hi <;>
      simp only [signChange, hsi, hti, Bool.false_eq_true, ↓reduceIte] at hs ht <;>
      first | contradiction | linarith
  · exact Measure.pi_eval_preimage_null (fun _ : Fin n => (volume : Measure ℝ))
      (measure_singleton 0)

theorem signedSimplex_volume_sum (n : ℕ) :
    volume {x : Fin n → ℝ | ∑ i, |x i| ≤ 1} =
      (2 : ENNReal) ^ n * volume (coordinateSimplex n) := by
  rw [← signedSimplex_union, measure_iUnion₀ (signedSimplex_pairwise_aedisjoint n)
    (fun s => (measurableSet_signedSimplex s).nullMeasurableSet)]
  simp [signedSimplex_volume, tsum_fintype]

theorem l1Ball_volume (n : ℕ) :
    volume {x : Fin n → ℝ | ∑ i, |x i| ≤ 1} =
      ENNReal.ofReal ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
  cases n with
  | zero =>
    have hzero : volume (univ : Set (Fin 0 → ℝ)) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
    simpa using hzero
  | succ n =>
    have h := MeasureTheory.volume_sum_rpow_le (Fin (n + 1)) (p := 1) (by norm_num) 1
    have hg : Real.Gamma (1 + 1 : ℝ) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    simpa only [Fintype.card_fin, div_one, Real.rpow_one, ENNReal.ofReal_one,
      one_pow, one_mul, hg, mul_one, Real.Gamma_nat_eq_factorial] using h

theorem standardSimplex_volume (n : ℕ) :
    volume (standardSimplex n) = ENNReal.ofReal (1 / (Nat.factorial n : ℝ)) := by
  have h := (signedSimplex_volume_sum n).symm.trans (l1Ball_volume n)
  rw [coordinateSimplex_volume_eq] at h
  have htwo : (2 : ENNReal) ^ n ≠ 0 := by positivity
  have htop : (2 : ENNReal) ^ n ≠ ⊤ := by finiteness
  have hpow : (2 : ENNReal) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply (ENNReal.mul_right_inj htwo htop).mp
  rw [h, hpow,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  congr 1
  ring

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductVolume.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Paper092

theorem splitBlocks_measurePreserving : MeasurePreserving splitBlocks volume volume := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 20)
  have h₂ := (volume_measurePreserving_piCongrLeft (fun _ : Fin 20 => ℝ)
    (finSumFinEquiv : Fin 10 ⊕ Fin 10 ≃ Fin 20)).symm
  have h₃ := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 10 ⊕ Fin 10 => ℝ)
  have h₄ := (PiLp.volume_preserving_toLp (Fin 10)).prod
    (PiLp.volume_preserving_toLp (Fin 10))
  convert h₄.comp (h₃.comp (h₂.comp h₁)) using 1
  all_goals rfl

theorem productWitness_volume_product :
    volume productWitness = volume (standardSimplex 10) * volume (standardSimplex 10) := by
  rw [productWitness_eq_preimage,
    splitBlocks_measurePreserving.measure_preimage
      (((standardSimplex_isCompact 10).prod (standardSimplex_isCompact 10)).measurableSet.nullMeasurableSet)]
  exact Measure.prod_prod _ _

theorem productWitness_volume :
    volume productWitness = ENNReal.ofReal ((1 / (Nat.factorial 10 : ℝ)) ^ 2) := by
  rw [productWitness_volume_product, standardSimplex_volume,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem standardSimplex_volume_real (n : ℕ) :
    (volume (standardSimplex n)).toReal = 1 / (Nat.factorial n : ℝ) := by
  rw [standardSimplex_volume, ENNReal.toReal_ofReal (by positivity)]

theorem productWitness_volume_real :
    (volume productWitness).toReal = (1 / (Nat.factorial 10 : ℝ)) ^ 2 := by
  rw [productWitness_volume, ENNReal.toReal_ofReal (by positivity)]

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/FacetAreas.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace Paper092

def facetEmbedding (n : ℕ) (i : Fin (n + 1)) (c : ℝ) :
    Euclidean n →ₗ[ℝ] Euclidean (n + 1) where
  toFun x := WithLp.toLp 2 (i.insertNth (c * ∑ j, x j) x)
  map_add' x y := by
    ext j
    induction j using i.succAboveCases <;>
      simp [PiLp.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' a x := by
    ext j
    induction j using i.succAboveCases <;>
      simp [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem facetEmbedding_apply_same (n : ℕ) (i : Fin (n + 1)) (c : ℝ) (x : Euclidean n) :
    facetEmbedding n i c x i = c * ∑ j, x j := by
  simp [facetEmbedding]

theorem facetEmbedding_apply_succAbove (n : ℕ) (i : Fin (n + 1)) (c : ℝ)
    (x : Euclidean n) (j : Fin n) :
    facetEmbedding n i c x (i.succAbove j) = x j := by
  simp [facetEmbedding]

theorem facetEmbedding_inner (n : ℕ) (i : Fin (n + 1)) (c : ℝ) (x y : Euclidean n) :
    ⟪facetEmbedding n i c x, facetEmbedding n i c y⟫ =
      ⟪x, y⟫ + c ^ 2 * (∑ j, x j) * (∑ j, y j) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ i]
  simp only [facetEmbedding_apply_same, facetEmbedding_apply_succAbove, Real.inner_apply,
    PiLp.inner_apply]
  ring

theorem facetEmbedding_normDet_sq (n : ℕ) (i : Fin (n + 1)) (c : ℝ) :
    (facetEmbedding n i c).normDet ^ 2 = 1 + (n : ℝ) * c ^ 2 := by
  have hsq := (facetEmbedding n i c).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  have hgram : Matrix.gram ℝ
      (fun j => facetEmbedding n i c (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      1 + Matrix.replicateCol (Fin 1) (fun _ : Fin n => c) *
        Matrix.replicateRow (Fin 1) (fun _ : Fin n => c) := by
    ext j k
    simp only [Matrix.gram_apply, facetEmbedding_inner,
      (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite]
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.one_apply,
      Matrix.mul_apply, pow_two]
  rw [hgram] at hsq
  have hd := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
    (fun _ : Fin n => c) (fun _ : Fin n => c)
  simpa [dotProduct, pow_two, mul_assoc] using hsq.trans hd

theorem facetEmbedding_normDet_zero (n : ℕ) (i : Fin (n + 1)) :
    (facetEmbedding n i 0).normDet = 1 := by
  have h := facetEmbedding_normDet_sq n i 0
  have hp := (facetEmbedding n i 0).normDet_nonneg
  nlinarith

theorem facetEmbedding_normDet_neg_one (n : ℕ) (i : Fin (n + 1)) :
    (facetEmbedding n i (-1)).normDet = Real.sqrt (n + 1) := by
  have h := facetEmbedding_normDet_sq n i (-1)
  have hp := (facetEmbedding n i (-1)).normDet_nonneg
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
  have hsp := Real.sqrt_nonneg ((n : ℝ) + 1)
  nlinarith

theorem facetEmbedding_zero_image (n : ℕ) (i : Fin (n + 1)) :
    facetEmbedding n i 0 '' standardSimplex n = simplexFacet (n + 1) (some i) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change facetEmbedding n i 0 x ∈ standardSimplex (n + 1) ∧
      facetEmbedding n i 0 x i = 0
    rw [mem_standardSimplex_iff] at hx ⊢
    simp [facetEmbedding, Fin.forall_iff_succAbove i, hx]
  · rintro ⟨hy, hi⟩
    change y i = 0 at hi
    refine ⟨WithLp.toLp 2 (i.removeNth y), ?_, ?_⟩
    · rw [mem_standardSimplex_iff] at hy ⊢
      refine ⟨fun j => hy.1 (i.succAbove j), ?_⟩
      have hsum := Fin.add_sum_removeNth i (fun j => y j)
      simpa [hi, Fin.removeNth] using hsum.trans_le hy.2
    · ext j
      induction j using i.succAboveCases <;> simp [facetEmbedding, hi]

theorem simplexFacet_coordinate_area (n : ℕ) (i : Fin (n + 1)) :
    Measure.euclideanHausdorffMeasure n (simplexFacet (n + 1) (some i)) =
      ENNReal.ofReal (1 / (Nat.factorial n : ℝ)) := by
  rw [← facetEmbedding_zero_image n i]
  have h := (facetEmbedding n i 0).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (standardSimplex n)
  simpa only [finrank_euclideanSpace_fin, facetEmbedding_normDet_zero, ENNReal.ofReal_one,
    one_mul, standardSimplex_volume] using h

def diagonalFacetChart (n : ℕ) (i : Fin (n + 1)) (x : Euclidean n) : Euclidean (n + 1) :=
  WithLp.toLp 2 (i.insertNth (1 - ∑ j, x j) x)

theorem diagonalFacetChart_eq (n : ℕ) (i : Fin (n + 1)) (x : Euclidean n) :
    diagonalFacetChart n i x = facetEmbedding n i (-1) x + EuclideanSpace.single i 1 := by
  ext j
  induction j using i.succAboveCases <;>
    simp [diagonalFacetChart, facetEmbedding, sub_eq_add_neg, add_comm]

theorem diagonalFacetChart_image (n : ℕ) (i : Fin (n + 1)) :
    diagonalFacetChart n i '' standardSimplex n = simplexFacet (n + 1) none := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_standardSimplex_iff] at hx
    change diagonalFacetChart n i x ∈ standardSimplex (n + 1) ∧
      1 - ∑ j, diagonalFacetChart n i x j = 0
    rw [mem_standardSimplex_iff]
    simp [diagonalFacetChart, Fin.forall_iff_succAbove i]
    exact ⟨hx.2, hx.1⟩
  · rintro ⟨hy, hi⟩
    change 1 - ∑ j, y j = 0 at hi
    have htotal : ∑ j, y j = 1 := by linarith
    rw [mem_standardSimplex_iff] at hy
    have hsum := Fin.add_sum_removeNth i (fun j => y j)
    refine ⟨WithLp.toLp 2 (i.removeNth y), ?_, ?_⟩
    · rw [mem_standardSimplex_iff]
      refine ⟨fun j => hy.1 (i.succAbove j), ?_⟩
      change ∑ j, i.removeNth (fun k => y k) j ≤ 1
      linarith [hy.1 i]
    · ext j
      induction j using i.succAboveCases
      · simp only [diagonalFacetChart, PiLp.toLp_apply, Fin.insertNth_apply_same]
        change 1 - ∑ j, i.removeNth (fun k => y k) j = y i
        linarith
      · simp [diagonalFacetChart]

theorem simplexFacet_diagonal_area (n : ℕ) :
    Measure.euclideanHausdorffMeasure n (simplexFacet (n + 1) none) =
      ENNReal.ofReal (Real.sqrt (n + 1) / (Nat.factorial n : ℝ)) := by
  let i : Fin (n + 1) := Fin.last n
  rw [← diagonalFacetChart_image n i]
  have hset : diagonalFacetChart n i '' standardSimplex n =
      (IsometryEquiv.vaddConst (EuclideanSpace.single i (1 : ℝ))) ''
        (facetEmbedding n i (-1) '' standardSimplex n) := by
    rw [image_image]
    congr 1
    funext x
    exact diagonalFacetChart_eq n i x
  rw [hset, (IsometryEquiv.vaddConst (EuclideanSpace.single i (1 : ℝ))).isometry.euclideanHausdorffMeasure_image]
  have h := (facetEmbedding n i (-1)).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (standardSimplex n)
  simp only [finrank_euclideanSpace_fin, facetEmbedding_normDet_neg_one,
    standardSimplex_volume] at h
  rw [h, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductVolumeGeneral.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Paper092

def splitEuclideanProduct (r s : ℕ) : Euclidean (r + s) ≃L[ℝ] Euclidean r × Euclidean s :=
  letI : ContinuousSMul ℝ (Euclidean r × Euclidean s) := Prod.continuousSMul
  let equiv : Euclidean (r + s) ≃ₗ[ℝ] Euclidean r × Euclidean s :=
    (((WithLp.linearEquiv 2 ℝ (Fin (r + s) → ℝ)).trans
      (LinearEquiv.piCongrLeft ℝ (fun _ : Fin (r + s) => ℝ)
        (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))).symm).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) ℝ ℝ) |>.trans
      (LinearEquiv.prodCongr (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
        (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).symm))
  equiv.toContinuousLinearEquiv

theorem splitEuclideanProduct_measurePreserving (r s : ℕ) :
    MeasurePreserving (splitEuclideanProduct r s) volume volume := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin (r + s))
  have h₂ := (volume_measurePreserving_piCongrLeft (fun _ : Fin (r + s) => ℝ)
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))).symm
  have h₃ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin s => ℝ)
  have h₄ := (PiLp.volume_preserving_toLp (Fin r)).prod
    (PiLp.volume_preserving_toLp (Fin s))
  convert h₄.comp (h₃.comp (h₂.comp h₁)) using 1
  all_goals rfl

theorem splitEuclideanProduct_volume (r s : ℕ) (A : Set (Euclidean r))
    (B : Set (Euclidean s)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    volume (splitEuclideanProduct r s ⁻¹' (A ×ˢ B)) = volume A * volume B := by
  rw [(splitEuclideanProduct_measurePreserving r s).measure_preimage
    (hA.prod hB).nullMeasurableSet]
  exact Measure.prod_prod _ _

def simplexProduct (r s : ℕ) : Set (Euclidean (r + s)) :=
  splitEuclideanProduct r s ⁻¹' (standardSimplex r ×ˢ standardSimplex s)

theorem simplexProduct_volume (r s : ℕ) :
    volume (simplexProduct r s) =
      ENNReal.ofReal ((1 / (Nat.factorial r : ℝ)) * (1 / (Nat.factorial s : ℝ))) := by
  rw [simplexProduct, splitEuclideanProduct_volume r s _ _
    (standardSimplex_isCompact r).measurableSet (standardSimplex_isCompact s).measurableSet,
    standardSimplex_volume, standardSimplex_volume, ← ENNReal.ofReal_mul (by positivity)]

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductFacetAreas.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal Pointwise

namespace Paper092

def splitEuclideanProductL2 (r s : ℕ) :
    Euclidean (r + s) ≃ₗᵢ[ℝ] WithLp 2 (Euclidean r × Euclidean s) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin r ⊕ Fin s => ℝ))

theorem splitEuclideanProductL2_apply (r s : ℕ) (x : Euclidean (r + s)) :
    splitEuclideanProductL2 r s x = WithLp.toLp 2 (splitEuclideanProduct r s x) := rfl

def euclideanProductMap {r s t u : ℕ} (f : Euclidean r →ₗ[ℝ] Euclidean t)
    (g : Euclidean s →ₗ[ℝ] Euclidean u) :
    Euclidean (r + s) →ₗ[ℝ] Euclidean (t + u) :=
  (splitEuclideanProduct t u).symm.toLinearMap.comp
    ((f.prodMap g).comp (splitEuclideanProduct r s).toLinearMap)

theorem euclideanProductMap_apply {r s t u : ℕ} (f : Euclidean r →ₗ[ℝ] Euclidean t)
    (g : Euclidean s →ₗ[ℝ] Euclidean u) (x : Euclidean (r + s)) :
    euclideanProductMap f g x = (splitEuclideanProduct t u).symm
      (f (splitEuclideanProduct r s x).1, g (splitEuclideanProduct r s x).2) := rfl

theorem splitEuclideanProduct_inner (r s : ℕ) (x y : Euclidean (r + s)) :
    ⟪x, y⟫ = ⟪(splitEuclideanProduct r s x).1, (splitEuclideanProduct r s y).1⟫ +
      ⟪(splitEuclideanProduct r s x).2, (splitEuclideanProduct r s y).2⟫ := by
  symm
  exact (splitEuclideanProductL2 r s).inner_map_map x y

theorem euclideanProductMap_inner {r s t u : ℕ} (f : Euclidean r →ₗ[ℝ] Euclidean t)
    (g : Euclidean s →ₗ[ℝ] Euclidean u) (x y : Euclidean (r + s)) :
    ⟪euclideanProductMap f g x, euclideanProductMap f g y⟫ =
      ⟪f (splitEuclideanProduct r s x).1, f (splitEuclideanProduct r s y).1⟫ +
      ⟪g (splitEuclideanProduct r s x).2, g (splitEuclideanProduct r s y).2⟫ := by
  rw [splitEuclideanProduct_inner t u]
  simp only [euclideanProductMap_apply, ContinuousLinearEquiv.apply_symm_apply]

def productOrthonormalBasis (r s : ℕ) :
    OrthonormalBasis (Fin r ⊕ Fin s) ℝ (Euclidean (r + s)) :=
  ((EuclideanSpace.basisFun (Fin r) ℝ).prod (EuclideanSpace.basisFun (Fin s) ℝ)).map
    (splitEuclideanProductL2 r s).symm

theorem split_productOrthonormalBasis_inl (r s : ℕ) (i : Fin r) :
    splitEuclideanProduct r s (productOrthonormalBasis r s (.inl i)) =
      (EuclideanSpace.basisFun (Fin r) ℝ i, 0) := by
  have h := (splitEuclideanProductL2 r s).apply_symm_apply
    (((EuclideanSpace.basisFun (Fin r) ℝ).prod (EuclideanSpace.basisFun (Fin s) ℝ)) (.inl i))
  simpa only [productOrthonormalBasis, OrthonormalBasis.map_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, splitEuclideanProductL2_apply] using congrArg WithLp.ofLp h

theorem split_productOrthonormalBasis_inr (r s : ℕ) (i : Fin s) :
    splitEuclideanProduct r s (productOrthonormalBasis r s (.inr i)) =
      (0, EuclideanSpace.basisFun (Fin s) ℝ i) := by
  have h := (splitEuclideanProductL2 r s).apply_symm_apply
    (((EuclideanSpace.basisFun (Fin r) ℝ).prod (EuclideanSpace.basisFun (Fin s) ℝ)) (.inr i))
  simpa only [productOrthonormalBasis, OrthonormalBasis.map_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inr, Function.comp_apply,
    LinearMap.inr_apply, splitEuclideanProductL2_apply] using congrArg WithLp.ofLp h

theorem euclideanProductMap_normDet {r s t u : ℕ} (f : Euclidean r →ₗ[ℝ] Euclidean t)
    (g : Euclidean s →ₗ[ℝ] Euclidean u) :
    (euclideanProductMap f g).normDet = f.normDet * g.normDet := by
  have hgram : Matrix.gram ℝ (fun i => euclideanProductMap f g (productOrthonormalBasis r s i)) =
      Matrix.fromBlocks
        (Matrix.gram ℝ (fun i => f (EuclideanSpace.basisFun (Fin r) ℝ i))) 0 0
        (Matrix.gram ℝ (fun i => g (EuclideanSpace.basisFun (Fin s) ℝ i))) := by
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.gram_apply, euclideanProductMap_inner,
        split_productOrthonormalBasis_inl, split_productOrthonormalBasis_inr]
  have h := (euclideanProductMap f g).normDet_sq_eq_det_gram (productOrthonormalBasis r s)
  have hf := f.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin r) ℝ)
  have hg := g.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin s) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h hf hg
  rw [hgram, Matrix.det_fromBlocks_zero₂₁, ← hf, ← hg] at h
  have hn := (euclideanProductMap f g).normDet_nonneg
  have hp := mul_nonneg f.normDet_nonneg g.normDet_nonneg
  nlinarith

theorem euclideanProductMap_image {r s t u : ℕ} (f : Euclidean r →ₗ[ℝ] Euclidean t)
    (g : Euclidean s →ₗ[ℝ] Euclidean u) (A : Set (Euclidean r)) (B : Set (Euclidean s)) :
    euclideanProductMap f g '' (splitEuclideanProduct r s ⁻¹' (A ×ˢ B)) =
      splitEuclideanProduct t u ⁻¹' ((f '' A) ×ˢ (g '' B)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (splitEuclideanProduct t u (euclideanProductMap f g x)).1 ∈ f '' A ∧
      (splitEuclideanProduct t u (euclideanProductMap f g x)).2 ∈ g '' B
    rw [euclideanProductMap_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨⟨_, hx.1, rfl⟩, ⟨_, hx.2, rfl⟩⟩
  · rintro ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    refine ⟨(splitEuclideanProduct r s).symm (a, b), ?_, ?_⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply,
        Set.mem_prod] using And.intro ha hb
    · apply (splitEuclideanProduct t u).injective
      simp only [euclideanProductMap_apply, ContinuousLinearEquiv.apply_symm_apply,
        hea, heb, Prod.mk.eta]

theorem euclideanProductMap_image_area {r s t u : ℕ}
    (f : Euclidean r →ₗ[ℝ] Euclidean t) (g : Euclidean s →ₗ[ℝ] Euclidean u)
    (A : Set (Euclidean r)) (B : Set (Euclidean s))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μHE[r + s] (splitEuclideanProduct t u ⁻¹' ((f '' A) ×ˢ (g '' B))) =
      ENNReal.ofReal (f.normDet * g.normDet) * (volume A * volume B) := by
  have h := (euclideanProductMap f g).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (splitEuclideanProduct r s ⁻¹' (A ×ˢ B))
  simpa only [finrank_euclideanSpace_fin, euclideanProductMap_image,
    euclideanProductMap_normDet, splitEuclideanProduct_volume r s A B hA hB] using h

theorem splitEuclideanProduct_preimage_vadd {r s : ℕ}
    (a : Euclidean r) (b : Euclidean s) (A : Set (Euclidean r)) (B : Set (Euclidean s)) :
    splitEuclideanProduct r s ⁻¹' ((a +ᵥ A) ×ˢ (b +ᵥ B)) =
      (splitEuclideanProduct r s).symm (a, b) +ᵥ
        (splitEuclideanProduct r s ⁻¹' (A ×ˢ B)) := by
  ext x
  constructor
  · rintro ⟨⟨a', ha, hea⟩, ⟨b', hb, heb⟩⟩
    refine ⟨(splitEuclideanProduct r s).symm (a', b'), ?_, ?_⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply,
        Set.mem_prod] using And.intro ha hb
    · apply (splitEuclideanProduct r s).injective
      simp only [vadd_eq_add, map_add, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext hea heb
  · rintro ⟨y, hy, rfl⟩
    change (splitEuclideanProduct r s ((splitEuclideanProduct r s).symm (a, b) + y)).1 ∈
        a +ᵥ A ∧
      (splitEuclideanProduct r s ((splitEuclideanProduct r s).symm (a, b) + y)).2 ∈ b +ᵥ B
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    exact ⟨⟨_, hy.1, rfl⟩, ⟨_, hy.2, rfl⟩⟩

theorem simplexFacet_diagonal_eq_vadd (n : ℕ) (i : Fin (n + 1)) :
    simplexFacet (n + 1) none = EuclideanSpace.single i (1 : ℝ) +ᵥ
      (facetEmbedding n i (-1) '' standardSimplex n) := by
  rw [← diagonalFacetChart_image n i]
  change diagonalFacetChart n i '' standardSimplex n =
    (fun x => EuclideanSpace.single i (1 : ℝ) + x) ''
      (facetEmbedding n i (-1) '' standardSimplex n)
  rw [image_image]
  congr 1
  funext x
  exact (diagonalFacetChart_eq n i x).trans (add_comm _ _)

theorem simplexProduct_coordinate_facet_area_left (r s : ℕ) (i : Fin (r + 1)) :
    μHE[r + s] (splitEuclideanProduct (r + 1) s ⁻¹'
      (simplexFacet (r + 1) (some i) ×ˢ standardSimplex s)) =
      ENNReal.ofReal ((1 / (Nat.factorial r : ℝ)) * (1 / (Nat.factorial s : ℝ))) := by
  have h := euclideanProductMap_image_area (facetEmbedding r i 0)
    (LinearMap.id : Euclidean s →ₗ[ℝ] Euclidean s)
    (standardSimplex r) (standardSimplex s)
    (standardSimplex_isCompact r).measurableSet (standardSimplex_isCompact s).measurableSet
  simpa only [facetEmbedding_zero_image, LinearMap.id_coe, Set.image_id,
    facetEmbedding_normDet_zero, LinearMap.normDet_id, one_mul, ENNReal.ofReal_one,
    standardSimplex_volume, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (Nat.factorial r : ℝ))]
    using h

theorem simplexProduct_coordinate_facet_area_right (r s : ℕ) (i : Fin (s + 1)) :
    μHE[r + s] (splitEuclideanProduct r (s + 1) ⁻¹'
      (standardSimplex r ×ˢ simplexFacet (s + 1) (some i))) =
      ENNReal.ofReal ((1 / (Nat.factorial r : ℝ)) * (1 / (Nat.factorial s : ℝ))) := by
  have h := euclideanProductMap_image_area
    (LinearMap.id : Euclidean r →ₗ[ℝ] Euclidean r) (facetEmbedding s i 0)
    (standardSimplex r) (standardSimplex s)
    (standardSimplex_isCompact r).measurableSet (standardSimplex_isCompact s).measurableSet
  simpa only [facetEmbedding_zero_image, LinearMap.id_coe, Set.image_id,
    facetEmbedding_normDet_zero, LinearMap.normDet_id, one_mul, ENNReal.ofReal_one,
    standardSimplex_volume, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (Nat.factorial r : ℝ))]
    using h

theorem simplexProduct_diagonal_facet_area_left (r s : ℕ) :
    μHE[r + s] (splitEuclideanProduct (r + 1) s ⁻¹'
      (simplexFacet (r + 1) none ×ˢ standardSimplex s)) =
      ENNReal.ofReal (Real.sqrt (r + 1) *
        ((1 / (Nat.factorial r : ℝ)) * (1 / (Nat.factorial s : ℝ)))) := by
  let i : Fin (r + 1) := Fin.last r
  rw [simplexFacet_diagonal_eq_vadd r i]
  rw [← zero_vadd (Euclidean s) (standardSimplex s)]
  rw [splitEuclideanProduct_preimage_vadd, measure_vadd]
  have h := euclideanProductMap_image_area (facetEmbedding r i (-1))
    (LinearMap.id : Euclidean s →ₗ[ℝ] Euclidean s)
    (standardSimplex r) (standardSimplex s)
    (standardSimplex_isCompact r).measurableSet (standardSimplex_isCompact s).measurableSet
  simpa only [LinearMap.id_coe, Set.image_id, facetEmbedding_normDet_neg_one,
    LinearMap.normDet_id, mul_one, standardSimplex_volume,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (Nat.factorial r : ℝ)),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] using h

theorem simplexProduct_diagonal_facet_area_right (r s : ℕ) :
    μHE[r + s] (splitEuclideanProduct r (s + 1) ⁻¹'
      (standardSimplex r ×ˢ simplexFacet (s + 1) none)) =
      ENNReal.ofReal (Real.sqrt (s + 1) *
        ((1 / (Nat.factorial r : ℝ)) * (1 / (Nat.factorial s : ℝ)))) := by
  let i : Fin (s + 1) := Fin.last s
  rw [simplexFacet_diagonal_eq_vadd s i]
  rw [← zero_vadd (Euclidean r) (standardSimplex r)]
  rw [splitEuclideanProduct_preimage_vadd, measure_vadd]
  have h := euclideanProductMap_image_area
    (LinearMap.id : Euclidean r →ₗ[ℝ] Euclidean r) (facetEmbedding s i (-1))
    (standardSimplex r) (standardSimplex s)
    (standardSimplex_isCompact r).measurableSet (standardSimplex_isCompact s).measurableSet
  simpa only [LinearMap.id_coe, Set.image_id, facetEmbedding_normDet_neg_one,
    LinearMap.normDet_id, one_mul, standardSimplex_volume,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (Nat.factorial r : ℝ)),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] using h

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductFacetGeometry.lean
namespace OAI

open Set

namespace Paper092

theorem productFacet_inl_eq_preimage (a : Option (Fin 10)) :
    productFacet (.inl a) = splitBlocks ⁻¹' (simplexFacet 10 a ×ˢ standardSimplex 10) := by
  ext x
  change ((firstBlock x ∈ standardSimplex 10 ∧ secondBlock x ∈ standardSimplex 10) ∧
    simplexCoordinates (firstBlock x) a = 0) ↔
      ((firstBlock x ∈ standardSimplex 10 ∧ simplexCoordinates (firstBlock x) a = 0) ∧
        secondBlock x ∈ standardSimplex 10)
  exact ⟨fun ⟨⟨hx, hy⟩, ha⟩ => ⟨⟨hx, ha⟩, hy⟩,
    fun ⟨⟨hx, ha⟩, hy⟩ => ⟨⟨hx, hy⟩, ha⟩⟩

theorem productFacet_inr_eq_preimage (a : Option (Fin 10)) :
    productFacet (.inr a) = splitBlocks ⁻¹' (standardSimplex 10 ×ˢ simplexFacet 10 a) := by
  ext x
  change ((firstBlock x ∈ standardSimplex 10 ∧ secondBlock x ∈ standardSimplex 10) ∧
    simplexCoordinates (secondBlock x) a = 0) ↔
      (firstBlock x ∈ standardSimplex 10 ∧
        (secondBlock x ∈ standardSimplex 10 ∧ simplexCoordinates (secondBlock x) a = 0))
  exact and_assoc

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductFacetAreaValues.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Paper092

theorem splitEuclideanProduct_ten_ten : splitEuclideanProduct 10 10 = splitBlocks := rfl

theorem productFacet_inl_some_area (i : Fin 10) :
    μHE[19] (productFacet (.inl (some i))) =
      ENNReal.ofReal (1 / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ))) := by
  rw [productFacet_inl_eq_preimage, ← splitEuclideanProduct_ten_ten]
  rw [simplexProduct_coordinate_facet_area_left 9 10 i]
  congr 1
  simp only [one_div, mul_inv_rev]
  ring

theorem productFacet_inr_some_area (i : Fin 10) :
    μHE[19] (productFacet (.inr (some i))) =
      ENNReal.ofReal (1 / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ))) := by
  rw [productFacet_inr_eq_preimage, ← splitEuclideanProduct_ten_ten]
  rw [simplexProduct_coordinate_facet_area_right 10 9 i]
  congr 1
  simp only [one_div, mul_inv_rev]

theorem productFacet_inl_none_area :
    μHE[19] (productFacet (.inl none)) =
      ENNReal.ofReal (Real.sqrt 10 / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ))) := by
  rw [productFacet_inl_eq_preimage, ← splitEuclideanProduct_ten_ten]
  rw [simplexProduct_diagonal_facet_area_left 9 10]
  congr 1
  norm_num only [Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  ring

theorem productFacet_inr_none_area :
    μHE[19] (productFacet (.inr none)) =
      ENNReal.ofReal (Real.sqrt 10 / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ))) := by
  rw [productFacet_inr_eq_preimage, ← splitEuclideanProduct_ten_ten]
  rw [simplexProduct_diagonal_facet_area_right 10 9]
  congr 1
  norm_num only [Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  ring

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/Translation.lean
namespace OAI

open Set MeasureTheory
open scoped Pointwise

namespace Paper092

theorem projectionVolume_vadd {n : ℕ} (K : Set (Euclidean n)) (v u : Euclidean n) :
    projectionVolume (v +ᵥ K) u = projectionVolume K u := by
  unfold projectionVolume
  let p := (normalHyperplane u).orthogonalProjectionOnto
  have himage : p '' (v +ᵥ K) = p v +ᵥ (p '' K) := by
    change p '' ((fun x => v + x) '' K) = (fun y => p v + y) '' (p '' K)
    simp only [image_image, map_add]
  rw [himage, measure_vadd]

theorem brightness_vadd {n : ℕ} (K : Set (Euclidean n)) (v u : Euclidean n) :
    brightness (v +ᵥ K) u = brightness K u := by
  simp only [brightness, projectionVolume_vadd]

theorem projectionBody_vadd {n : ℕ} (K : Set (Euclidean n)) (v : Euclidean n) :
    projectionBody (v +ᵥ K) = projectionBody K := by
  ext y
  simp only [projectionBody, mem_ofPred_eq, brightness_vadd]

theorem normalizedProjectionVolume_vadd {n : ℕ} (K : Set (Euclidean n))
    (v : Euclidean n) :
    normalizedProjectionVolume (v +ᵥ K) = normalizedProjectionVolume K := by
  simp only [normalizedProjectionVolume, projectionBody_vadd, measure_vadd]

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/Brightness.lean
namespace OAI

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Paper092

theorem normalHyperplane_smul {n : ℕ} (u : Euclidean n) {c : ℝ} (hc : c ≠ 0) :
    normalHyperplane (c • u) = normalHyperplane u := by
  unfold normalHyperplane
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

theorem projectionVolume_smul {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n)
    {c : ℝ} (hc : c ≠ 0) : projectionVolume K (c • u) = projectionVolume K u := by
  exact congrArg (fun V : Submodule ℝ (Euclidean n) =>
    (volume : Measure V) (V.orthogonalProjectionOnto '' K)) (normalHyperplane_smul u hc)

theorem brightness_smul {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) (c : ℝ) :
    brightness K (c • u) = |c| * brightness K u := by
  by_cases hc : c = 0
  · simp [hc, brightness]
  · rw [brightness, projectionVolume_smul K u hc, norm_smul, Real.norm_eq_abs, brightness]
    ring

theorem brightness_neg {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) :
    brightness K (-u) = brightness K u := by
  simpa using brightness_smul K u (-1)

theorem brightness_nonneg {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) :
    0 ≤ brightness K u := mul_nonneg (norm_nonneg u) ENNReal.toReal_nonneg

theorem zero_mem_projectionBody {n : ℕ} (K : Set (Euclidean n)) :
    0 ∈ projectionBody K := by
  intro u
  simpa using brightness_nonneg K u

theorem neg_mem_projectionBody_iff {n : ℕ} (K : Set (Euclidean n)) (y : Euclidean n) :
    -y ∈ projectionBody K ↔ y ∈ projectionBody K := by
  constructor
  · intro h u
    simpa [brightness_neg] using h (-u)
  · intro h u
    simpa [brightness_neg] using h (-u)

theorem projectionBody_neg_eq {n : ℕ} (K : Set (Euclidean n)) :
    -projectionBody K = projectionBody K := by
  ext y
  simp [neg_mem_projectionBody_iff]

theorem projectionVolume_lt_top {n : ℕ} {K : Set (Euclidean n)} (hK : IsCompact K)
    (u : Euclidean n) : projectionVolume K u < ⊤ := by
  exact (hK.image (normalHyperplane u).orthogonalProjectionOnto.continuous).measure_lt_top

theorem projectionVolume_mono {n : ℕ} {A B : Set (Euclidean n)} (h : A ⊆ B)
    (u : Euclidean n) : projectionVolume A u ≤ projectionVolume B u :=
  measure_mono (image_mono h)

theorem brightness_mono {n : ℕ} {A B : Set (Euclidean n)} (h : A ⊆ B)
    (hB : IsCompact B) (u : Euclidean n) : brightness A u ≤ brightness B u :=
  mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (projectionVolume_lt_top hB u).ne (projectionVolume_mono h u))
    (norm_nonneg u)

theorem projectionBody_mono {n : ℕ} {A B : Set (Euclidean n)} (h : A ⊆ B)
    (hB : IsCompact B) : projectionBody A ⊆ projectionBody B :=
  fun _ hy u => (hy u).trans (brightness_mono h hB u)

theorem projectionBody_isClosed {n : ℕ} (K : Set (Euclidean n)) :
    IsClosed (projectionBody K) := by
  rw [projectionBody, ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le (innerSL ℝ u).continuous continuous_const

theorem projectionBody_convex {n : ℕ} (K : Set (Euclidean n)) :
    Convex ℝ (projectionBody K) := by
  rw [projectionBody, ofPred_forall]
  exact convex_iInter fun u => (convex_Iic (brightness K u)).linear_preimage (innerSL ℝ u).toLinearMap

theorem projectionBody_norm_le {n : ℕ} (K : Set (Euclidean n))
    {y : Euclidean n} (hy : y ∈ projectionBody K) :
    ‖y‖ ≤ ∑ i : Fin n, brightness K (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ‖y‖ = ‖∑ i : Fin n, inner ℝ (b i) y • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i : Fin n, ‖inner ℝ (b i) y • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |inner ℝ (b i) y| := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, brightness K (b i) := by
      apply Finset.sum_le_sum
      intro i _
      apply abs_le.mpr
      constructor
      · have h := hy (-b i)
        simpa [brightness_neg] using neg_le_neg h
      · exact hy (b i)

theorem projectionBody_isCompact {n : ℕ} (K : Set (Euclidean n)) :
    IsCompact (projectionBody K) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨projectionBody_isClosed K, isBounded_iff_forall_norm_le.mpr ?_⟩
  exact ⟨_, fun _ hy => projectionBody_norm_le K hy⟩

theorem projectionVolume_body_smul {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n)
    (hu : u ≠ 0) (c : ℝ) :
    projectionVolume (c • K) u = ENNReal.ofReal (|c| ^ (n - 1)) * projectionVolume K u := by
  unfold projectionVolume
  rw [image_smul_comm _ c K (fun x => map_smul _ c x),
    Measure.addHaar_smul, normalHyperplane_finrank u hu, abs_pow]

theorem brightness_body_smul {n : ℕ} (K : Set (Euclidean n)) (u : Euclidean n) (c : ℝ) :
    brightness (c • K) u = |c| ^ (n - 1) * brightness K u := by
  by_cases hu : u = 0
  · simp [hu, brightness]
  · rw [brightness, projectionVolume_body_smul K u hu c, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg c) _), brightness]
    ring

theorem projectionBody_body_smul {n : ℕ} (K : Set (Euclidean n)) (c : ℝ) (hc : c ≠ 0) :
    projectionBody (c • K) = |c| ^ (n - 1) • projectionBody K := by
  have hq : 0 < |c| ^ (n - 1) := pow_pos (abs_pos.mpr hc) _
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hq.ne']
  constructor
  · intro h u
    have hh := mul_le_mul_of_nonneg_left (h u) (inv_nonneg.mpr hq.le)
    simpa [brightness_body_smul, inner_smul_right, mul_assoc, hq.ne'] using hh
  · intro h u
    have hh := mul_le_mul_of_nonneg_left (h u) hq.le
    simpa [brightness_body_smul, inner_smul_right, mul_assoc, hq.ne'] using hh

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProjectionJacobian.lean
namespace OAI

universe uι

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Paper092

noncomputable def hyperplaneProjection {n : ℕ} (u v : Euclidean n) :
    normalHyperplane v →ₗ[ℝ] Euclidean n :=
  (normalHyperplane u).starProjection.toLinearMap.comp (normalHyperplane v).subtype

lemma normal_starProjection_unit {n : ℕ} (u x : Euclidean n) (hu : ‖u‖ = 1) :
    (normalHyperplane u).starProjection x = x - ⟪u, x⟫ • u := by
  simp only [normalHyperplane, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hu]

lemma det_one_sub_outer {ι : Type uι} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (1 - Matrix.vecMulVec a a).det = 1 - ∑ i, a i ^ 2 := by
  rw [Matrix.vecMulVec_eq Unit,
    Matrix.det_one_sub_mul_comm, Matrix.det_unique]
  simp [Matrix.replicateRow_mul_replicateCol_apply, dotProduct, pow_two]
theorem hyperplaneProjection_normDet {n : ℕ} (u v : Euclidean n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (hyperplaneProjection u v).normDet = |⟪u, v⟫| := by
  let b := stdOrthonormalBasis ℝ (normalHyperplane v)
  let a := fun i => ⟪u, (b i : Euclidean n)⟫
  have hgram : Matrix.gram ℝ (fun i => hyperplaneProjection u v (b i)) =
      1 - Matrix.vecMulVec a a := by
    ext i j
    change ⟪(normalHyperplane u).starProjection (b i),
      (normalHyperplane u).starProjection (b j)⟫ = _
    rw [normal_starProjection_unit _ _ hu, normal_starProjection_unit _ _ hu]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply]
    have hb : ⟪(b i : Euclidean n), (b j : Euclidean n)⟫ = if i = j then 1 else 0 :=
      b.inner_eq_ite i j
    rw [hb]
    dsimp [a]
    simp only [real_inner_comm (b i : Euclidean n) u]
    ring
  have hsum : (∑ i, a i ^ 2) = 1 - ⟪u, v⟫ ^ 2 := by
    have h := b.sum_sq_inner_left ((normalHyperplane v).orthogonalProjectionOnto u)
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
    change (∑ i, a i ^ 2) = ‖(normalHyperplane v).orthogonalProjectionOnto u‖ ^ 2 at h
    rw [h]
    change ‖(normalHyperplane v).starProjection u‖ ^ 2 = _
    rw [normal_starProjection_unit _ _ hv, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
    rw [real_inner_comm v u]
    ring
  have hsq := (hyperplaneProjection u v).normDet_sq_eq_det_gram b
  rw [hgram, det_one_sub_outer, hsum] at hsq
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  have hn := (hyperplaneProjection u v).normDet_nonneg
  have ha := abs_nonneg ⟪u, v⟫
  nlinarith [sq_abs ⟪u, v⟫]

theorem volume_project_hyperplane {n : ℕ} (u v : Euclidean n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (S : Set (normalHyperplane v)) :
    (volume : Measure (normalHyperplane u))
      ((normalHyperplane u).orthogonalProjectionOnto ''
        ((fun x : normalHyperplane v => (x : Euclidean n)) '' S)) =
      ENNReal.ofReal |⟪u, v⟫| * (volume : Measure (normalHyperplane v)) S := by
  let f : normalHyperplane v →ₗ[ℝ] normalHyperplane u :=
    (normalHyperplane u).orthogonalProjectionOnto.toLinearMap.comp
      (normalHyperplane v).subtype
  have hf : f.normDet = (hyperplaneProjection u v).normDet := by
    have hp : ∀ x, hyperplaneProjection u v x ∈ normalHyperplane u := by
      intro x
      exact ((normalHyperplane u).orthogonalProjectionOnto (x : Euclidean n)).property
    have he : f = (hyperplaneProjection u v).codRestrict (normalHyperplane u) hp := by
      ext x
      rfl
    rw [he]
    exact LinearMap.normDet_codRestrict hp
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hrank : Module.finrank ℝ (normalHyperplane v) =
      Module.finrank ℝ (normalHyperplane u) := by
    rw [normalHyperplane_finrank v hv0, normalHyperplane_finrank u hu0]
  have h := f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume S
  rw [hrank, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    hf, hyperplaneProjection_normDet u v hu hv] at h
  have himage : f '' S = (normalHyperplane u).orthogonalProjectionOnto ''
      ((fun x : normalHyperplane v => (x : Euclidean n)) '' S) := by
    rw [Set.image_image]
    rfl
  rw [himage] at h
  exact h

theorem projectionVolume_of_subset_affine_hyperplane {n : ℕ} (u v : Euclidean n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (c : ℝ) (S : Set (Euclidean n))
    (hS : ∀ x ∈ S, ⟪v, x⟫ = c) :
    projectionVolume S u = ENNReal.ofReal |⟪u, v⟫| * μHE[n - 1] S := by
  let T : Set (Euclidean n) := ((-c) • v) +ᵥ S
  have hT : T ⊆ (normalHyperplane v : Set (Euclidean n)) := by
    rintro x ⟨y, hy, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪v, (-c) • v + y⟫ = 0
    simp [inner_add_right, inner_smul_right, hv, hS y hy]
  let Q : Set (normalHyperplane v) := {x | (x : Euclidean n) ∈ T}
  have hQ : (fun x : normalHyperplane v => (x : Euclidean n)) '' Q = T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hT hx⟩, hx, rfl⟩
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hQV : (volume : Measure (normalHyperplane v)) Q = μHE[n - 1] S := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      normalHyperplane_finrank v hv0]
    have h := (isometry_subtype_coe : Isometry
      (fun x : normalHyperplane v => (x : Euclidean n))).euclideanHausdorffMeasure_image
      (d := n - 1) Q
    have hQ' : (Subtype.val : normalHyperplane v → Euclidean n) '' Q = T := hQ
    calc
      (μHE[n - 1] : Measure (normalHyperplane v)) Q =
          (μHE[n - 1] : Measure (Euclidean n)) (Subtype.val '' Q) := h.symm
      _ = (μHE[n - 1] : Measure (Euclidean n)) T :=
        congrArg (fun A : Set (Euclidean n) => (μHE[n - 1] : Measure (Euclidean n)) A) hQ'
      _ = (μHE[n - 1] : Measure (Euclidean n)) S :=
        measure_vadd (μHE[n - 1] : Measure (Euclidean n)) ((-c) • v) S
  have h := volume_project_hyperplane u v hu hv Q
  rw [hQ, hQV] at h
  change projectionVolume T u = _ at h
  simpa only [T, projectionVolume_vadd] using h

theorem brightness_of_subset_affine_hyperplane {n : ℕ} (u v : Euclidean n)
    (hv : ‖v‖ = 1) (c : ℝ) (S : Set (Euclidean n))
    (hS : ∀ x ∈ S, ⟪v, x⟫ = c) :
    brightness S u = |⟪u, v⟫| * (μHE[n - 1] S).toReal := by
  by_cases hu : u = 0
  · simp [hu, brightness]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
    simp [norm_smul, hn.ne']
  have h := projectionVolume_of_subset_affine_hyperplane
    (‖u‖⁻¹ • u) v hunit hv c S hS
  rw [projectionVolume_smul S u (inv_ne_zero hn.ne')] at h
  rw [brightness, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  simp only [real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hn]
  field_simp

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductBrightness.lean
namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Paper092

theorem productFacet_brightness (a : ProductFacetIndex) (u : Euclidean 20) :
    brightness (productFacet a) u =
      |productVelocity u a| / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ)) := by
  have hsqrt : 0 < Real.sqrt (10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  cases a with
  | inl a =>
    cases a with
    | none =>
      have hn : ‖liftFirst (diagonalUnitNormal 10)‖ = 1 := by
        rw [liftFirst_norm]
        exact diagonalUnitNormal_norm 10 (by norm_num)
      rw [brightness_of_subset_affine_hyperplane u (liftFirst (diagonalUnitNormal 10))
        hn (Real.sqrt 10)⁻¹ _ productFacet_left_diagonal_plane]
      rw [show 20 - 1 = 19 by rfl, productFacet_inl_none_area,
        ENNReal.toReal_ofReal (by positivity), inner_liftFirst, inner_diagonalUnitNormal]
      simp only [productVelocity, simplexVelocity, abs_neg, abs_div, Nat.cast_ofNat,
        abs_of_pos hsqrt]
      field_simp
    | some i =>
      have hn : ‖liftFirst (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
        rw [liftFirst_norm, coordinate_normal_norm]
      rw [brightness_of_subset_affine_hyperplane u (liftFirst (EuclideanSpace.single i 1))
        hn 0 _ (productFacet_left_coordinate_plane i)]
      rw [show 20 - 1 = 19 by rfl, productFacet_inl_some_area,
        ENNReal.toReal_ofReal (by positivity)]
      simp [inner_liftFirst, EuclideanSpace.inner_single_right, productVelocity,
        simplexVelocity, div_eq_mul_inv]
  | inr a =>
    cases a with
    | none =>
      have hn : ‖liftSecond (diagonalUnitNormal 10)‖ = 1 := by
        rw [liftSecond_norm]
        exact diagonalUnitNormal_norm 10 (by norm_num)
      rw [brightness_of_subset_affine_hyperplane u (liftSecond (diagonalUnitNormal 10))
        hn (Real.sqrt 10)⁻¹ _ productFacet_right_diagonal_plane]
      rw [show 20 - 1 = 19 by rfl, productFacet_inr_none_area,
        ENNReal.toReal_ofReal (by positivity), inner_liftSecond, inner_diagonalUnitNormal]
      simp only [productVelocity, simplexVelocity, abs_neg, abs_div, Nat.cast_ofNat,
        abs_of_pos hsqrt]
      field_simp
    | some i =>
      have hn : ‖liftSecond (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
        rw [liftSecond_norm, coordinate_normal_norm]
      rw [brightness_of_subset_affine_hyperplane u (liftSecond (EuclideanSpace.single i 1))
        hn 0 _ (productFacet_right_coordinate_plane i)]
      rw [show 20 - 1 = 19 by rfl, productFacet_inr_some_area,
        ENNReal.toReal_ofReal (by positivity)]
      simp [inner_liftSecond, EuclideanSpace.inner_single_right, productVelocity,
        simplexVelocity, div_eq_mul_inv]

theorem productWitness_brightness (u : Euclidean 20) :
    brightness productWitness u =
      ((∑ i, |firstBlock u i|) + |∑ i, firstBlock u i| +
        (∑ i, |secondBlock u i|) + |∑ i, secondBlock u i|) /
          (2 * (Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ)) := by
  by_cases hu : u = 0
  · simp [hu, brightness, firstBlock, secondBlock]
  calc
    brightness productWitness u =
        ∑ a : {a : ProductFacetIndex // productVelocity u a < 0},
          brightness (productFacet a.val) u := by
      rw [brightness_product_eq_front_sum u hu, Finset.mul_sum]
      rfl
    _ = ∑ a : {a : ProductFacetIndex // productVelocity u a < 0},
          -productVelocity u a.val / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [productFacet_brightness, abs_of_neg a.property]
    _ = (∑ a : {a : ProductFacetIndex // productVelocity u a < 0},
          -productVelocity u a.val) / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ)) := by
      rw [Finset.sum_div]
    _ = ((∑ i, |firstBlock u i|) + |∑ i, firstBlock u i| +
        (∑ i, |secondBlock u i|) + |∑ i, secondBlock u i|) /
          (2 * (Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ)) := by
      rw [product_front_coefficient]
      ring

end Paper092

end

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SupportGeometry.lean
namespace OAI

universe uE uF uι uH

open Set
open scoped Pointwise

namespace Paper092.SupportGeometry

variable {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def support (K : Set E) (f : E →L[ℝ] ℝ) : ℝ := sSup (f '' K)

theorem le_support {K : Set E} (hK : IsCompact K) (f : E →L[ℝ] ℝ)
    {x : E} (hx : x ∈ K) : f x ≤ support K f :=
  le_csSup (hK.image f.continuous).bddAbove (mem_image_of_mem f hx)

theorem support_le {K : Set E} (hK : K.Nonempty) (f : E →L[ℝ] ℝ)
    {a : ℝ} (ha : ∀ x ∈ K, f x ≤ a) : support K f ≤ a :=
  csSup_le (hK.image f) (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx)

theorem exists_support {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (f : E →L[ℝ] ℝ) : ∃ x ∈ K, f x = support K f :=
  (hK.image f.continuous).sSup_mem (hne.image f)

theorem support_add {A B : Set E} (hA : IsCompact A) (hneA : A.Nonempty)
    (hB : IsCompact B) (hneB : B.Nonempty) (f : E →L[ℝ] ℝ) :
    support (A + B) f = support A f + support B f := by
  unfold support
  rw [image_add]
  exact csSup_add (hneA.image f) (hA.image f.continuous).bddAbove
    (hneB.image f) (hB.image f.continuous).bddAbove

theorem support_smul (K : Set E) (f : E →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    support (c • K) f = c * support K f := by
  unfold support
  rw [image_smul_comm f c K (fun x => f.map_smul c x), Real.sSup_smul_of_nonneg hc]
  rfl

theorem support_prod {A : Set E} {B : Set F} (hA : IsCompact A) (hneA : A.Nonempty)
    (hB : IsCompact B) (hneB : B.Nonempty) (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) :
    support (A ×ˢ B) (f.coprod g) = support A f + support B g := by
  unfold support
  have himage : f.coprod g '' (A ×ˢ B) = f '' A + g '' B := by
    change (fun x : E × F => f x.1 + g x.2) '' (A ×ˢ B) = _
    rw [image_prod (fun x y => f x + g y), ← image2_add,
      image2_image_left, image2_image_right]
  rw [himage]
  exact csSup_add (hneA.image f) (hA.image f.continuous).bddAbove
    (hneB.image g) (hB.image g.continuous).bddAbove

theorem support_sum {ι : Type uι} (s : Finset ι) (K : ι → Set E)
    (hK : ∀ i ∈ s, IsCompact (K i)) (hne : ∀ i ∈ s, (K i).Nonempty)
    (f : E →L[ℝ] ℝ) : support (∑ i ∈ s, K i) f = ∑ i ∈ s, support (K i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [support]
  | @insert i s hi ih =>
    have hKs : ∀ j ∈ s, IsCompact (K j) := fun j hj => hK j (Finset.mem_insert_of_mem hj)
    have hnes : ∀ j ∈ s, (K j).Nonempty := fun j hj => hne j (Finset.mem_insert_of_mem hj)
    have hcompact : IsCompact (∑ j ∈ s, K j) :=
      Finset.sum_induction K IsCompact (fun _ _ ha hb => ha.add hb)
        isCompact_singleton hKs
    have hnonempty : (∑ j ∈ s, K j).Nonempty :=
      Finset.sum_induction K Set.Nonempty (fun _ _ ha hb => ha.add hb)
        (singleton_nonempty 0) hnes
    rw [Finset.sum_insert hi,
      support_add (hK i (Finset.mem_insert_self i s)) (hne i (Finset.mem_insert_self i s))
        hcompact hnonempty, ih hKs hnes, Finset.sum_insert hi]

theorem mem_iff_le_support {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {x : E} :
    x ∈ K ↔ ∀ f : E →L[ℝ] ℝ, f x ≤ support K f := by
  refine ⟨fun hx f => le_support hK f hx, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point hconv hK.isClosed hx
  exact (hux.trans_le ((h f).trans (support_le hne f fun y hy => (hu y hy).le))).false

theorem eq_of_support_eq {A B : Set E} (hA : IsCompact A) (hneA : A.Nonempty)
    (hconvA : Convex ℝ A) (hB : IsCompact B) (hneB : B.Nonempty)
    (hconvB : Convex ℝ B) (h : ∀ f : E →L[ℝ] ℝ, support A f = support B f) : A = B := by
  ext x
  simp only [mem_iff_le_support hA hneA hconvA, mem_iff_le_support hB hneB hconvB, h]

theorem isCompact_segment (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem support_segment (x y : E) (f : E →L[ℝ] ℝ) :
    support (segment ℝ x y) f = max (f x) (f y) := by
  unfold support
  rw [show f '' segment ℝ x y = segment ℝ (f x) (f y) from
    image_segment ℝ f.toLinearMap.toAffineMap x y]
  rw [segment_eq_Icc', csSup_Icc (min_le_max)]

theorem support_centered_segment (v : E) (f : E →L[ℝ] ℝ) :
    support (segment ℝ (-(1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v)) f = |f v| / 2 := by
  simp only [support_segment, map_smul, smul_eq_mul, neg_mul]
  rw [max_comm, ← abs_eq_max_neg, abs_mul]
  norm_num
  ring

theorem support_sum_centered_segments {ι : Type uι} (s : Finset ι) (v : ι → E)
    (f : E →L[ℝ] ℝ) :
    support (∑ i ∈ s, segment ℝ (-(1 / 2 : ℝ) • v i) ((1 / 2 : ℝ) • v i)) f =
      (1 / 2 : ℝ) * ∑ i ∈ s, |f (v i)| := by
  rw [support_sum s _ (fun _ _ => isCompact_segment _ _)
    (fun _ _ => ⟨_, left_mem_segment ℝ _ _⟩)]
  simp_rw [support_centered_segment, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

theorem eq_sum_centered_segments_iff {ι : Type uι} {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) (hconv : Convex ℝ K) (s : Finset ι) (v : ι → E) :
    K = ∑ i ∈ s, segment ℝ (-(1 / 2 : ℝ) • v i) ((1 / 2 : ℝ) • v i) ↔
      ∀ f : E →L[ℝ] ℝ, support K f = (1 / 2 : ℝ) * ∑ i ∈ s, |f (v i)| := by
  constructor
  · intro h f
    rw [h, support_sum_centered_segments]
  · intro h
    apply eq_of_support_eq hK hne hconv
    · exact Finset.sum_induction _ IsCompact (fun _ _ ha hb => ha.add hb)
        isCompact_singleton (fun _ _ => isCompact_segment _ _)
    · exact Finset.sum_induction _ Set.Nonempty (fun _ _ ha hb => ha.add hb)
        (singleton_nonempty 0) (fun _ _ => ⟨_, left_mem_segment ℝ _ _⟩)
    · exact Finset.sum_induction _ (Convex ℝ) (fun _ _ ha hb => ha.add hb)
        (convex_singleton 0) (fun _ _ => convex_segment _ _)
    · intro f
      rw [h f, support_sum_centered_segments]

section InnerProduct

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem mem_iff_inner_le_support {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {x : H} :
    x ∈ K ↔ ∀ u : H, inner ℝ u x ≤ support K (innerSL ℝ u) := by
  rw [mem_iff_le_support hK hne hconv]
  constructor
  · intro h u
    exact h (innerSL ℝ u)
  · intro h f
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
    exact h u

theorem halfSpaces_eq_of_eq_support {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) (p : H → ℝ) (hp : ∀ u, p u = support K (innerSL ℝ u)) :
    {x | ∀ u : H, inner ℝ u x ≤ p u} = K := by
  ext x
  simp_rw [mem_ofPred_eq, hp]
  exact (mem_iff_inner_le_support hK hne hconv).symm

theorem eq_of_inner_support_eq {A B : Set H} (hA : IsCompact A) (hneA : A.Nonempty)
    (hconvA : Convex ℝ A) (hB : IsCompact B) (hneB : B.Nonempty)
    (hconvB : Convex ℝ B)
    (h : ∀ u : H, support A (innerSL ℝ u) = support B (innerSL ℝ u)) : A = B := by
  ext x
  simp only [mem_iff_inner_le_support hA hneA hconvA,
    mem_iff_inner_le_support hB hneB hconvB, h]

end InnerProduct

end Paper092.SupportGeometry

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/Extrusion.lean
namespace OAI

universe uι

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace Paper092

variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

def unitCube (ι : Type uι) : Set (ι → ℝ) := Icc 0 1

def extrusionCell (i : ι) : Set (ι → ℝ) :=
  {x | (1 ≤ x i ∧ x i ≤ 2) ∧ ∀ j, j ≠ i → x i - 1 ≤ x j ∧ x j ≤ x i}

def shearMatrix (i : ι) : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ).updateCol i (fun _ => 1)

theorem det_shearMatrix (i : ι) : (shearMatrix i).det = 1 := by
  simpa [shearMatrix, Matrix.one_apply] using
    Matrix.det_updateCol_sum (1 : Matrix ι ι ℝ) i (fun _ => (1 : ℝ))

def cellMap (i : ι) (x : ι → ℝ) : ι → ℝ :=
  fun j => if j = i then 1 + x i else x i + x j

omit [Fintype ι] in
theorem cellMap_mem_iff (i : ι) (x : ι → ℝ) :
    cellMap i x ∈ extrusionCell i ↔ x ∈ unitCube ι := by
  simp only [extrusionCell, cellMap, unitCube, mem_ofPred_eq, mem_Icc, Pi.le_def,
    Pi.zero_apply, Pi.one_apply, ite_true]
  constructor
  · rintro ⟨hi, h⟩
    constructor <;> intro j
    · by_cases hj : j = i
      · subst j; linarith
      · have := h j hj
        simp only [ite_eq_right hj] at this
        linarith
    · by_cases hj : j = i
      · subst j; linarith
      · have := h j hj
        simp only [ite_eq_right hj] at this
        linarith
  · rintro ⟨h0, h1⟩
    refine ⟨⟨by linarith [h0 i], by linarith [h1 i]⟩, ?_⟩
    intro j hj
    simp only [ite_eq_right hj]
    constructor <;> linarith [h0 j, h1 j]

theorem cellMap_eq_matrix (i : ι) (x : ι → ℝ) :
    cellMap i x = Pi.single i 1 + Matrix.toLin' (shearMatrix i) x := by
  funext j
  simp only [cellMap, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    shearMatrix, Matrix.updateCol_apply, Matrix.one_apply]
  by_cases hj : j = i
  · subst j
    have hsum : ∀ k : ι,
        (if k = i then 1 else if i = k then 1 else 0) * x k =
          if k = i then x k else 0 := by
      intro k
      by_cases hk : k = i
      · subst k; simp
      · simp [hk, Ne.symm hk]
    simp_rw [hsum]
    simp
  · have hsum : ∀ k : ι,
        (if k = i then 1 else if j = k then 1 else 0) * x k =
          (if k = i then x i else 0) + (if k = j then x j else 0) := by
      intro k
      by_cases hki : k = i
      · subst k; simp [Ne.symm hj]
      · by_cases hkj : k = j
        · subst k; simp [hj]
        · simp [hki, hkj, Ne.symm hkj]
    simp_rw [hsum]
    simp [hj, Finset.sum_add_distrib]

theorem cellMap_measurePreserving (i : ι) :
    MeasurePreserving (cellMap i) volume volume := by
  have hs : MeasurePreserving (Matrix.toLin' (shearMatrix i)) volume volume := by
    refine ⟨(Matrix.toLin' (shearMatrix i)).continuous_of_finiteDimensional.measurable, ?_⟩
    simpa [det_shearMatrix] using
      Real.map_matrix_volume_pi_eq_smul_volume_pi
        (M := shearMatrix i) (by rw [det_shearMatrix]; norm_num)
  have h := (measurePreserving_add_left (volume : Measure (ι → ℝ)) (Pi.single i 1)).comp hs
  simpa only [Function.comp_def, ← cellMap_eq_matrix] using h

omit [DecidableEq ι] in
theorem extrusionCell_measurable (i : ι) : MeasurableSet (extrusionCell i) := by
  simp only [extrusionCell, ofPred_and, ofPred_forall]
  exact ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_le ((measurable_pi_apply i).sub measurable_const)
        (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)))

omit [DecidableEq ι] in
theorem unitCube_volume : volume (unitCube ι) = 1 := by
  simp [unitCube, Real.volume_Icc_pi]

theorem extrusionCell_volume (i : ι) : volume (extrusionCell i) = 1 := by
  have hpre : cellMap i ⁻¹' extrusionCell i = unitCube ι :=
    Set.ext (cellMap_mem_iff i)
  rw [← (cellMap_measurePreserving i).measure_preimage
    (extrusionCell_measurable i).nullMeasurableSet, hpre, unitCube_volume]

omit [DecidableEq ι] in
theorem coordinate_eq_null (i : ι) (c : ℝ) :
    volume {x : ι → ℝ | x i = c} = 0 := by
  simpa [volume_pi] using Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i c

theorem coordinates_eq_null (i j : ι) (hij : i ≠ j) :
    volume {x : ι → ℝ | x i = x j} = 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hz : f (Pi.single i 1) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [h]
      exact Submodule.mem_top
    simp [f, Ne.symm hij] at hz
  have hset : {x : ι → ℝ | x i = x j} = (LinearMap.ker f : Set (ι → ℝ)) := by
    ext x
    change x i = x j ↔ x i - x j = 0
    exact sub_eq_zero.symm
  rw [hset]
  exact Measure.addHaar_submodule (volume : Measure (ι → ℝ)) (LinearMap.ker f) hker

omit [DecidableEq ι] in
theorem cube_cell_aedisjoint (i : ι) :
    AEDisjoint volume (unitCube ι) (extrusionCell i) := by
  apply measure_mono_null _ (coordinate_eq_null i 1)
  rintro x ⟨hx, hi⟩
  exact le_antisymm (hx.2 i) hi.1.1

theorem cells_aedisjoint : Pairwise (fun i j : ι =>
    AEDisjoint volume (extrusionCell i) (extrusionCell j)) := by
  intro i j hij
  apply measure_mono_null _ (coordinates_eq_null i j hij)
  rintro x ⟨hi, hj⟩
  exact le_antisymm (hj.2 i hij).2 (hi.2 j hij.symm).2

theorem cube_add_diagonal_eq_union [Nonempty ι] :
    unitCube ι + segment ℝ (0 : ι → ℝ) 1 =
      unitCube ι ∪ ⋃ i, extrusionCell i := by
  ext x
  constructor
  · rintro ⟨q, hq, z, hz, rfl⟩
    change (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ 1) at hq
    rw [segment_eq_image] at hz
    rcases hz with ⟨t, ht, rfl⟩
    simp only [smul_zero, zero_add]
    by_cases hmax : ∀ i, q i + t ≤ 1
    · left
      constructor <;> intro i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
        exact add_nonneg (hq.1 i) ht.1
      · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
          using hmax i
    · right
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
      refine mem_iUnion.mpr ⟨i, ?_⟩
      push Not at hmax
      obtain ⟨j, hj⟩ := hmax
      have hji := hi j (Finset.mem_univ j)
      constructor
      · constructor
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
          linarith [hq.2 i, ht.2]
      · intro k _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
        constructor
        · linarith [hq.2 i, hq.1 k]
        · linarith [hi k (Finset.mem_univ k)]
  · rintro (hx | hx)
    · exact ⟨x, hx, 0, left_mem_segment ℝ _ _, add_zero x⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine ⟨fun j => x j - (x i - 1), ?_, (x i - 1) • (1 : ι → ℝ), ?_, ?_⟩
      · constructor <;> intro j
        · change 0 ≤ x j - (x i - 1)
          by_cases hj : j = i
          · subst j; linarith
          · linarith [(hi.2 j hj).1]
        · change x j - (x i - 1) ≤ 1
          by_cases hj : j = i
          · subst j; linarith
          · linarith [(hi.2 j hj).2]
      · rw [segment_eq_image]
        refine ⟨x i - 1, ⟨by linarith [hi.1.1], by linarith [hi.1.2]⟩, ?_⟩
        simp
      · ext j
        simp

theorem volume_cube_add_diagonal [Nonempty ι] :
    volume (unitCube ι + segment ℝ (0 : ι → ℝ) 1) = Fintype.card ι + 1 := by
  rw [cube_add_diagonal_eq_union,
    measure_union₀ ((MeasurableSet.iUnion extrusionCell_measurable).nullMeasurableSet)
      (AEDisjoint.iUnion_right_iff.mpr cube_cell_aedisjoint),
    measure_iUnion₀ cells_aedisjoint (fun i => (extrusionCell_measurable i).nullMeasurableSet),
    unitCube_volume]
  simp [extrusionCell_volume, add_comm]

theorem volume_Icc_add_segment_one (d : ℕ) (hd : 0 < d) :
    volume (Icc (0 : Fin d → ℝ) 1 + segment ℝ (0 : Fin d → ℝ) 1) = d + 1 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simpa [unitCube] using (volume_cube_add_diagonal (ι := Fin d))

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/EuclideanVolume.lean
namespace OAI

universe uι

open Set MeasureTheory
open scoped Pointwise

namespace Paper092

theorem volume_euclidean_image {ι : Type uι} [Fintype ι] (s : Set (ι → ℝ)) :
    (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.toLp 2 '' s) = volume s := by
  change volume ((MeasurableEquiv.toLp 2 (ι → ℝ)) '' s) = volume s
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).measure_preimage_equiv s

theorem toLp_image_add_segment {ι : Type uι} [Fintype ι] (s : Set (ι → ℝ)) :
    WithLp.toLp 2 '' (s + segment ℝ (0 : ι → ℝ) 1) =
      WithLp.toLp 2 '' s + segment ℝ (0 : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (1 : ι → ℝ)) := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  have ha := Set.image_add (s := s) (t := segment ℝ (0 : ι → ℝ) 1) e.toAddEquiv
  have hs := image_segment ℝ e.toAffineEquiv.toAffineMap (0 : ι → ℝ) 1
  simpa [e] using ha.trans (congrArg (fun t => e '' s + t) hs)

theorem volume_euclidean_cube_add_diagonal (d : ℕ) (hd : 0 < d) :
    volume ((WithLp.toLp 2 '' Icc (0 : Fin d → ℝ) 1) +
      segment ℝ (0 : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 (1 : Fin d → ℝ))) =
        d + 1 := by
  rw [← toLp_image_add_segment, volume_euclidean_image]
  exact volume_Icc_add_segment_one d hd

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/SimplexZonotope.lean
namespace OAI

universe uE uι

open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Paper092

noncomputable def simplexZonotope (d : ℕ) : Set (Euclidean d) :=
  (∑ i : Fin d, segment ℝ
    (-(1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ)))
    ((1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ)))) +
  segment ℝ
    (-(1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • WithLp.toLp 2 (1 : Fin d → ℝ)))
    ((1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • WithLp.toLp 2 (1 : Fin d → ℝ)))

theorem simplexZonotope_isCompact (d : ℕ) : IsCompact (simplexZonotope d) := by
  unfold simplexZonotope
  exact (Finset.sum_induction _ IsCompact (fun _ _ ha hb => ha.add hb)
    isCompact_singleton (fun _ _ => SupportGeometry.isCompact_segment _ _)).add
      (SupportGeometry.isCompact_segment _ _)

theorem simplexZonotope_nonempty (d : ℕ) : (simplexZonotope d).Nonempty := by
  unfold simplexZonotope
  exact (Finset.sum_induction _ Set.Nonempty (fun _ _ ha hb => ha.add hb)
    (singleton_nonempty 0) (fun _ _ => ⟨_, left_mem_segment ℝ _ _⟩)).add
      ⟨_, left_mem_segment ℝ _ _⟩

theorem simplexZonotope_convex (d : ℕ) : Convex ℝ (simplexZonotope d) := by
  unfold simplexZonotope
  exact (convex_sum _ (fun _ _ => convex_segment _ _)).add (convex_segment _ _)

theorem simplexZonotope_support (d : ℕ) (u : Euclidean d) :
    SupportGeometry.support (simplexZonotope d) (innerSL ℝ u) =
      ((∑ i : Fin d, |u i|) + |∑ i : Fin d, u i|) / (2 * ((d - 1).factorial : ℝ)) := by
  have hfac : (0 : ℝ) < (d - 1).factorial := by exact_mod_cast Nat.factorial_pos (d - 1)
  have hcompact : IsCompact (∑ i : Fin d, segment ℝ
      (-(1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ)))
      ((1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ)))) :=
    Finset.sum_induction _ IsCompact (fun _ _ ha hb => ha.add hb)
      isCompact_singleton (fun _ _ => SupportGeometry.isCompact_segment _ _)
  have hne : (∑ i : Fin d, segment ℝ
      (-(1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ)))
      ((1 / 2 : ℝ) • (((d - 1).factorial : ℝ)⁻¹ • EuclideanSpace.single i (1 : ℝ)))).Nonempty :=
    Finset.sum_induction _ Set.Nonempty (fun _ _ ha hb => ha.add hb)
      (singleton_nonempty 0) (fun _ _ => ⟨_, left_mem_segment ℝ _ _⟩)
  rw [simplexZonotope, SupportGeometry.support_add hcompact hne
    (SupportGeometry.isCompact_segment _ _) ⟨_, left_mem_segment ℝ _ _⟩,
    SupportGeometry.support_sum_centered_segments, SupportGeometry.support_centered_segment]
  simp only [innerSL_apply_apply, inner_smul_right, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial, abs_mul, abs_inv, abs_of_pos hfac]
  have hw : inner ℝ u (WithLp.toLp 2 (1 : Fin d → ℝ)) = ∑ i : Fin d, u i := by
    simp [PiLp.inner_apply]
  rw [hw, ← Finset.mul_sum]
  field_simp

theorem centered_segment_eq_vadd {E : Type uE} [AddCommGroup E] [Module ℝ E] (v : E) :
    segment ℝ (-(1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v) =
      (-(1 / 2 : ℝ) • v) +ᵥ segment ℝ 0 v := by
  rw [vadd_segment]
  simp only [vadd_eq_add, add_zero]
  congr 1
  symm
  simpa only [add_smul, one_smul] using
    congrArg (fun a : ℝ => a • v) (by norm_num : -(1 / 2 : ℝ) + 1 = 1 / 2)

theorem sum_centered_segments_eq_vadd {ι : Type uι} {E : Type uE} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] (v : ι → E) :
    (∑ i, segment ℝ (-(1 / 2 : ℝ) • v i) ((1 / 2 : ℝ) • v i)) =
      (-(1 / 2 : ℝ) • ∑ i, v i) +ᵥ parallelepiped v := by
  simp_rw [centered_segment_eq_vadd, ← image_vadd, vadd_eq_add, ← singleton_add]
  rw [Finset.sum_add_distrib, Set.finsetSum_singleton, ← Finset.smul_sum,
    ← parallelepiped_eq_sum_segment]

theorem coordinate_segments_eq_cube (d : ℕ) :
    (∑ i : Fin d, segment ℝ (0 : Euclidean d) (EuclideanSpace.single i (1 : ℝ))) =
      WithLp.toLp 2 '' Icc (0 : Fin d → ℝ) 1 := by
  rw [← parallelepiped_eq_sum_segment, parallelepiped]
  congr 1
  funext t
  ext j
  simp [WithLp.ofLp_sum, Pi.single_apply]

theorem smul_segment_image {E : Type uE} [AddCommGroup E] [Module ℝ E]
    (r : ℝ) (x y : E) : r • segment ℝ x y = segment ℝ (r • x) (r • y) :=
  image_segment ℝ (r • (LinearMap.id : E →ₗ[ℝ] E)).toAffineMap x y

theorem simplexZonotope_eq_vadd_smul (d : ℕ) :
    simplexZonotope d =
      -(((d - 1).factorial : ℝ)⁻¹ • WithLp.toLp 2 (1 : Fin d → ℝ)) +ᵥ
      (((d - 1).factorial : ℝ)⁻¹ •
        ((WithLp.toLp 2 '' Icc (0 : Fin d → ℝ) 1) +
          segment ℝ (0 : Euclidean d) (WithLp.toLp 2 (1 : Fin d → ℝ)))) := by
  let r : ℝ := ((d - 1).factorial : ℝ)⁻¹
  let w : Euclidean d := WithLp.toLp 2 (1 : Fin d → ℝ)
  have hsum : (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) = w := by
    ext j
    simp [w, WithLp.ofLp_sum, Pi.single_apply]
  have hpara : parallelepiped (fun i : Fin d => r • EuclideanSpace.single i (1 : ℝ)) =
      r • (WithLp.toLp 2 '' Icc (0 : Fin d → ℝ) 1) := by
    rw [parallelepiped_eq_sum_segment, ← coordinate_segments_eq_cube,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_segment_image, smul_zero]
  change (∑ i : Fin d, segment ℝ (-(1 / 2 : ℝ) • (r • EuclideanSpace.single i (1 : ℝ)))
      ((1 / 2 : ℝ) • (r • EuclideanSpace.single i (1 : ℝ)))) +
      segment ℝ (-(1 / 2 : ℝ) • (r • w)) ((1 / 2 : ℝ) • (r • w)) = _
  rw [sum_centered_segments_eq_vadd, ← Finset.smul_sum, hsum,
    centered_segment_eq_vadd, hpara]
  have hseg : segment ℝ (0 : Euclidean d) (r • w) = r • segment ℝ 0 w := by
    rw [smul_segment_image, smul_zero]
  rw [hseg]
  simp_rw [← image_vadd, vadd_eq_add, ← singleton_add]
  rw [add_add_add_comm, singleton_add_singleton,
    ← smul_add r (WithLp.toLp 2 '' Icc (0 : Fin d → ℝ) 1)
      (segment ℝ (0 : Euclidean d) w)]
  congr 2
  calc
    -(1 / 2 : ℝ) • (r • w) + -(1 / 2 : ℝ) • (r • w) =
        (-1 : ℝ) • (r • w) := by rw [← add_smul]; norm_num
    _ = -(r • w) := neg_one_smul ℝ _

theorem volume_simplexZonotope (d : ℕ) (hd : 0 < d) :
    volume (simplexZonotope d) =
      ENNReal.ofReal (((d : ℝ) + 1) / (((d - 1).factorial : ℝ) ^ d)) := by
  have hfac : (0 : ℝ) < (d - 1).factorial := by exact_mod_cast Nat.factorial_pos (d - 1)
  rw [simplexZonotope_eq_vadd_smul, measure_vadd, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, volume_euclidean_cube_add_diagonal d hd]
  rw [abs_pow, abs_inv, abs_of_pos hfac]
  rw [ENNReal.ofReal_div_of_pos (pow_pos hfac d)]
  simp [inv_pow, div_eq_mul_inv, mul_comm,
    ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
    ENNReal.ofReal_pow hfac.le, ENNReal.ofReal_inv_of_pos (pow_pos hfac d)]

theorem simplexZonotope_volume (d : ℕ) (hd : 0 < d) :
    (volume (simplexZonotope d)).toReal =
      ((d : ℝ) + 1) / (((d - 1).factorial : ℝ) ^ d) := by
  rw [volume_simplexZonotope d hd, ENNReal.toReal_ofReal]
  positivity

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProductZonotope.lean
namespace OAI

universe uE uF

open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Paper092

noncomputable def productZonotope : Set (Euclidean 20) :=
  splitBlocks ⁻¹'
    (((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) ×ˢ
      ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10))

theorem productZonotope_isCompact : IsCompact productZonotope := by
  unfold productZonotope
  have h : IsCompact ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) :=
    IsCompact.smul _ (simplexZonotope_isCompact 10)
  exact splitBlocks.toHomeomorph.isCompact_preimage.mpr (h.prod h)

theorem productZonotope_nonempty : productZonotope.Nonempty := by
  unfold productZonotope
  have h : ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10).Nonempty :=
    (simplexZonotope_nonempty 10).smul_set
  exact (h.prod h).preimage splitBlocks.surjective

theorem productZonotope_convex : Convex ℝ productZonotope := by
  unfold productZonotope
  have h : Convex ℝ ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) :=
    (simplexZonotope_convex 10).smul _
  exact (h.prod h).linear_preimage splitBlocks.toLinearMap

theorem inner_splitBlocks_sum (u v : Euclidean 20) :
    inner ℝ u v = inner ℝ (firstBlock u) (firstBlock v) +
      inner ℝ (secondBlock u) (secondBlock v) := by
  exact Fin.sum_univ_add (fun i : Fin (10 + 10) => inner ℝ (u i) (v i))

theorem support_preimage_equiv {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (K : Set F)
    (f : F →L[ℝ] ℝ) :
    SupportGeometry.support (e ⁻¹' K) (f.comp e.toContinuousLinearMap) =
      SupportGeometry.support K f := by
  unfold SupportGeometry.support
  change sSup ((f ∘ e) '' (e ⁻¹' K)) = _
  rw [image_comp f e, image_preimage_eq K e.surjective]

theorem productZonotope_support_factor (u : Euclidean 20) :
    SupportGeometry.support productZonotope (innerSL ℝ u) =
      (1 / (Nat.factorial 10 : ℝ)) *
        (SupportGeometry.support (simplexZonotope 10) (innerSL ℝ (firstBlock u)) +
          SupportGeometry.support (simplexZonotope 10) (innerSL ℝ (secondBlock u))) := by
  have hlin : innerSL ℝ u =
      ((innerSL ℝ (firstBlock u)).coprod (innerSL ℝ (secondBlock u))).comp
        splitBlocks.toContinuousLinearMap := by
    ext y
    exact inner_splitBlocks_sum u y
  have hc : IsCompact ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) :=
    IsCompact.smul _ (simplexZonotope_isCompact 10)
  have hn : ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10).Nonempty :=
    (simplexZonotope_nonempty 10).smul_set
  rw [hlin, productZonotope, support_preimage_equiv,
    SupportGeometry.support_prod hc hn hc hn,
    SupportGeometry.support_smul _ _ (by positivity),
    SupportGeometry.support_smul _ _ (by positivity), mul_add]

theorem productZonotope_support (u : Euclidean 20) :
    SupportGeometry.support productZonotope (innerSL ℝ u) =
      ((∑ i : Fin 10, |firstBlock u i|) + |∑ i : Fin 10, firstBlock u i| +
        (∑ i : Fin 10, |secondBlock u i|) + |∑ i : Fin 10, secondBlock u i|) /
          (2 * (Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ)) := by
  rw [productZonotope_support_factor, simplexZonotope_support, simplexZonotope_support]
  change (1 / (Nat.factorial 10 : ℝ)) *
    (((∑ i : Fin 10, |firstBlock u i|) + |∑ i : Fin 10, firstBlock u i|) /
        (2 * (Nat.factorial 9 : ℝ)) +
      ((∑ i : Fin 10, |secondBlock u i|) + |∑ i : Fin 10, secondBlock u i|) /
        (2 * (Nat.factorial 9 : ℝ))) = _
  ring

theorem productZonotope_volume_product :
    volume productZonotope =
      volume ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) *
      volume ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) := by
  have hc : IsCompact ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10) :=
    IsCompact.smul _ (simplexZonotope_isCompact 10)
  rw [productZonotope, splitBlocks_measurePreserving.measure_preimage
    (hc.prod hc).measurableSet.nullMeasurableSet]
  exact Measure.prod_prod _ _

theorem productZonotope_volume_real :
    (volume productZonotope).toReal =
      (121 : ℝ) / ((Nat.factorial 9 : ℝ) ^ 20 * (Nat.factorial 10 : ℝ) ^ 20) := by
  have hscaled :
      (volume ((1 / (Nat.factorial 10 : ℝ)) • simplexZonotope 10)).toReal =
        (1 / (Nat.factorial 10 : ℝ)) ^ 10 * (11 / (Nat.factorial 9 : ℝ) ^ 10) := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_pow, abs_of_nonneg (by positivity),
      simplexZonotope_volume 10 (by norm_num)]
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  rw [productZonotope_volume_product, ENNReal.toReal_mul, hscaled]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem productZonotope_volume :
    volume productZonotope = ENNReal.ofReal
      ((121 : ℝ) / ((Nat.factorial 9 : ℝ) ^ 20 * (Nat.factorial 10 : ℝ) ^ 20)) := by
  rw [← productZonotope_volume_real, ENNReal.ofReal_toReal productZonotope_isCompact.measure_lt_top.ne]

end Paper092

end OAI

-- openai/math, lean/OAI/Geometry/ProjectionVolume/ProjectionReconstruction.lean
namespace OAI

namespace Paper092

theorem projectionBody_eq_of_brightness_eq_support {n : ℕ}
    {K C : Set (Euclidean n)} (hC : IsCompact C) (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (h : ∀ u, brightness K u = SupportGeometry.support C (innerSL ℝ u)) :
    projectionBody K = C :=
  SupportGeometry.halfSpaces_eq_of_eq_support hC hne hconv (brightness K) h

end Paper092

end OAI

/- uncompiled_source
   openai/math, ComparatorChallenges/ProjectionVolume.lean, lines 45-55.
   Model.lean supplies the definitions on lines 12-43. The geometry below
   uses the lower-level results of OAI/Geometry/ProjectionVolume.
   No dependency on ProductCounterexample.lean is needed. -/

namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Paper092

private theorem witness_body_volume :
    (volume (projectionBody productWitness)).toReal =
      (121 : ℝ) / ((Nat.factorial 9 : ℝ) ^ 20 * (Nat.factorial 10 : ℝ) ^ 20) := by
  have hbody : projectionBody productWitness = productZonotope :=
    projectionBody_eq_of_brightness_eq_support productZonotope_isCompact
      productZonotope_nonempty productZonotope_convex fun u =>
        (productWitness_brightness u).trans (productZonotope_support u).symm
  rw [hbody]
  exact productZonotope_volume_real

set_option maxHeartbeats 800000 in
private theorem witness_exact_ratio :
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 := by
  unfold normalizedProjectionVolume
  rw [witness_body_volume, productWitness_volume_real]
  norm_num [simplexConstant, Nat.factorial]

theorem product_counterexample :
    (IsCompact productWitness ∧ Convex ℝ productWitness ∧
      (interior productWitness).Nonempty) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (121 * (Nat.choose 20 10 : ℝ)) / (21 * (2 : ℝ) ^ 20) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 ∧
    1 < normalizedProjectionVolume productWitness / simplexConstant 20 ∧
    (volume (projectionBody productWitness)).toReal >
      simplexConstant 20 * (volume productWitness).toReal ^ 19 := by
  have hchoose : Nat.choose 20 10 = 184756 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 10 ≤ 20)]
    norm_num [Nat.factorial]
  have hstrict : 1 < normalizedProjectionVolume productWitness / simplexConstant 20 := by
    rw [witness_exact_ratio]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 22020096)).mpr
    have hgap : (22355476 : ℝ) = 22020096 + 335380 := by norm_num
    rw [one_mul, hgap]
    exact lt_add_of_pos_right _ (by norm_num)
  refine ⟨productWitness_is_convex_body, ?_, witness_exact_ratio, hstrict, ?_⟩
  · rw [witness_exact_ratio, hchoose]
    norm_num
  · have hc : 0 < simplexConstant 20 := by norm_num [simplexConstant, Nat.factorial]
    have hv : 0 < (volume productWitness).toReal := by
      rw [productWitness_volume_real]
      norm_num [Nat.factorial]
    have hnorm := (lt_div_iff₀ hc).mp hstrict
    rw [one_mul] at hnorm
    change simplexConstant 20 <
      (volume (projectionBody productWitness)).toReal / (volume productWitness).toReal ^ 19
      at hnorm
    exact (lt_div_iff₀ (pow_pos hv 19)).mp hnorm

end Paper092

end

end OAI
