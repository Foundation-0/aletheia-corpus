import Ising.Shared.Lattice.Clusters.ClusterDefs

/-!
# Translation invariance of `logSeries` and `clusterWeight`
-/

namespace Ising3D

/-- Translating a single bond by `a` is injective. -/
theorem shiftBond_injective (a : Site) :
    Function.Injective fun b : Bond ↦ (b.1 + a, b.2) := by
  intro b c h
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-- Translation of bond sets is injective. -/
theorem shift_injective (a : Site) : Function.Injective (shift a) :=
  Finset.image_injective (shiftBond_injective a)

/-- The degree of `x` in `E + a` is the degree of `x - a` in `E`. -/
theorem bondDegree_shift (a : Site) (E : Finset Bond) (x : Site) :
    bondDegree (shift a E) x = bondDegree E (x - a) := by
  unfold bondDegree shift
  rw [Finset.filter_image, Finset.card_image_of_injective _ (shiftBond_injective a)]
  congr 1
  refine Finset.filter_congr fun b _ ↦ ?_
  simp only [eq_sub_iff_add_eq, add_right_comm b.1 a]

/-- A bond set is even iff its translate is. -/
theorem isEvenSet_shift (a : Site) (E : Finset Bond) : IsEvenSet (shift a E) ↔ IsEvenSet E := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have := h (x + a)
    rwa [bondDegree_shift, add_sub_cancel_right] at this
  · rw [bondDegree_shift]
    exact h (x - a)

/-- Translation preserves the number of bonds in each direction. -/
theorem dirCount_shift (a : Site) (E : Finset Bond) (d : Fin 3) :
    dirCount (shift a E) d = dirCount E d := by
  unfold dirCount shift
  rw [Finset.filter_image, Finset.card_image_of_injective _ (shiftBond_injective a)]

/-- Translation preserves the half-exponent monomial. -/
theorem halfMonomial_shift (a : Site) (E : Finset Bond) :
    halfMonomial (shift a E) = halfMonomial E := by
  simp only [halfMonomial, dirCount_shift]

/-- The subsets of `G + a` are the translates of the subsets of `G`. -/
theorem powerset_shift (a : Site) (G : Finset Bond) :
    (shift a G).powerset = G.powerset.image (shift a) :=
  Finset.powerset_image

/-- The even subsets of `G + a` are the translates of the even subsets of `G`. -/
theorem evenSubsets_shift (a : Site) (G : Finset Bond) :
    evenSubsets (shift a G) = (evenSubsets G).image (shift a) := by
  classical
  unfold evenSubsets
  rw [powerset_shift, Finset.filter_image]
  congr 1
  exact Finset.filter_congr fun E _ ↦ isEvenSet_shift a E

/-- `halfPoly` is invariant under translations. -/
theorem halfPoly_shift (a : Site) (G : Finset Bond) : halfPoly (shift a G) = halfPoly G := by
  unfold halfPoly
  rw [evenSubsets_shift, Finset.sum_image (fun E _ F _ h ↦ shift_injective a h)]
  simp only [halfMonomial_shift]

/-- `logSeries` is invariant under lattice translations. -/
theorem logSeries_shift (a : Site) (G : Finset Bond) : logSeries (shift a G) = logSeries G := by
  simp only [logSeries, halfSeries, halfPoly_shift]

/-- `clusterWeight` is invariant under lattice translations. -/
theorem clusterWeight_shift (a : Site) (G : Finset Bond) :
    clusterWeight (shift a G) = clusterWeight G := by
  unfold clusterWeight
  rw [powerset_shift, Finset.sum_image (fun E _ F _ h ↦ shift_injective a h)]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hc : (shift a G \ shift a H).card = (G \ H).card := by
    unfold shift
    rw [← Finset.image_sdiff _ _ (shiftBond_injective a),
      Finset.card_image_of_injective _ (shiftBond_injective a)]
  rw [hc, logSeries_shift]

end Ising3D
