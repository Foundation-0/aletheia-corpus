module

public import AbcConjecture.Foundations.HadamardValuedLattices.MetricUltralimit.Complete
public import AbcConjecture.Foundations.HadamardValuedLattices.MetricUltralimit.GeodesicCharacterization
public import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.MetricUltralimit
open MetricUltralimit₂ Hadamard
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, Hadamard (X i)]

omit [∀ i, Hadamard (X i)] in
theorem tendsto_dist_sq (x y : PreULim 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendsto_dist x y).pow 2

theorem exists_geo (x y : PreULim 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : PreULim 𝒰 X o s, ∀ i, z.val i = geo (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => geo (x.val i) (y.val i) t,
    bdd_of_near x ((eventually_dist_le x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist_geo_left _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem dist_mk_sq_le (x y z : PreULim 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = geo (x.val i) (y.val i) t) (p : MetricUltralimit₂ 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_dist_sq w z) ((((tendsto_dist_sq w x).const_mul (1 - t)).add
    ((tendsto_dist_sq w y).const_mul t)).sub ((tendsto_dist_sq x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (dist_geodesic_sq_le (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem hadamard_metricUltralimit : Hadamard (MetricUltralimit₂ 𝒰 X o s) where
  toCompleteSpace := completeSpace_metricUltralimit
  exists_mid p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := exists_geo x y ht
    exact ⟨mk z, fun w => (dist_mk_sq_le x y z ht hz w).trans_eq (by ring)⟩

end AbcFoundations.MetricUltralimit
