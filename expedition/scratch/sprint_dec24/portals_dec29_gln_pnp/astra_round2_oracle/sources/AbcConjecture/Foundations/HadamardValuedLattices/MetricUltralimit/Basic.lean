module

public import AbcConjecture.Foundations.HadamardValuedLattices.Ultralimit

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.MetricUltralimit
open MetricUltralimit₂
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s s' : I → ℝ}

theorem bdd_of_near (x : PreULim 𝒰 X o s) {y : ∀ i, X i} {D : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (x.val i) ≤ D) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (o i) ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨D + C, (h.and hC).mono fun i hi => ?_⟩
  calc |s i| * dist (y i) (o i) ≤ |s i| * (dist (y i) (x.val i) + dist (x.val i) (o i)) := by
        gcongr; exact dist_triangle _ _ _
    _ ≤ D + C := by rw [mul_add]; exact add_le_add hi.1 hi.2

theorem tendsto_dist (x y : PreULim 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  rw [dist_mk]
  refine tendsto_ultralimit_of_bounded 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2

theorem eventually_dist_le (x y : PreULim 𝒰 X o s) :
    ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (x.val i) (y.val i) ≤ dist (mk x) (mk y) + 1 :=
  (tendsto_dist x y).eventually_le_const (lt_add_one _)

theorem mk_eq_mk {x y : PreULim 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ tendsto_dist x y, fun h => tendsto_nhds_unique (tendsto_dist x y) h⟩

theorem mk_congr {x y : PreULim 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  mk_eq_mk.2 (tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi]))

theorem exists_map' (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : MetricUltralimit₂ 𝒰 X o s → MetricUltralimit₂ 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : PreULim 𝒰 X o s, ∃ y : PreULim 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : PreULim 𝒰 X o s) (y : PreULim 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hbdd : ∀ x : PreULim 𝒰 X o s,
      ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (x.val i)) (o' i) ≤ C := fun x => by
    obtain ⟨C, hC⟩ := x.bdd
    refine bdd_of_near ⟨fun i => f i (o i), ho⟩ (D := K * C) ((hf.and hC).mono fun i hi => ?_)
    exact (hi.1 _ _).trans (mul_le_mul_of_nonneg_left hi.2 K.2)
  let φ : PreULim 𝒰 X o s → PreULim 𝒰 Y o' s' := fun x => ⟨fun i => f i (x.val i), hbdd x⟩
  have hφ : ∀ x y, dist (mk (φ x)) (mk (φ y)) ≤ K * dist (mk x) (mk y) := fun x y =>
    le_of_tendsto_of_tendsto (tendsto_dist (φ x) (φ y)) ((tendsto_dist x y).const_mul _)
      (hf.mono fun i hi => hi _ _)
  refine ⟨SeparationQuotient.lift (fun x => mk (φ x)) fun x y hxy => ?_, LipschitzWith.of_dist_le_mul fun p q => ?_,
    fun x => ⟨φ x, fun _ => rfl⟩, fun x y hy => (mk_congr hy).symm⟩
  · have h0 : dist (mk x) (mk y) = 0 := dist_eq_zero.2 (SeparationQuotient.mk_eq_mk.2 hxy)
    exact dist_le_zero.1 ((hφ x y).trans_eq (by rw [h0, mul_zero]))
  · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    exact hφ x y

end AbcFoundations.MetricUltralimit
