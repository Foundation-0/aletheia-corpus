module

public import AbcConjecture.Foundations.HadamardValuedLattices.Ultralimit
public import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.MetricUltralimit.Geodesics

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, Hadamard (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : Hadamard (MetricUltralimit₂ 𝒰 X o s) := MetricUltralimit.hadamard_metricUltralimit
namespace MetricUltralimit₂
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem exists_map (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : MetricUltralimit₂ 𝒰 X o s → MetricUltralimit₂ 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : PreULim 𝒰 X o s) (y : PreULim 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, hmk⟩ := MetricUltralimit.exists_map' (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => hmk x y (.of_forall hy)⟩
theorem geo_mk [∀ i, Hadamard (X i)] (x y z : PreULim 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = Hadamard.geo (x.val i) (y.val i) t) : Hadamard.geo (mk x) (mk y) t = mk z :=
  (MetricUltralimit.eq_geodesic_of_dist_sq_le ht (MetricUltralimit.dist_mk_sq_le x y z ht h)).symm
theorem mk_surjective : Function.Surjective (mk : PreULim 𝒰 X o s → MetricUltralimit₂ 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_dist (x y : PreULim 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := MetricUltralimit.tendsto_dist x y
theorem mk_eq_mk {x y : PreULim 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := MetricUltralimit.mk_eq_mk
theorem mk_congr {x y : PreULim 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  MetricUltralimit.mk_congr h
theorem exists_map' {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : MetricUltralimit₂ 𝒰 X o s → MetricUltralimit₂ 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : PreULim 𝒰 X o s, ∃ y : PreULim 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : PreULim 𝒰 X o s) (y : PreULim 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := MetricUltralimit.exists_map' f K hf ho
theorem exists_geo [∀ i, Hadamard (X i)] (x y : PreULim 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : PreULim 𝒰 X o s, ∀ i, z.val i = Hadamard.geo (x.val i) (y.val i) t := MetricUltralimit.exists_geo x y ht
end MetricUltralimit₂

end AbcFoundations
