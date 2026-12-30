module

public import AbcConjecture.Foundations.HadamardValuedLattices.UltralimitHadamard
public import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace MetricUltralimit₂
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, HCone (X i)] {s : I → ℝ}
theorem smul_bdd (a : ℝ≥0) (x : PreULim 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := HCone.nrm_smul a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def preSmul (a : ℝ≥0) (x : PreULim 𝒰 X (fun _ => 0) s) : PreULim 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, smul_bdd a x⟩
private theorem dist_preSmul (a : ℝ≥0) (x y : PreULim 𝒰 X (fun _ => 0) s) :
    dist (mk (preSmul a x)) (mk (preSmul a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendsto_dist _ _) (((tendsto_dist x y).const_mul (a : ℝ)).congr fun i => by
    simp only [preSmul, HCone.dist_smul]; ring)
theorem preSmul_resp (a : ℝ≥0) (x y : PreULim 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (preSmul a x) = mk (preSmul a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [dist_preSmul, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : MetricUltralimit₂ 𝒰 X (fun _ => 0) s → MetricUltralimit₂ 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (preSmul a x)) (preSmul_resp a)
def zero : MetricUltralimit₂ 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem one_smul' (x : MetricUltralimit₂ 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact mk_congr (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem mul_smul' (a b : ℝ≥0) (x : MetricUltralimit₂ 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact mk_congr (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : MetricUltralimit₂ 𝒰 X (fun _ => 0) s) : smul 0 x = zero := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact mk_congr (.of_forall fun i => HCone.zero_smul (x.val i))
theorem dist_smul' (a : ℝ≥0) (x y : MetricUltralimit₂ 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  exact dist_preSmul a x y
theorem dist_ray' (a b : ℝ≥0) (x : MetricUltralimit₂ 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x zero := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact tendsto_nhds_unique (tendsto_dist (preSmul a x) (preSmul b x))
    (((tendsto_dist x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [preSmul, HCone.dist_ray]; ring)
end MetricUltralimit₂
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, HCone (X i)]
    (s : I → ℝ) : HCone (MetricUltralimit₂ 𝒰 X (fun _ => 0) s) where
  zero := MetricUltralimit₂.zero
  smul := MetricUltralimit₂.smul
  one_smul := MetricUltralimit₂.one_smul'
  mul_smul := MetricUltralimit₂.mul_smul'
  zero_smul' := MetricUltralimit₂.zero_smul'
  dist_smul' := MetricUltralimit₂.dist_smul'
  dist_ray := MetricUltralimit₂.dist_ray'
namespace MetricUltralimit₂
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, HCone (X i)] {s : I → ℝ}
open HCone
theorem smul_mk (a : ℝ≥0) (x : PreULim 𝒰 X (fun _ => 0) s) : a • mk x = mk (preSmul a x) := rfl
theorem zero_def : (0 : MetricUltralimit₂ 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_nrm (x : PreULim 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * nrm (x.val i)) 𝒰 (𝓝 (nrm (mk x))) := tendsto_dist x ⟨fun _ => 0, 0, by simp⟩
theorem tendsto_inner_mk (x y : PreULim 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * ip (x.val i) (y.val i)) 𝒰 (𝓝 (ip (mk x) (mk y))) := by
  refine (((((tendsto_nrm x).pow 2).add ((tendsto_nrm y).pow 2)).sub ((tendsto_dist x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [ip, mul_pow, sq_abs]
  ring
theorem box_mk [∀ i, Hadamard (X i)] (x y : PreULim 𝒰 X (fun _ => 0) s) :
    ∃ z : PreULim 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := exists_geo x y (t := 1 / 2) (by norm_num)
  refine ⟨preSmul 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, Hadamard.mid, geo_mk x y m (by norm_num) hm, smul_mk]
end MetricUltralimit₂

end AbcFoundations
