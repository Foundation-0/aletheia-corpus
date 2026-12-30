module

public import AbcConjecture.Foundations.HadamardValuedLattices.EuclideanCone
public import AbcConjecture.Foundations.HadamardValuedLattices.CatInequalities
import AbcConjecture.Foundations.HadamardValuedLattices.ConeCalculus.ProjectionsBarycenters

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace HCone
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]
section Metric
omit [Hadamard X]
theorem dist_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := dist_smul' a x y
@[simp] theorem zero_smul (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
@[simp] theorem smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul (0 : X), ← mul_smul, mul_zero]
theorem nrm_nonneg (x : X) : 0 ≤ nrm x := dist_nonneg
@[simp] theorem nrm_zero : nrm (0 : X) = 0 := dist_self _
theorem nrm_eq_zero {x : X} : nrm x = 0 ↔ x = 0 := dist_eq_zero
theorem nrm_smul (a : ℝ≥0) (x : X) : nrm (a • x) = a * nrm x := by
  rw [nrm, nrm, ← dist_smul, smul_zero]
theorem coneInner_comm (x y : X) : ip x y = ip y x := by rw [ip, ip, dist_comm, add_comm]
theorem coneInner_self (x : X) : ip x x = nrm x ^ 2 := by simp [ip]
@[simp] theorem coneInner_zero_right (x : X) : ip x 0 = 0 := by simp [ip, nrm]
@[simp] theorem coneInner_zero_left (x : X) : ip 0 x = 0 := by rw [coneInner_comm, coneInner_zero_right]
theorem dist_sq_eq (x y : X) : dist x y ^ 2 = nrm x ^ 2 + nrm y ^ 2 - 2 * ip x y := by rw [ip]; ring
theorem abs_coneInner_le (x y : X) : |ip x y| ≤ nrm x * nrm y := by
  have h₁ : dist x y ≤ nrm x + nrm y := dist_triangle_right x y 0
  have h₂ : |nrm x - nrm y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), nrm_nonneg x, nrm_nonneg y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (nrm x - nrm y)]) h₂
  rw [sq_abs] at h₄
  rw [ip, abs_le]
  constructor <;> nlinarith
theorem continuous_coneInner : Continuous fun p : X × X => ip p.1 p.2 := by unfold ip nrm; fun_prop
theorem continuous_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := ConeCalculus.continuous_smul
theorem map_coneInner {Y : Type*} [MetricSpace Y] [HCone Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    ip (f x) (f y) = ip x y := by simp only [ip, nrm, ← h0, hf.dist_eq]
end Metric
theorem coneInner_smul_smul (a b : ℝ≥0) (x y : X) : ip (a • x) (b • y) = a * b * ip x y := ConeCalculus.cone_inner_smul_smul a b x y
theorem coneInner_box_superadditive (z x y : X) : ip z x + ip z y ≤ ip z (x ⊞₂ y) := ConeCalculus.add_inner_le_inner_box z x y
theorem nrm_box_sq (x y : X) : nrm (x ⊞₂ y) ^ 2 = nrm x ^ 2 + nrm y ^ 2 + 2 * ip x y := ConeCalculus.nrm_box_sq x y
theorem dist_box (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := ConeCalculus.dist_box x y x' y'
theorem dist_box_self (x y : X) : dist x (x ⊞₂ y) = nrm y := ConeCalculus.dist_box_self x y
theorem ip_quadrilateral_le₂ (x x' y y' : X) : ip x y - ip x' y - ip x y' + ip x' y' ≤ dist x x' * dist y y' := ConeCalculus.ip_quadrilateral_le x x' y y'
theorem FlatCone.assoc {K : Set X} (h : FlatCone K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := ConeCalculus.flat_assoc h hx hy hz
theorem box_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, Hadamard.mid_comm]
@[simp] theorem box_zero (x : X) : x ⊞₂ 0 = x := ConeCalculus.box_zero x
@[simp] theorem zero_box (x : X) : 0 ⊞₂ x = x := by rw [box_comm, box_zero]
theorem smul_box (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := ConeCalculus.smul_box a x y
theorem smul_box_smul (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := ConeCalculus.smul_box_smul a b x
theorem smul_geo (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • Hadamard.geo x y t = Hadamard.geo (a • x) (a • y) t := ConeCalculus.smul_geo a x y ht
theorem geo_eq_box (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Hadamard.geo x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := ConeCalculus.geo_eq_box x y ht
theorem mid_eq_box (x y : X) : Hadamard.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  rw [box, ← mul_smul]; norm_num
theorem product_sub_product_le (x y y' : X) : ip x y - ip x y' ≤ nrm x * dist y y' := by
  have := ip_quadrilateral_le₂ x 0 y y'
  rwa [coneInner_zero_left, coneInner_zero_left, sub_zero, add_zero] at this
theorem abs_coneInner_sub_le (x y y' : X) : |ip x y - ip x y'| ≤ nrm x * dist y y' :=
  abs_sub_le_iff.2 ⟨product_sub_product_le x y y', dist_comm y y' ▸ product_sub_product_le x y' y⟩
theorem coneInner_smul_left (a : ℝ≥0) (x y : X) : ip (a • x) y = a * ip x y := by
  simpa using coneInner_smul_smul a 1 x y
theorem coneInner_smul_right (a : ℝ≥0) (x y : X) : ip x (a • y) = a * ip x y := by
  simpa using coneInner_smul_smul 1 a x y
theorem gconcave_inner (z : X) : Hadamard.GConcave (ip z) := ConeCalculus.gconcave_inner z
theorem continuous_box : Continuous fun p : X × X => p.1 ⊞₂ p.2 := ConeCalculus.continuous_box
theorem eq_box {w x y : X} (h : nrm w ≤ nrm (x ⊞₂ y)) (h' : nrm (x ⊞₂ y) ^ 2 ≤ ip w x + ip w y) :
    w = x ⊞₂ y := ConeCalculus.eq_box h h'
theorem map_box {Y : Type*} [MetricSpace Y] [HCone Y] [Hadamard Y] {f : X → Y} (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  rw [box, hs, Hadamard.mid, Hadamard.map_geo hf h (by norm_num)]; rfl
theorem geodesicConvex_of_box {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
    Hadamard.GConvex K := fun x hx y hy t ht => by
  rw [geo_eq_box x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem box_mem {K : Set X} (h : Hadamard.GConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
theorem ip_proj_variance₂ {K : Set X} (h : Hadamard.IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    ip z (Hadamard.proj K z) = nrm (Hadamard.proj K z) ^ 2 ∧ ∀ u ∈ K, ip z u ≤ ip (Hadamard.proj K z) u :=
  ConeCalculus.ip_proj_variance h hs z
theorem ip_barycenter_variance₂ [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * ip (x i) u ≤ ip (Hadamard.bary s w x) u) ∧
      ∑ i ∈ s, w i * ip (x i) (Hadamard.bary s w x) = nrm (Hadamard.bary s w x) ^ 2 := ConeCalculus.ip_barycenter_variance s w x h0 h1
theorem indMean_eq (x : ℕ → X) (n : ℕ) : Hadamard.indMean x n = ((n : ℝ≥0) + 1)⁻¹ • boxSum x (n + 1) :=
  ConeCalculus.indMean_eq x n
theorem sum_ip_le_ip_boxSum₂ (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, ip z (x i) ≤ ip z (boxSum x n) :=
  ConeCalculus.sum_ip_le_ip_boxSum z x n
theorem antitone_dist_ray (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ConeCalculus.antitone_dist_ray V x y
theorem isRay_smul (x : X) : Hadamard.IsRay (fun t : ℝ≥0 => t • x) (nrm x) := fun s t => by
  rw [dist_ray, mul_comm]; rfl
theorem busemann_smul_eq_ip₂ (x n : X) : Hadamard.auxiliaryFunction₃ (fun t : ℝ≥0 => t • x) n = ip x n := ConeCalculus.busemann_smul_eq_ip x n
end HCone

end AbcFoundations
