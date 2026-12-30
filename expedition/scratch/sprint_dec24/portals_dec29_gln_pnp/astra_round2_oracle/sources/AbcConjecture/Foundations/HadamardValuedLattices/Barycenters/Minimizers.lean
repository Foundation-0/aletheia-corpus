module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations.Hadamard.Barycenters
variable {X : Type*} [MetricSpace X] [Hadamard X]

def SConvex (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (geo x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

private theorem le_of_forall_frac {a b D : ℝ} (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, a + (1 - t) * D ≤ b) : a + D ≤ b := by
  have hc : Continuous fun t : ℝ => a + (1 - t) * D := by fun_prop
  have ht : Tendsto (fun t : ℝ => a + (1 - t) * D) (𝓝[>] 0) (𝓝 (a + (1 - 0) * D)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto ht (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) h)
  simpa using this

theorem SConvex.add_sq_le {K : Set X} (hK : GConvex K) {f : X → ℝ} (hf : SConvex f) {p : X} (hp : p ∈ K)
    (hmin : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) : f p + dist p y ^ 2 ≤ f y := by
  refine le_of_forall_frac fun t ht => ?_
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h := (hmin _ (hK p hp y hy t ht')).trans (hf p y t ht')
  refine le_of_mul_le_mul_left ?_ ht.1
  linarith

theorem SConvex.dist_le {K : Set X} (hK : GConvex K) {f : X → ℝ} (hf : SConvex f) {m ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K) (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) :
    dist y z ≤ 2 * ε := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := (hm _ (hK y hy z hz _ ht)).trans (hf y z _ ht)
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  linarith

theorem SConvex.exists_isMin {K : Set X} (hK : IsClosedConvexNonempty K) {f : X → ℝ} (hf : SConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  have hb : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  set m := sInf (f '' K) with hmdef
  have hm : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hb ⟨y, hy, rfl⟩
  set ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hεdef
  have hε0 : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεa : ∀ {N n : ℕ}, N ≤ n → ε n ^ 2 ≤ ε N ^ 2 := fun h =>
    pow_le_pow_left₀ (hε0 _).le (Nat.one_div_le_one_div h) 2
  have hex : ∀ n, ∃ y ∈ K, f y ≤ m + ε n ^ 2 := fun n => by
    have hlt : sInf (f '' K) < m + ε n ^ 2 := lt_add_of_pos_right m (pow_pos (hε0 n) 2)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hK.ne.image f) hlt
    exact ⟨y, hy, hlt.le⟩
  choose u huK hu using hex
  have huN : ∀ {N n : ℕ}, N ≤ n → f (u n) ≤ m + ε N ^ 2 := fun h => (hu _).trans (by linarith [hεa h])
  have hcau : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * ε N) (fun n k N hn hk => ?_) (by simpa using hεt.const_mul 2)
    exact hf.dist_le hK.convex (hε0 N).le hm (huK n) (huK k) (huN hn) (huN hk)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨p, hK.closed.mem_of_tendsto hp (.of_forall huK), fun y hy => le_trans ?_ (hm y hy)⟩
  have hN : ∀ N, f p ≤ m + ε N ^ 2 := fun N =>
    (hl _).mem_of_tendsto hp (eventually_atTop.2 ⟨N, fun n hn => huN hn⟩)
  have ht : Tendsto (fun N => m + ε N ^ 2) atTop (𝓝 (m + 0 ^ 2)) := (hεt.pow 2).const_add m
  simpa using ge_of_tendsto' ht hN

theorem SConvex.exists_min {K : Set X} (hK : IsClosedConvexNonempty K) {f : X → ℝ} (hf : SConvex f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, hmin⟩ := hf.exists_isMin hK hl h0
  exact ⟨p, hp, fun y hy => hf.add_sq_le hK.convex hp hmin hy⟩

theorem exists_proj (K : Set X) (x : X) : ∃ p : X, IsClosedConvexNonempty K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : IsClosedConvexNonempty K
  · have hf : SConvex fun y => dist x y ^ 2 := fun y z t ht => dist_geodesic_sq_le y z x ht
    obtain ⟨p, hp, h⟩ := hf.exists_min hK (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩

theorem sconvex_sum_dist_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : SConvex fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  have hle : ∑ i ∈ s, w i * dist (geo y z t) (x i) ^ 2 ≤ ∑ i ∈ s, ((1 - t) * (w i * dist y (x i) ^ 2) +
      t * (w i * dist z (x i) ^ 2) - t * (1 - t) * dist y z ^ 2 * w i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (dist_geodesic_sq_le y z (x i) ht) (h0 i hi)
    rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at h
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    h1, mul_one] at hle
  exact hle

theorem exists_bary {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases h : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (sconvex_sum_dist_sq s w x h.1 h.2).exists_min IsClosedConvexNonempty.univ
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (h.1 i hi) (sq_nonneg _)
    refine ⟨b, fun _ _ z => ?_⟩
    have := hb z trivial
    rw [dist_comm z b]
    linarith
  · exact ⟨Classical.arbitrary X, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩

end AbcFoundations.Hadamard.Barycenters
