import WallLaws

/-!
# One uniform return as the walls recede

Fix the tube and the stress estimates before choosing a limiting launch.
The compactness argument supplies a single error threshold valid for
all approximants, even when their launch errors do not vanish globally.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

open WallComparison

variable {A ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : Charts A} {q : ι → Path4 →ₗ[ℝ] F} {C : ℝ}
variable {K : Set E} {δ : ℝ}

/-- The unforced regular comparison required from the whole-space result. -/
def available (K : Set E) (δ : ℝ) : Prop :=
  ∀ f : E, Metric.infDist f K ≤ δ →
    ∃ d : Step, d.r^(1/4:ℝ) ≤ 1/20 ∧ (d.τ:EReal) < life f ∧
      ∃ Y ∈ K, dist (restart d.τ d.z d.r f) Y ≤ δ/8

set_option maxHeartbeats 900000 in
theorem parameters (h : UniformReturn K) (C : ℝ) (hc : 0 ≤ C) :
    ∃ δ > (0:ℝ), 12*C*δ ≤ 1/2 ∧ (∀ Y ∈ K, 2*δ ≤ ‖Y‖) ∧ available K δ := by
  obtain ⟨hne,hk,hz,d₀,hd₀,B,_,rate,go⟩ := h
  obtain ⟨y,hy,e⟩ := hk.exists_infDist_eq_dist hne 0
  let b := Metric.infDist (0:E) K
  have hb : 0 < b := by
    unfold b
    rw [e,dist_zero_left]
    exact norm_pos_iff.mpr (fun h0 => hz (h0 ▸ hy))
  let δ := min (min d₀ (b/2)) (1/(24*(C+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have le : δ ≤ d₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  refine ⟨δ,hd,?_,?_,?_⟩
  · have he := (le_div_iff₀ (by positivity : 0 < 24*(C+1))).mp
      (show δ ≤ 1/(24*(C+1)) from min_le_right _ _)
    nlinarith
  · intro Y hY
    have a : δ ≤ b/2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have k : b ≤ dist (0:E) Y := Metric.infDist_le_dist_of_mem hY
    rw [dist_zero_left] at k
    linarith only [a,k]
  intro f hf
  obtain ⟨T,z,t₁,t₂,zc,lifeT,ret⟩ := go f (hf.trans le)
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ Real.exp (-B) :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (Real.exp_pos _))
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ 1/4 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num))
  have lim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := lim.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/4)
  have hex : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ 1/4 ∧ r^(1/4:ℝ) ≤ 1/20 ∧
      r ≤ Real.exp (-B) ∧ B * Real.exp (Real.log r / B) ≤ δ/8 := by
    filter_upwards [self_mem_nhdsWithin, hs,
      ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/20)), hr,
      rate.eventually (ge_mem_nhds (by positivity : 0 < δ/8))]
      with r h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨r,hrp,hrs,hrk,hrr,hrl⟩ := hex.exists
  let τ := T-r^2/2
  have hτ : τ < T := sub_lt_self _ (by positivity)
  let d : Step := ⟨τ,z,r,by unfold τ; nlinarith,by linarith,zc,hrp,hrs⟩
  have hL : (d.τ:EReal) < life f := by rw [lifeT]; exact EReal.coe_lt_coe hτ
  obtain ⟨Y,hY,distY⟩ := hk.exists_infDist_eq_dist hne (restart d.τ d.z d.r f)
  exact ⟨d,hrk,hL,Y,hY,distY.symm.le.trans (((ret r hrp hrr).2).trans hrl)⟩

def Charts.returns (m : Charts A) (K : Set E) (δ : ℝ) (a : A) : Prop :=
  ∃ d : Step, d.r^(1/4:ℝ) ≤ 1/20 ∧ ∃ u, m.solves a d.τ u ∧
    ∃ Y ∈ K, dist (d.extract u) (freeHeat Y) ≤ δ/2

set_option maxHeartbeats 1300000 in
/-- A comparison along a subsequence with one fixed background pose. -/
theorem WallLaws.some_return (L : WallLaws m q C)
    (hd : 0 < δ) (hs : 12*C*δ ≤ 1/2) (go : available K δ)
    (a : ℕ → A) (ha : m.recedes a)
    (Y : E) (hY : Y ∈ K) (close : ∀ n, dist (m.free (a n)) (freeHeat Y) ≤ δ) :
    ∃ n, m.returns K δ (a n) := by
  obtain ⟨f,hf,φ,hφ,weak⟩ := L.compact_free a ha Y δ hd close
  have distf : Metric.infDist f K ≤ δ := (Metric.infDist_le_dist_of_mem hY).trans hf
  obtain ⟨d,hscale,hl,Z,hZ,hz⟩ := go f distf
  have bd (n : ℕ) : ‖m.free (a (φ n)) - freeHeat f‖ ≤ 3*δ := by
    rw [← dist_eq_norm]
    apply (dist_triangle _ (freeHeat Y) _).trans
    have h' := freeHeat_dist f Y
    rw [dist_comm (freeHeat f)] at h'
    linarith only [close (φ n), h', hf, hd]
  have hb : m.recedes (a ∘ φ) := by
    unfold Charts.recedes at ha
    have t := ha.comp hφ.tendsto_atTop
    exact t
  obtain ⟨n,u,sol,err⟩ := (L.comparison (a ∘ φ) hb δ hd hs f bd weak d hl).exists
  refine ⟨φ n,d,hscale,u,sol,Z,hZ,?_⟩
  let U := stopped f d.τ d.nonneg hl
  have zoom : dist (d.extract u) (d.extract U) ≤ (1/20)*(7*δ) := by
    refine (d.extract_dist u U).trans (mul_le_mul hscale ?_ dist_nonneg (by norm_num))
    rw [dist_eq_norm]
    exact err
  have pose : dist (d.extract U) (freeHeat Z) ≤ δ/8 := by
    unfold U
    rw [extract_stopped]
    exact (freeHeat_dist _ _).trans hz
  exact (dist_triangle _ (d.extract U) _).trans
    ((add_le_add zoom pose).trans (by linarith only [hd]))

set_option maxHeartbeats 1300000 in
/-- The threshold is uniform over all poses, launches and approximants. -/
theorem WallLaws.uniform (L : WallLaws m q C) (hk : IsCompact K)
    (hd : 0 < δ) (hs : 12*C*δ ≤ 1/2) (go : available K δ) :
    ∃ ε > (0:ℝ), ∀ a, m.error a < ε → m.nearPose K (δ/2) a → m.returns K δ a := by
  by_contra! neg
  choose a ha hpose bad using fun n : ℕ =>
    neg (1/((n:ℝ)+1)) (by positivity)
  have hr : m.recedes a :=
    squeeze_zero (fun n => L.nonnegative _) (fun n => (ha n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  unfold Charts.nearPose at hpose
  choose y hy disty using hpose
  obtain ⟨Y,hY,φ,hφ,conv⟩ := hk.tendsto_subseq hy
  have close := (Metric.tendsto_nhds.mp conv (δ/2) (half_pos hd))
  obtain ⟨N,hN⟩ := eventually_atTop.1 close
  let ψ : ℕ → ℕ := fun n => φ (n+N)
  have hψ : StrictMono ψ := hφ.comp (fun _ _ h => Nat.add_lt_add_right h N)
  have hh : m.recedes (a ∘ ψ) := by
    unfold Charts.recedes at hr
    have t := hr.comp hψ.tendsto_atTop
    exact t
  have lim (n : ℕ) : dist (m.free ((a ∘ ψ) n)) (freeHeat Y) ≤ δ := by
    have sub : dist (y (ψ n)) Y ≤ δ/2 := (hN (n+N) (Nat.le_add_left N n)).le
    exact (dist_triangle _ (freeHeat (y (ψ n))) _).trans
      ((add_le_add (disty _) ((freeHeat_dist _ _).trans sub)).trans_eq (add_halves δ))
  obtain ⟨n,ret⟩ := L.some_return hd hs go _ hh Y hY lim
  exact bad (ψ n) ret

#print axioms parameters
#print axioms WallLaws.some_return
#print axioms WallLaws.uniform

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
