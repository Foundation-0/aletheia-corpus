module

public import AbcConjecture.Foundations.JetTheory.Rigidity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.UltraFactors
open HCone Hadamard
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

instance (x y : M.F) : IsFiniteMeasure (diffLaw x y) := by unfold diffLaw; infer_instance

theorem memLp_diffLaw (x y : M.F) : MemLp (fun t : ℝ => t) 2 (diffLaw x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((Fil.memLp_fst x y).sub (Fil.memLp_snd x y))

theorem integral_sq_diffLaw (x y : M.F) : ∫ t, t ^ 2 ∂diffLaw x y = dist x y ^ 2 := by
  rw [Fil.dist_sq, diffLaw, integral_map (by fun_prop) (by fun_prop)]

theorem diffLaw_univ (x y : M.F) : (diffLaw x y).real Set.univ = M.mass := by
  rw [diffLaw, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, Fil.jointLaw_univ]
  rfl

theorem integrable_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendsto_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem dist_sq_le_tail (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂diffLaw x y) + 2 * A ^ 2 * M.mass := by
  have int := integrable_tail (memLp_diffLaw x y) A
  rw [← integral_sq_diffLaw, ← diffLaw_univ x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (memLp_diffLaw x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem inner_box_self₂ {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] (V x : X) :
    ip V (x ⊞₂ V) = ip V x + ip V V := by
  have h₁ := dist_sq_eq V (V ⊞₂ x)
  rw [dist_box_self, nrm_box_sq] at h₁
  rw [box_comm, coneInner_self]
  linarith

theorem dRay_le_at (V x y : M.F) (t : ℝ≥0) : dRay V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem dRay_le_box (V x y : M.F) : dRay V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using dRay_le_at V x y 1

theorem dRay_of_add {V u u' : M.F} (h : ip V (u ⊞₂ u') = ip V u + ip V u') : dRay V u u' = dist u u' := by
  simp only [dRay, rig V u u' h, ciInf_const]

theorem dRay_box_of_add {V u u' : M.F} (h : ip V (u ⊞₂ u') = ip V u + ip V u') :
    dRay V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← box_smul_smul, one_smul]
  simp only [dRay, shift, rig V u u' h, ciInf_const]

theorem dRay_self_right (V x : M.F) : dRay V x V = dist x V := dRay_of_add (inner_box_self₂ V x)

theorem diffLaw_box (V u : M.F) : diffLaw (u ⊞₂ V) V = diffLaw u 0 := by
  simpa only [zero_box] using rig_diffLaw V u 0 (by simp)

theorem inner_sub_inner_le_dRay (V x u : M.F) :
    ip x u - ip V u ≤ (dist x V ^ 2 + nrm u ^ 2 - dRay V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (dRay_nonneg V x (u ⊞₂ V)) (dRay_le V x (u ⊞₂ V)) 2
  rw [dist_sq_eq, nrm_box_sq] at h₁
  have h₂ := coneInner_box_superadditive x u V
  rw [dist_sq_eq, coneInner_comm V u]
  linarith

theorem dist_sq_of_box {V x y z : M.F} (h : ip V (x ⊞₂ y) = ip V x + ip V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := rig V z V (inner_box_self₂ V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using smul_box_smul 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, dist_sq_eq, nrm_box_sq, nrm_smul, coneInner_smul_right, coneInner_comm _ V, h, dist_sq_eq, dist_sq_eq, dist_sq_eq,
    coneInner_comm x V, coneInner_comm y V]
  push_cast
  ring

theorem dRay_le_of_box {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : dRay V z x ≤ dist y V := by
  refine (dRay_le_box V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using dist_box x y x V

end AbcFoundations.JetTheory.UltraFactors
