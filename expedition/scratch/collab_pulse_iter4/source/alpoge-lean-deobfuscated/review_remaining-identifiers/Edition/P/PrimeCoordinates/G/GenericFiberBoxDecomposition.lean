/- Reading edition
Shows that the generic fiber of the shifted support filtration equals a scaled unit-action
filtration box-summed with the original fiber, controlled by projected step bounds from
jet-constrained polynomial data.
-/

module
public import P.PrimeCoordinates.G.GradedSLTwoModelFromFiltrations
public import P.PrimeCoordinates.S.SupportFiltrationsAsLatticeSections
public import P.PrimeCoordinates.S.Sl2RationalFunctionJetFactorization
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
open LocalModels MetricCone
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteRankModel.{0} K} {m k : ℕ} {S : SL2GradedModel M} (hS : S.toIntegerGrading.boundedStepSet m)
  {D D' : Data2 M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = chartMatrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.BoundedTensorSublattice ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.pointFiltration (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : AffineCompatible b (fun v => weylOrUnipotent (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, RegularAt3 (s : OnePoint K) ((g * (diagonalTorus t * upperUnipotent β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonalTorus t * upperUnipotent β)) i j))
include hS hg hg' hy hz hc h₀

theorem map_proj_mem_shifted_generic_fiber_step {c : ℤ} {x : M.W} (hx : x ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ toSubmodule2 ((D'.supportFiltration.eval2 (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := exists_measurable_rep S hS
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := exists_restricted_action hg hx
  have hProjectionResult := R.smul_compat s _ g₀ h₀ _ _ (specializesTo_baseChange (R.π i) hwx)
  rw [hρ, hπ] at hProjectionResult
  refine mem_genericFiber_step_of_mem_gen (hg' ▸ hg) (R.ratAction_mul_borel_mem_gen hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) hProjectionResult
  · exact hR ▸ stable_to_submodule S hS (hy v a)
  · exact (hπ i x).symm ▸ toSubmodule_mono ((hy v a).1 i) (mem_to_submodule_map_iff.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, component2, hz, SL2GradedModel.pointFiltration]
    convert action_proj_mem_box_step S (weylOrUnipotent (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem basic_companion (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • unitAction (S.ρ g₀) S.toIntegerGrading.filtration).step a ⊓ (D.supportFiltration.eval2 (s, 1)).step a' ≤
      (D'.supportFiltration.eval2 (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.toSubmoduleModel.endomorphismAlgebra => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine le_of_to_submodule_le fun y hy' => ?_
  have h₁ := toSubmodule_mono inf_le_left hy'
  rw [← unitAction_smul, unitAction_step] at h₁
  obtain ⟨u, hu, rfl⟩ := mem_to_submodule_map_iff.1 h₁
  have hu' : u ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := toSubmodule_mono ((endo_preserves_sections_and_fibers D (S.ρ g₀⁻¹).1 fun v a => S.stab_of_invariant (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (mem_to_submodule_map_iff.2 ⟨_, toSubmodule_mono inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.supportFiltration_eval_step, LocalModels.Data2.stepIndex, Int.ceil_intCast] using this
  rw [← sum_Ico_proj_apply hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine toSubmodule_mono ((D'.supportFiltration.eval2 (s, 1)).anti ?_) (map_proj_mem_shifted_generic_fiber_step hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [le_of_mem_scaled_filtration_step hu h0, Int.le_ceil a']

theorem genericFiber_eq_unitAction_box :
    D'.supportFiltration.eval2 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • unitAction (S.ρ g₀) S.toIntegerGrading.filtration ⊞₂ D.supportFiltration.eval2 (s, 1) := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (basic_companion hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [Filtration2.degree_box, Filtration2.degree_smul, firstMoment_unitAction, ← S.projective_filtration_zero, D.supportFiltration_degree_eq_sum hp, D'.supportFiltration_degree_eq_sum hp, hz, firstMoment_pointFiltration]

omit hc h₀ in
theorem genericFiber_eq_pointFiltration_box {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteVanishingProduct n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (growthLabelVertex : f * y = f' * x) (s : K) :
    D'.supportFiltration.eval2 (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.pointFiltration (projectivePairEval f f' s) ⊞₂ D.supportFiltration.eval2 (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := exists_affineCompatible_of_jets (injective_chart_parameter hg) hG h h' hd
  have hcol : polyToRatFunc f * g 1 0 = polyToRatFunc f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, growthLabelVertex]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := exists_triangular_factorization hf hcol s
  rw [genericFiber_eq_unitAction_box hS hg hg' hy hz hc h₀, S.unit_action_eq_projective_filtration, f₀, f₁]; rfl

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
