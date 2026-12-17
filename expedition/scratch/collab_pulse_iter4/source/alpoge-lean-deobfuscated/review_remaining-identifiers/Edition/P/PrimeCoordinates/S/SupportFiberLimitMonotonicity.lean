/- Reading edition
Proves that support fiber limits are monotone under contractive morphisms and
superadditive for the gram pairing. It also shows they commute with subquotients under
equality hypotheses and preserve support radii, and that truncations approximate finite
families.
-/

module
public import P.Auxiliary.S.SubquotientFiltrationSteps
public import P.PrimeCoordinates.S.SupportFiberLimitReparametrization

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Approximation11
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (s : OnePoint K)

omit [Infinite K] in
private theorem contractive_step_le_smul {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (t : ℝ≥0) (a : ℝ) :
    π.app Unit ((t • x).step a) ≤ (t • y).step a := by
  rw [Filtration2.smul_eq_actOn, Filtration2.smul_eq_actOn, Filtration2.transformed_filtration_eq, Filtration2.transformed_filtration_eq]
  split_ifs <;> simp [Filtration2.step_const, h]
  split_ifs <;> simp [π.app_bot]

omit [Infinite K] in
theorem map_normalizeTrunc_step_le {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((normalizeTrunc R x).step a) ≤ (normalizeTrunc R y).step a := by
  simp only [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs <;> simp [h, π.app_bot]

theorem map_rescaledSupportFiber_step_le {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') (Λ : FrobeniusData K) (z' : OnePoint K → TriBits M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((rescaledSupportFiber Λ N z s f).step a) ≤ (rescaledSupportFiber Λ N z' s f).step a := by
  refine contractive_step_le_smul π (fun b => π.app_eval_step_le _ _ rfl (fun v c => ?_) (pointToModel_ne_zero _) b) _ a
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.onePointInverseIterate f)).equivFin.symm v).2
  refine map_normalizeTrunc_step_le π (contractive_step_le_smul π (hz _ ?_) _) _ c
  rwa [← hwv, FrobeniusData.up_down2]

theorem lax {M' : FiniteRankModel.{0} K} (π : ContractiveSupHom M M') (z' : OnePoint K → TriBits M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((supportFiberLimit p N z s).step a) ≤ (supportFiberLimit p N z' s).step a :=
  Filtration2.map_step_le_of_tendsto (π.app Unit).monotone (fun _ _ h => π.distBound2 h) (tendsto_supportFiberLimit p N z s)
    (tendsto_supportFiberLimit p N z' s) (fun f b => map_rescaledSupportFiber_step_le N z s π _ z' hz f b) a

theorem sum_gram_le_gram_support_fiber (V : TriBits M) : ∑ v ∈ N, pairing2 V (z v) ≤ pairing2 V (supportFiberLimit p N z s) := by
  have h := sum_gram_le_supportFiberLimit p N z s V
  rwa [inner_comm (supportFiberLimit p N z s), Finset.sum_congr rfl fun v _ => inner_comm (z v) V] at h

theorem support_fiber_restrict_of_gram_le (A : UnitSubobject M) (hA : pairing2 (Filtration2.indicator2 A) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 A) (z v)) :
    supportFiberLimit p N (fun v => subquotientFiltration A ⊥ bot_le (z v)) s = subquotientFiltration A ⊥ bot_le (supportFiberLimit p N z s) := by
  refine Filtration2.eq_of_le_of_degree_ge (fun a => ?_)
    (by simpa only [firstMoment_supportFiberLimit, degree_subquotientFiltration, Filtration2.indicator_bot, gram_zero_left4, sub_zero] using hA)
  obtain ⟨π, hπ⟩ := exists_inclusion_contractingHom A
  have e : ∀ T, upper_companion A ⊥ bot_le Unit (π.app Unit T) = T := fun T => by
    obtain ⟨S, rfl⟩ := surjective_subquotientMap A ⊥ bot_le Unit T; rw [hπ Unit, constPow_unit_eq, subquotientMap_inf_left]
  rw [subquotientFiltration_step, ← e ((supportFiberLimit p N _ s).step a)]
  exact (upper_companion A ⊥ bot_le Unit).monotone
    (lax p N _ s π z (fun v _ b => by rw [subquotientFiltration_step, hπ Unit]; exact inf_le_left) a)

theorem support_fiber_step_le_of_joint_maps {M' : FiniteRankModel.{0} K} {J : Type} (A : J → UnitSubobject M) (ρ : ∀ j, ContractiveSupHom (exists_lattice_matrix_factorization (A j) ⊥ bot_le) M')
    (inducedMap : UnitSubobject M → UnitSubobject M') (hgr : ∀ S H, inducedMap S ≤ H ↔ ∀ j, (ρ j).app Unit (upper_companion (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, pairing2 (Filtration2.indicator2 (A j)) (supportFiberLimit p N z s) ≤ ∑ v ∈ N, pairing2 (Filtration2.indicator2 (A j)) (z v))
    (z' : OnePoint K → TriBits M') (hz : ∀ v a, (z' v).step a = inducedMap ((z v).step a)) (a : ℝ) :
    inducedMap ((supportFiberLimit p N z s).step a) ≤ (supportFiberLimit p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← subquotientFiltration_step, ← support_fiber_restrict_of_gram_le p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => by rw [hz, subquotientFiltration_step]; exact (hgr _ _).1 le_rfl j) a

theorem bounded_supportFiberLimit {R : ℝ} (hz : ∀ v ∈ N, (z v).SupportedIn R) : (supportFiberLimit p N z s).SupportedIn (N.card * R) := by
  have hc : ∀ c : ℝ, supportFiberLimit p N (fun _ => (Filtration2.const c : TriBits M)) s = Filtration2.const (N.card * c) := fun c => by
    simpa only [Filtration2.zero_translate, supportFiberLimit_zero, Finset.sum_const, nsmul_eq_mul]
      using supportFiberLimit_translate p N (fun _ => (0 : TriBits M)) s fun _ => c
  refine Filtration2.bounded_iff_const_le.2 ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [hc, mul_neg] using supportFiberLimit_step_mono p N _ z s (fun v hWitness => (Filtration2.bounded_iff_const_le.1 (hz v hWitness)).1) a
  · simpa only [hc] using supportFiberLimit_step_mono p N z _ s (fun v hWitness => (Filtration2.bounded_iff_const_le.1 (hz v hWitness)).2) a

theorem quotient_support_fiber_dist_sq_le {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).SupportedIn R) (O : UnitSubobject M) :
    dist (subquotientFiltration ⊤ O le_top (supportFiberLimit p N z s)) (supportFiberLimit p N (fun v => subquotientFiltration ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, norm2 (z v)) * √(FiniteRankModel.size2 O) := by
  obtain ⟨π, hπ⟩ := exists_quotient_contractingHom O
  have hd := Filtration2.dist_sq_le_of_step_le (subquotientFiltration_bounded ⊤ O le_top (bounded_supportFiberLimit p N z s hz))
    (bounded_supportFiberLimit p N _ s fun v hWitness => subquotientFiltration_bounded ⊤ O le_top (hz v hWitness)) fun a => by
      rw [subquotientFiltration_step, ← hπ Unit]
      exact lax p N z s π _ (fun v _ b => by rw [hπ Unit, subquotientFiltration_step]) a
  simp only [firstMoment_supportFiberLimit, degree_subquotientFiltration, Filtration2.inner_indicator_top, Finset.sum_sub_distrib] at hd
  have h₂ : -∑ v ∈ N, pairing2 (Filtration2.indicator2 O) (z v) ≤ norm2 (Filtration2.indicator2 O) * ∑ v ∈ N, norm2 (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (abs_inner_le_norm_mul_norm _ _)
  have hD : ∑ v ∈ N, (z v).mean2 - ∑ v ∈ N, pairing2 (Filtration2.indicator2 O) (z v) - (∑ v ∈ N, (z v).mean2 -
      pairing2 (Filtration2.indicator2 O) (supportFiberLimit p N z s)) ≤ (2 * ∑ v ∈ N, norm2 (z v)) * norm2 (Filtration2.indicator2 O) := by
    linarith [(le_abs_self _).trans (abs_inner_le_norm_mul_norm (Filtration2.indicator2 O) (supportFiberLimit p N z s)),
      mul_le_mul_of_nonneg_left (norm_supportFiberLimit_le p N z s) (normOf_nonneg (Filtration2.indicator2 O))]
  have hO : norm2 (Filtration2.indicator2 O) = √(FiniteRankModel.size2 O) := by
    rw [← Real.sqrt_sq (normOf_nonneg (Filtration2.indicator2 O)), Filtration2.norm_indicator_sq]; rfl
  rw [← hO]
  exact hd.trans ((mul_le_mul_of_nonneg_left hD
    (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hR))).trans_eq (by ring))

omit [Infinite K] in
theorem exists_truncate_rep_stepsIn {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).truncate2 A) < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_finsetSum N fun v _ => Filtration2.tendsto_dist_truncate (z v)).eventually
    (gt_mem_nhds (by rwa [Finset.sum_const_zero]))).exists
  exact ⟨n, hn⟩

end AuxiliaryTheory.PrimeCoordinates.Approximation11
