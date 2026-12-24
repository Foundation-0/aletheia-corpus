/- Reading edition
Proves continuity of local pairings and Gram forms, closedness of the
supporting-filtration condition under limits, and how Frobenius iteration rescales
pairings, degrees and supporting conditions by Q(f).
-/

module
public import P.Auxiliary.S.SupportingFiltrationsForProjective

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace FrobeniusTheory
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem localPairing_sub_le2 (s : OnePoint K) (z z' : M.F) (ξ compositeMap : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.localPairing s z ξ - ProjectiveFiltration.localPairing s z' compositeMap ≤ dist z z' * norm2 ξ + norm2 z' * dist ξ compositeMap := by
  have h₁ := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm ξ s z z'
  have h₂ := ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist ξ compositeMap s z'
  linarith

theorem tendsto_localPairing {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → ProjectiveFiltration Λ M}
    {η : ProjectiveFiltration Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => ProjectiveFiltration.localPairing s (z i) (ξ i)) l (𝓝 (ProjectiveFiltration.localPairing s y η)) := by
  have hDistZYTendstoZero : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have hDistXiEtaTendstoZero : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => norm2 (z i)) l (𝓝 (norm2 y)) := hz.dist tendsto_const_nhds
  have hNormXiTendsto : Tendsto (fun i => norm2 (ξ i)) l (𝓝 (norm2 η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (norm2 (ξ i) + norm2 η) + (norm2 (z i) + norm2 y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (hDistZYTendstoZero.mul (hNormXiTendsto.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul hDistXiEtaTendstoZero)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := localPairing_sub_le2 s (z i) y (ξ i) η
  have b := localPairing_sub_le2 s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := normOf_nonneg (ξ i)
  have := normOf_nonneg η
  have := normOf_nonneg (z i)
  have := normOf_nonneg y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem tendsto_scaled_inner {α X : Type*} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => pairing2 (x i) (y i)) l (𝓝 (pairing2 a b)) :=
      by
  unfold pairing2 norm2
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → ProjectiveFiltration Λ M}

theorem cauchySeq_of_pointwise_tendsto (H : ∀ n, ProjectiveFiltration.IsSupportingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v hWitness => tendsto_iff_dist_tendsto_zero.1 (hz v hWitness)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).dist_le2 (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem filtration_condition_of_tendsto (H : ∀ n, ProjectiveFiltration.IsSupportingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : ProjectiveFiltration Λ M} (hg : Tendsto h atTop (𝓝 g)) : ProjectiveFiltration.IsSupportingFiltration N y g := by
  have hle : ∀ ξ : ProjectiveFiltration Λ M, ξ.HasFiniteDegree2 → ProjectiveFiltration.filtrationScore N y ξ ≤ pairing2 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v hWitness => tendsto_localPairing v (hz v hWitness) tendsto_const_nhds).sub_const ξ.degree4)
      (tendsto_scaled_inner tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, ProjectiveFiltration.localPairing v (y v) g - norm2 g ^ 2
  have hValueTendstoL : Tendsto (fun n => (h n).degree4) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v hWitness => tendsto_localPairing v (hz v hWitness) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold ProjectiveFiltration.filtrationScore norm2 at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' hValueTendstoL fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).extendedDegree) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal hValueTendstoL).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have hExtendedDegreeLeOfRealL : g.extendedDegree ≤ ENNReal.ofReal L := (ProjectiveFiltration.extendedDegree_le_liminf g h hg).trans_eq hD.liminf_eq
  have fin : g.HasFiniteDegree2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hExtendedDegreeLeOfRealL
  have hgd : g.degree4 ≤ L := ENNReal.toReal_le_of_le_ofReal hL hExtendedDegreeLeOfRealL
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (inner_self g)) ?_⟩
  delta ProjectiveFiltration.filtrationScore
  linarith

omit [Infinite K] in
theorem up_succ (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem up_zero (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem Q_succ (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold FrobeniusData.Q
  push_cast
  ring

omit [Infinite K] in
theorem frobeniusRoot_injective (f : ℕ) : Function.Injective (Λ.onePointInverseIterate f) := fun a b hab => by
  rw [← Λ.up_down2 f a, hab, Λ.up_down2]

theorem genericFiber_iterate_frobenius (f : ℕ) (ξ : ProjectiveFiltration Λ M) (s : OnePoint K) : (ProjectiveFiltration.iterateFrobenius2^[f] ξ).eval2 s = ξ.eval2 (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, up_zero]
  | succ f ih => rw [Function.iterate_succ_apply', ProjectiveFiltration.generic_fiber_iterate_frobenius, ih, up_succ f s]

theorem iterate_frobenius_pairing_and_degree (f : ℕ) (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (x : M.F) :
    pairing2 (ProjectiveFiltration.iterateFrobenius2^[f] ξ) (ProjectiveFiltration.iterateFrobenius2^[f] η) = pairing2 ξ η ∧ (ProjectiveFiltration.iterateFrobenius2^[f] ξ).extendedDegree = Λ.Q f * ξ.extendedDegree ∧
      ProjectiveFiltration.localPairing s (Λ.Q f • x) (ProjectiveFiltration.iterateFrobenius2^[f] ξ) = Λ.Q f * ProjectiveFiltration.localPairing (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [FrobeniusData.Q, up_zero]
  | succ f ih =>
    obtain ⟨hInductionPairing, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨hFrobeniusPairing, d2, c2⟩ := ProjectiveFiltration.frobenius_pairing_formulas (ProjectiveFiltration.iterateFrobenius2^[f] ξ) (ProjectiveFiltration.iterateFrobenius2^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨hFrobeniusPairing.trans hInductionPairing, ?_, ?_⟩
    · rw [d2, d1, Q_succ]
      push_cast
      ring
    · rw [Q_succ, mul_smul, c2, c1, up_succ f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem filtration_score_insert {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.filtrationScore (insert s N) y' ξ = ProjectiveFiltration.localPairing s (y' s) ξ + ProjectiveFiltration.filtrationScore N y ξ := by
  have : ∑ v ∈ N, ProjectiveFiltration.localPairing v (y' v) ξ = ∑ v ∈ N, ProjectiveFiltration.localPairing v (y v) ξ :=
    Finset.sum_congr rfl fun v hWitness => by rw [e v hWitness]
  delta ProjectiveFiltration.filtrationScore
  rw [Finset.sum_insert hs, this]
  ring

theorem filtrationScore_iterate_frobenius (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.filtrationScore (N.image (Λ.onePointInverseIterate f)) (fun v => Λ.Q f • y (Λ.up f v)) (ProjectiveFiltration.iterateFrobenius2^[f] ξ) = Λ.Q f * ProjectiveFiltration.filtrationScore N y ξ :=
      by
  have hc : ∀ v, ProjectiveFiltration.localPairing (Λ.onePointInverseIterate f v) (Λ.Q f • y (Λ.up f (Λ.onePointInverseIterate f v))) (ProjectiveFiltration.iterateFrobenius2^[f] ξ) =
      Λ.Q f * ProjectiveFiltration.localPairing v (y v) ξ := fun v => by
    rw [(iterate_frobenius_pairing_and_degree f ξ ξ _ _).2.2, Λ.up_down2]
  have hd : (ProjectiveFiltration.iterateFrobenius2^[f] ξ).degree4 = Λ.Q f * ξ.degree4 := by
    show ((ProjectiveFiltration.iterateFrobenius2^[f] ξ).extendedDegree).toReal = (Λ.Q f : ℝ) * ξ.extendedDegree.toReal
    rw [(iterate_frobenius_pairing_and_degree f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta ProjectiveFiltration.filtrationScore
  simp only [Finset.sum_image fun a _ b _ hab => frobeniusRoot_injective f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem descend_filtration_condition (f : ℕ) {g : ProjectiveFiltration Λ M}
    (H : ProjectiveFiltration.IsSupportingFiltration (N.image (Λ.onePointInverseIterate f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • ProjectiveFiltration.iterateFrobenius2^[f] g)) :
    ProjectiveFiltration.IsSupportingFiltration N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.qpow_pos f
  have hIterateDegreeScale : ∀ ξ : ProjectiveFiltration Λ M, (ProjectiveFiltration.iterateFrobenius2^[f] ξ).extendedDegree = Λ.Q f * ξ.extendedDegree :=
    fun ξ => (iterate_frobenius_pairing_and_degree f ξ ξ OnePoint.infty 0).2.1
  have hIterateNormEq : ∀ ξ : ProjectiveFiltration Λ M, norm2 (ProjectiveFiltration.iterateFrobenius2^[f] ξ) = norm2 ξ := fun ξ => by
    have := (iterate_frobenius_pairing_and_degree f ξ ξ OnePoint.infty 0).1
    rw [inner_self, inner_self] at this
    exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 this
  have fin : g.HasFiniteDegree2 := by
    intro htop
    have h1 : (Λ.Q f • ProjectiveFiltration.iterateFrobenius2^[f] g).extendedDegree ≠ ∞ := H.fin
    simp [ProjectiveFiltration.extended_degree_smul, hIterateDegreeScale, htop, (Λ.qpow_pos f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [hIterateDegreeScale]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [filtrationScore_iterate_frobenius, inner_smul_right2, (iterate_frobenius_pairing_and_degree f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [ProjectiveFiltration.filtrationScore_smul, filtrationScore_iterate_frobenius, normOf_smul, hIterateNormEq] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * ProjectiveFiltration.filtrationScore N y g) = Λ.Q f * (Λ.Q f * norm2 g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end FrobeniusTheory
end LocalModels
end AuxiliaryTheory
