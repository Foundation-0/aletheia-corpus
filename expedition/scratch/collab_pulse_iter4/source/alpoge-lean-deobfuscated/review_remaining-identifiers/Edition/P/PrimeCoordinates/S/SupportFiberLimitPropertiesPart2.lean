/- Reading edition
Studies the limit of Frobenius-iterated support fibers over a finite set of projective
points. Proves that it matches truncated fibers, is Lipschitz, adds first moments, and is
equivariant under translation, Frobenius and GL2.
-/

module
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
import P.PrimeCoordinates.E.EnumeratedNodeSetInterpolation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels FibreLimits
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
theorem truncatedSupportFiber_eq_filtration {k : ℕ} (D : Data2 M k) (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : truncatedSupportFiber N z R s = D.supportFiltration.eval2 (point2 s) := by
  exact (Enumerates.truncatedSupportFiber_eq_filtration (nd := ⟨nd, injective_nodes_of_vanishing D hg⟩) hN z s R).trans
    (genericFiber_eq_chartInterp _ (fun v => z (nd v)) R s D hg fun v => by rw [← hz v, ((D.int v).mono (hR v)).normalizeTrunc]).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M) (s : OnePoint K)
private theorem support_fiber_limit_eq_finset_enum : supportFiberLimit p N z s = fibreLimit p (finsetEnum N) (fun v => z (finsetEnum N v)) s := (enumerates_finsetEnum N).supportFiberLimit_add_weighted z s p
omit [Infinite K] in
theorem frobenius_fixes_prime_points [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    invFrobeniusPow p e (embed2 (K := K) p v) = embed2 p v ∧ (FrobeniusData.iterateFrobenius2 K p).up e (embed2 (K := K) p v) = embed2 p v := by
  have up : (FrobeniusData.iterateFrobenius2 K p).up e (embed2 (K := K) p v) = embed2 p v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg some <| Function.iterate_fixed (f := ⇑(frobeniusEquiv K p))
        (by rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ZMod.pow_card]) e
  exact ⟨(congrArg (invFrobeniusPow p e) up).symm.trans (FrobeniusData.down_up2 ..), up⟩
theorem tendsto_supportFiberLimit : Tendsto (rescaledSupportFiber (FrobeniusData.iterateFrobenius2 K p) N z s) atTop (𝓝 (supportFiberLimit p N z s)) := by
  rw [(enumerates_finsetEnum N).rescaledSupportFiber_eq_approxFibre, support_fiber_limit_eq_finset_enum]; exact tendsto_fibreLimit p ..
theorem supportFiberLimit_eq_truncated {R : ℕ} (hz : ∀ v ∈ N, IsIntegerStep (z v) R) : supportFiberLimit p N z s = truncatedSupportFiber N z R s := by
  rw [support_fiber_limit_eq_finset_enum, (enumerates_finsetEnum N).truncatedSupportFiber_eq_filtration]
  exact fibreLimit_eq_chartInterp_of_grid p _ _ s fun i => hz _ ((enumerates_finsetEnum N).mem_hom_iff_intertwines i)
theorem supportFiberLimit_eq_filtration {k : ℕ} (D : Data2 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : supportFiberLimit p N z s = D.supportFiltration.eval2 (point2 s) := by
  have hR : ∀ v, D.R v ≤ D.degree2 := fun v => Finset.single_le_sum (by simp) (by simp)
  refine (supportFiberLimit_eq_truncated p N z s fun v hWitness => ?_).trans (truncatedSupportFiber_eq_filtration D N z _ nd hN hg hz hR s)
  obtain ⟨i, rfl⟩ := (hN v).1 hWitness
  exact hz i ▸ (D.int i).mono (hR i)
theorem supportFiberLimit_congr (h : ∀ v ∈ N, z v = z' v) : supportFiberLimit p N z s = supportFiberLimit p N z' s := by
  simp only [support_fiber_limit_eq_finset_enum, h _ ((enumerates_finsetEnum N).mem_hom_iff_intertwines _)]
theorem supportFiberLimit_subset_zero {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    supportFiberLimit p N' z s = supportFiberLimit p N z s := by
  obtain ⟨e, hn, out⟩ := (enumerates_finsetEnum N).exists_embedding_of_subset (enumerates_finsetEnum N') h
  rw [(enumerates_finsetEnum N').supportFiberLimit_add_weighted z s p, support_fiber_limit_eq_finset_enum]
  exact fibreLimit_extend_zero p _ _ s e hn (by simp [hn]) fun w hw => h0 _ ((enumerates_finsetEnum N').mem_hom_iff_intertwines w) (out w hw)
theorem dist_supportFiberLimit_le : dist (supportFiberLimit p N z s) (supportFiberLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [support_fiber_limit_eq_finset_enum, support_fiber_limit_eq_finset_enum, (enumerates_finsetEnum N).sum_eq_sum_enum]; exact dist_fibreLimit_le p ..
theorem supportFiberLimit_zero : supportFiberLimit p N (fun _ => (0 : TriBits M)) s = 0 := by
  rw [supportFiberLimit_subset_zero p _ s (Finset.empty_subset N) fun _ _ _ => rfl, support_fiber_limit_eq_finset_enum]
  exact fibreLimit_zero p ..
theorem norm_supportFiberLimit_le : norm2 (supportFiberLimit p N z s) ≤ ∑ v ∈ N, norm2 (z v) := by
  simpa only [norm2, supportFiberLimit_zero] using dist_supportFiberLimit_le p N z (fun _ => 0) s
theorem sum_gram_le_supportFiberLimit (u : TriBits M) : ∑ v ∈ N, pairing2 (z v) u ≤ pairing2 (supportFiberLimit p N z s) u := by
  rw [support_fiber_limit_eq_finset_enum, (enumerates_finsetEnum N).sum_eq_sum_enum]; exact sum_gram_le_fibreLimit p _ _ s u
theorem firstMoment_supportFiberLimit : (supportFiberLimit p N z s).mean2 = ∑ v ∈ N, (z v).mean2 := by
  rw [support_fiber_limit_eq_finset_enum, (enumerates_finsetEnum N).sum_eq_sum_enum]; exact firstMoment_fibreLimit p ..
theorem extendedGroupLaw_indep (s' : OnePoint K) : (supportFiberLimit p N z s).extendedGroupLaw = (supportFiberLimit p N z s').extendedGroupLaw := by
  rw [support_fiber_limit_eq_finset_enum, support_fiber_limit_eq_finset_enum]; exact groupLaw_fibreLimit_indep p _ _ s s'
theorem norm_supportFiberLimit_indep (s' : OnePoint K) : norm2 (supportFiberLimit p N z s) = norm2 (supportFiberLimit p N z s') := by
  have h := congrArg (fun μ : Measure ℝ => ∫ a, a ^ 2 ∂μ) (extendedGroupLaw_indep p N z s s')
  simp only [← Filtration2.norm_sq_eq_integral_sq] at h
  exact (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 h
theorem supportFiberLimit_step_mono (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (supportFiberLimit p N z s).step a ≤ (supportFiberLimit p N z' s).step a := by
  rw [support_fiber_limit_eq_finset_enum, support_fiber_limit_eq_finset_enum]
  exact fibreLimit_mono p _ _ _ s (fun i => h _ ((enumerates_finsetEnum N).mem_hom_iff_intertwines i)) a
theorem supportFiberLimit_translate (c : OnePoint K → ℝ) :
    supportFiberLimit p N (fun v => (z v).translate2 (c v)) s = (supportFiberLimit p N z s).translate2 (∑ v ∈ N, c v) := by
  rw [support_fiber_limit_eq_finset_enum, support_fiber_limit_eq_finset_enum, (enumerates_finsetEnum N).sum_eq_sum_enum]; exact fibreLimit_translate p _ _ s _
theorem supportFiberLimit_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : supportFiberLimit p {a, b} z s = z a ⊞₂ z b := by
  let nd : Fin 2 ↪ OnePoint K := ⟨![a, b], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hr : Enumerates nd {a, b} := fun v => by simp [nd, Fin.exists_fin_two, @eq_comm _ v]; rfl
  rw [hr.supportFiberLimit_add_weighted]; exact fibreLimit_two p ..
theorem supportFiberLimit_singleton (a : OnePoint K) : supportFiberLimit p {a} z s = z a := by
  have hr : Enumerates (⟨fun _ => a, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ OnePoint K) {a} := fun v => by
    simp [@eq_comm _ v]; rfl
  rw [hr.supportFiberLimit_add_weighted]; exact fibreLimit_one p ..
theorem supportFiberLimit_frobenius [DecidableEq (OnePoint K)] (e : ℕ) :
    supportFiberLimit p (N.image (invFrobeniusPow p e)) (fun v => (p : ℝ≥0) ^ e • z ((FrobeniusData.iterateFrobenius2 K p).up e v)) (invFrobeniusPow p e s) =
      (p : ℝ≥0) ^ e • supportFiberLimit p N z s := by
  have hr : Enumerates ((finsetEnum N).trans (frobIterEmbedding (FrobeniusData.iterateFrobenius2 K p) e)) (N.image (invFrobeniusPow p e)) := (enumerates_finsetEnum N).imported_height_final_tail _
  rw [hr.supportFiberLimit_add_weighted, support_fiber_limit_eq_finset_enum]
  simpa only [Function.Embedding.trans_apply, frobIterEmbedding, Function.Embedding.coeFn_mk, FrobeniusData.up_down2, frobeniusScale_eq_pow] using
    fibreLimit_frob_scale p (finsetEnum N) (fun i => z (finsetEnum N i)) s e
theorem supportFiberLimit_prime_smul [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    supportFiberLimit p (C.map (embed2 p)) (fun v => (p : ℝ≥0) ^ e • z v) (invFrobeniusPow p e s) =
      (p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) z s := by
  classical
  have hC : (C.map (embed2 p)).image (invFrobeniusPow p e) = C.map (embed2 (K := K) p) := by ext w; simp [frobenius_fixes_prime_points]
  rw [← supportFiberLimit_frobenius, hC]
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hWitness
  rw [(frobenius_fixes_prime_points p e u).2]
theorem supportFiberLimit_GL_invariant [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    supportFiberLimit p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = supportFiberLimit p N z s := by
  have hr : Enumerates ((finsetEnum N).trans ⟨_, MulAction.injective γ⟩) (N.image (γ • ·)) := (enumerates_finsetEnum N).imported_height_final_tail _
  rw [hr.supportFiberLimit_add_weighted, support_fiber_limit_eq_finset_enum]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, inv_smul_smul]
  exact fibreLimit_gl_smul p _ _ s γ fun _ => rfl
theorem supportFiberLimit_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    supportFiberLimit p N (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) s = FiniteRankModel.mapFiltration φ hφ (supportFiberLimit p N z s) := by
  rw [support_fiber_limit_eq_finset_enum, support_fiber_limit_eq_finset_enum]; exact fibreLimit_hom_map p _ _ s φ hφ
end AuxiliaryTheory.PrimeCoordinates
