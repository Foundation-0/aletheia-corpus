/- Reading edition
Shows period representations transfer from a base point to every point of its associated
domain, and assembles the bounded affine subspace lift from Hermitian and extension
inputs.
-/

import P.PureShimura.C.CartanGeneratorsAndSimplicity
import P.PureShimura.A.ArithmeticPointBoundInputs
import P.SpecialSubvarieties.H.HermitianDomainTransferConditions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Top.U
open Matrix Module PureShimura2.L PureShimura2.Lie

theorem periodRepresentation_of_mem_domain (l1 : Siegel2.coefficientNorm2) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) {n g m : ℕ} {L : LieLattice2 n} {J y : Vec2 n ℝ} (c : HermitianTransfer.PeriodRepresentation L J g m) (h : y ∈ hermitianDomain2 L J) :
    Nonempty (HermitianTransfer.PeriodRepresentation L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, hcLe2 := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem nonperiodic_case_of_period_bounds (l1 : Siegel2.coefficientNorm2) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (hc : Comparison2) (fix_advice : boundedFullFrameExists) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (symInput : MinusculeAbelianDichotomy) (hundred_le_lam : boundedCommonFieldExtension) (ext : rationalEmbeddingExtension) (mv : boundedWeightRealization)
    (ignoreExtra : SubdataAndModularForms.positiveRepresentationTraceBounds) : GeometricPointStabilizers.boundedAffineSubspaceLift := fun D s hs => by
  obtain ⟨J, x, E', r, A, hA, P, y⟩ := fix_advice _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have hXEqComponent : D.X = hermitianDomain2 D.L J := connectedComponentIn_eq x
  obtain ⟨hNotLeft, hNotRight⟩ := not_or.1 fun h => hs (let ⟨g, m, ⟨c⟩⟩ := (cast_val_of_dvd _ _ _ x' _ _ _ P hA).1 h
    ⟨g, m, periodRepresentation_of_mem_domain l1 on c (hXEqComponent.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := exists_weight_coord_ne_zero P x' hNotLeft
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (symInput r A (Set.range P.μ) P.isActiveSlot.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left hNotRight with h | h | h
    · exact (symm_and_size_of_equiv h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (symm_and_size_of_equiv h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(symm_and_size_of_equiv h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := hProjMono hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := hundred_le_lam {E'} (D.n + k + 3) (by simpa using hA)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := hA.1
  have hFinrankPos : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P hA cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ blockIndex_refl
  have i := injective_of_rank_eq a.1
  refine ⟨D', _, (killingMatrix2 D'.L ℤ).det.natAbs, ⟨f, E, singleBlockFrame P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (blockIndex_trans (w σ).1 v),
    p, p1, p2, fun ν n1 hnBound g g1 g2 => sp ν n1 hnBound g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    ignoreExtra D' ⟨fun h => z (funext fun i => ?_), (hasFiniteDegreeSteps_of_frame P' D'.mem).2⟩ (exists_noncentral_commutant P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (hXEqComponent.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.third_joint_of_generation_and_bounds σ' i
    rw [show permutationTags D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), monoElt, ad_zero, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (EndomorphismLevelData.discriminant_ne_zero_of_adjoint P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end PureShimura2.Top.U
