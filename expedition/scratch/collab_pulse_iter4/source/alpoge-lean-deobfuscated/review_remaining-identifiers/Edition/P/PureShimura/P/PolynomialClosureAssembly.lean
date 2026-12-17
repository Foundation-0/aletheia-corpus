/- Reading edition
Combines the large-entry witness, embedding-domain correspondence, unipotent translation,
projective embeddings and exponential estimates to establish the polynomial closure
properties.
-/

import P.PureShimura.F.FiltrationStabilizerRelativeIndex
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Instances3 ShiftedBaseIndex
open L (harm ad_mul_vec_antisymm ad_neg)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K} {a h x y : Vec2 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : SquareMatrix n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (Vec2 n K)}
variable [CharZero K]
theorem polynomial_closure_of_inputs [PureShimuraBounds2.T.Sc] (p1 : PureShimura2.PadicLevelBounds.T.largeEntryWitnessStatement) (dom : PureShimura2.PadicLevelBounds.T.embeddingDomainCorrespondence) (un : PureShimura2.PadicLevelBounds.T.UnipotentWordTranslation) (fin : ProjectiveEmbeddingFromForms) (hNormSmul : PureShimura2.PadicLevelBounds.T.MainReduction3) (hReduce22 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) (structProps : structureProperties) : PureShimura2.PadicLevelBounds.T.polynomialClosureProperties := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, hNormSmul⟩ := hNormSmul n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, hNormSmul⟩ := hNormSmul c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, hReduce22⟩ := hReduce22 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨hOneLeB, d, ok⟩ := b1 pd.ok.1
  have hPowMono : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ hOneLeB
  obtain ⟨a, r, sp, hRSpec, rc, ⟨a', hAPrimeSpec, Q⟩, hRest⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((hPowMono (Nat.le_add_left _ _)).trans_lt l)
  have la := mono45 ((hNormSmul L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (hPowMono (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace hReduce22 := (hReduce22 n L K v b pd.ok.1).1
  have hPermFirst := pd.hOrderAux.1.1
  obtain ⟨h, x, E, F, B, hDomSpec2, hDomSpec⟩ := dom c (by omega) L K T R e μ a d hPermFirst pd.hOrderAux.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (structProps n n' L L' K T' R' e e' ψ d (b1 pd.ok.2).2.1 pd.hOrderAux.1 pd.hOrderAux.2.2).2.2
  replace hy : PointCountHypotheses R' e := ⟨hPermFirst, pd.hOrderAux.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 hNormSmul dom
  have hRangeIff : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, hPermFirst.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (hRangeIff _).2 (monoElt hPermFirst ((hRangeIff x).1 p) ((hRangeIff y).1 q))
  have hASet := (hRangeIff a).2 sp.2.2.1
  have hV := (hRangeIff h).2 hDomSpec2.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have hRhoPos : 0 < ρ := by rw [hρ]; positivity
  have hRhoPowBound : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have hRhoLeOne : ρ ≤ 1 := by
    by_contra! w
    exact (hRhoPowBound.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (hDomSpec 0 y q ((hRangeIff y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (hRangeIff y).1 p ▸ lo_le_of_wt_le ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (hDomSpec k _ (CellAssignment.mulVec_mem_weightSpace_of_intertwine (hPermFirst.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, hPermFirst.1])).2 (by omega)) q
  have key : ∀ u u', UniformResiduesBelowDepth L v c V a r u → UniformResiduesBelowDepth L v c V (-a) (b ^ C₁) u' → isAdmissiblePair L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub hASet hRSpec.le ((le_mul_of_one_le_left hRSpec.le (one_le_pow₀ (one_le_pow₀ hOneLeB))).trans
      (hρ.ge.trans (hRhoLeOne.trans (one_le_pow₀ hOneLeB))))).2
    have U' := (un (-a) _ (weightsBounded_neg sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem hASet) (by positivity)
      (hPowMono (k := C₁) (by omega))).2
    have w : ∀ u, UniformResiduesBelowDepth L v c V a r u → RationalPeriodMap v 1 u.1 := fun u p => by
      simpa using (mono30 (U u p).2.1 (hρ.ge.trans hRhoLeOne)).add entryBound_one
    exact ⟨(ModularImageIndex.mem_width_iff hRhoPos.le).2 ⟨hReduce22 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨hReduce22 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨hReduce22 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => mem_lowerFiltration_conj_iff d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨hAdjointPairs, hkAddTwo, hLower⟩ := key u u' p p'
  replace hLower := hLower 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at hLower
  have hSetMem := (hRangeIff _).1 (hkAddTwo.2.1 h hV)
  have hLoIff : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← mulVec_inv_mulVec2 u' y, ← segmentProfile, aut_mem_lo_iff hkAddTwo.1, hLower]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨hDomSpec2.ty, hDomSpec2.mem, mem_hom_iff_intertwines R' T' (R'.dec _).1 fun k o => (o ?_).elim, hSetMem,
    fun z => hDomSpec2.w.2.2.1 (by rw [← inv_mulVec_mulVec2 (u * u') h, z, mulVec_zero]), weightsBounded_aut hkAddTwo.1 hDomSpec2.w.2.2.2⟩, hRhoPos, hRhoPowBound, fun i =>
    ⟨fun y m s p q => ⟨_, (hLoIff i _).1 ((mulVec_inv_mulVec2 u y).symm ▸ m), width_mulVec_bounds hRhoPos.le (inv_mem hAdjointPairs) p q⟩,
      fun y m s p q => ⟨_, (hLoIff i y).2 m, width_mulVec_bounds hRhoPos.le hAdjointPairs p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.mem_roots_map_of_eval_eq_zero hSetMem o
    have := proj_mulVec_ad_mulVec_eq_smul R' (coroot_mem R' k) k ((u * u').1 *ᵥ h)
    rw [ad_mul_vec_antisymm, ad_conj_mulVec_eq_zero (y := R'.c k) d0 hkAddTwo ((hRangeIff _).2 (monoElt hPermFirst w (hy.conjIndex2 k w).1)) (w0 R' hAPrimeSpec (coroot_mem R' k)), neg_zero, mulVec_zero, eq_zero_of_zsmul_eq_zero, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (hRangeIff _).2 (by
    rw [mulVec_mulVec, CellAssignment.mem_centralizer_singleton_iff2.1 (is.1 m).2, ← mulVec_mulVec, (hRangeIff y).1 p])
  exact rel fin d hRhoPos hDomSpec2.w.2.2.2 hV (w0 R sp.1 hDomSpec2.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := hRest 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
