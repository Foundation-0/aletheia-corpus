/- Reading edition
Bounds the metric distance between the reflected gathered chain sum and its positive-index
tail sum by the square root of the weight-level pairing plus an inverse power error.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_gatheredChain_tail_le : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r F → ∀ (cF : ℕ) (K : GluedChainSetup E m r F cF),
      dist (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3))
          (E.S.reduce2 (E.combinedOutput (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.weight3 (K.G.n - i.1.1))
            (fun i => K.G.stepModulus i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 hmLe hmn hr1 hrBound hch cF K
  classical
  set G := K.G with hGEq2
  set n := G.n with hnEq2
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set radiusBound : ℕ → E.w.W.M.F := fun j => E.ℛ.evalOrZero (K.C.weight3 (n - j)) (G.stepModulus j) (G.X j) with hPolarY2
  have hAdmissible : ∀ j, ShiftChainCondition E.w E.sc E.depth6 E.B m (K.C.weight3 (n - j)) := fun j => K.pairModel_property _ (Nat.sub_le _ _)
  have hNondegX : Uniform2 fun o (j : Fin n) => G.X j o := by
    have h0 := G.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (nondegenerate_family_iff (E := fun j : Fin n => G.X j)).1 hNondegX
  have hAdm : ∀ j : Fin n, IsAdmissibleExtension E.w E.sc m (G.stepModulus j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.isDense
  obtain ⟨𝒦, hK, hKBound, -⟩ := exists_flatSubcone_of_indep (W := E.w.W) hI (x := fun j : Fin n => radiusBound j)
    (fun j => ⟨E.ℛ.outputNode _ (hAdmissible j) (hAdm j) (hu j), E.ℛ.fix _ (hAdmissible j) (hAdm j) (hu j)⟩)
  have hMemK : ∀ j < n, radiusBound j ∈ 𝒦 := fun j hj => hKBound ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : gatheredChainSum E.ℛ G K.C.weight3 = radiusBound 0 ⊞₂ coneSum s radiusBound := by
    show coneSum (Finset.range n) radiusBound = _
    rw [hrange]
    exact AuxiliaryTheory.PrimeCoordinates.finset_box_sum_insert_of_flat hK h0s fun j hj => hMemK j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have hEBound : E.combinedOutput (fun i : {j : Fin n // 1 ≤ j.1} => K.C.weight3 (n - i.1.1)) (fun i => G.stepModulus i.1.1)
      (fun i => G.X i.1.1) = coneSum s radiusBound := by
    rw [hs, AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.cone_sum_map hK emb (fun i _ => hMemK _ i.1.2)]
    rfl
  rw [hEBound, hsplit]
  refine (ZeroEstimates.Field.ReductionData6.reduceFiltration_dist_le E.S.res _ _).trans ?_
  have hDistBound : dist (radiusBound 0 ⊞₂ coneSum s radiusBound) (coneSum s radiusBound) ≤ norm2 (radiusBound 0) := by
    have h := dist_box_eq_of_compatible (radiusBound 0) (coneSum s radiusBound) 0 (coneSum s radiusBound)
    rw [zero_box, dist_self, add_zero] at h
    exact h
  refine hDistBound.trans ?_
  have hTwoLe : 2 ≤ E.depth6 := le_trans (by omega) hE.1
  have hP : K.C.weight3 (n - 0) = E.weightLevelSet (F r) := by
    rw [Nat.sub_zero, K.weightEq n le_rfl, hn]
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) hTwoLe (hAdmissible 0) (hAdmissible 0) (hAdm ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [MetricCone.inner_self] at h1
  have hUpper := (abs_le.mp h1).2
  change norm2 (radiusBound 0) ≤ _
  have h2 : norm2 (radiusBound 0) ^ 2 - totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : norm2 (radiusBound 0) ^ 2 - totalCrossEnergy m (K.C.weight3 (n - 0)) (K.C.weight3 (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := hUpper
    rwa [hP] at h3
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ hOneLeZ (by omega)
    linarith
  have hTPos : 0 < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hZPowAux : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos hOneLeZ) k
  have hESmall : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hTPowPos : 0 < E.sc.T ^ E.depth6 := pow_pos hTPos _
    have hZPowSqPos : 0 < (E.Z ^ k) ^ 2 := pow_pos hZPowAux 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.depth6 := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ hZPowAux.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hE.1
      nlinarith [pow_pos hTPos 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.depth6 := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ hTPowPos, inv_mul_eq_div, le_div_iff₀ hZPowSqPos]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 hZPowAux.le
  have hsq : norm2 (radiusBound 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, hESmall]
  exact (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end ZetaTheory.GluedChainBounds

end
