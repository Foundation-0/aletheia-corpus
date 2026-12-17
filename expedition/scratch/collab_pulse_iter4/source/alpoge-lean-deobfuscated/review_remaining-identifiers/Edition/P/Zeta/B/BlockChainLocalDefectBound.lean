/- Reading edition
Reindexes block index sets as ranges, embeds Frobenius-lifted jet images into a normal
chain, and combines these to bound the local defect of the block family from below.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights
public import P.Zeta.P.PadicJetRelativeIndexBound
public import P.Zeta.S.StackedSelectionDefectBound
public import P.Zeta.N.NodePolynomialDivisionLifts
public import P.Zeta.I.IteratedComapChainRelations
public import P.Zeta.L.LocalInverseSeriesAndLifts
public import P.Zeta.C.ChainImageInLocalSum

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone
open scoped ENNReal NNReal

namespace BlockChain

theorem map_zero_eq_bot (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← SubmoduleModel.Sub.map_map2, h1, SubmoduleModel.Sub.map_bot2]

theorem sum_block_indices_eq_range {M : Type} [AddCommMonoid M] {radius8 b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8)
    (f : ℕ → M) :
    ∑ i ∈ sampledJetOrders radius8 b, f i = ∑ t ∈ Finset.range (2 * radius8 / b), f (2 * radius8 - t * b) := by
  unfold sampledJetOrders
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * radius8 / b * b = 2 * radius8 := Nat.div_mul_cancel hBDvd
  refine Finset.sum_nbij' (fun s => 2 * radius8 / b - s) (fun t => 2 * radius8 / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * radius8 / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem block_index_from_range {b t : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8) (ht : t < 2 * F.radius8 / b) :
    t * b + b ≤ 2 * F.radius8 ∧ 2 * F.radius8 - t * b ∈ sampledJetOrders F.radius8 b := by
  have hnb : 2 * F.radius8 / b * b = 2 * F.radius8 := Nat.div_mul_cancel hBDvd
  have h1 : (t + 1) * b ≤ 2 * F.radius8 / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold sampledJetOrders
  refine Finset.mem_image.2 ⟨2 * F.radius8 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem jet_image_le_chain (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8)
    (B : ℕ → SaturatedFamily A.M) {t : ℕ} (ht : t < 2 * F.radius8 / b) (e : ℕ) :
    (A.placeImage ℓ ((B (2 * F.radius8 - t * b)).b e)).map (F.taylorCoeffMatrix2 b e) ≤
      (comapChain (A.pl ℓ).T (A.placeImage ℓ ((F.stackedSampledJets b B).map (intMatrixCast ℚ F.nodeInterpolationMatrix))) (fun s => divCoeffMatrix F b (s * b)) t).map
        (divCoeffMatrix F b (t * b)) := by
  obtain ⟨hR, hi⟩ := block_index_from_range F hb hBDvd ht
  rw [← divCoeffMatrix_mul_lift F (m := t * b) hR e, ← SubmoduleModel.Sub.map_map2]
  apply SubmoduleModel.Sub.map_mono2
  have hsub : 2 * F.radius8 - (2 * F.radius8 - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := map_lift_le_map_projector F hb hBDvd B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.placeImage ℓ ((B (2 * F.radius8 - t * b)).b e)).map (lift F (t * b) e) ≤
      comapChain (A.pl ℓ).T (A.placeImage ℓ ((F.stackedSampledJets b B).map (intMatrixCast ℚ F.nodeInterpolationMatrix))) (fun s => divCoeffMatrix F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have hSMulAddBLeTMul : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.placeImage ℓ ((B (2 * F.radius8 - t * b)).b e)).map (lift F (t * b) e)).map
        (divCoeffMatrix F b (s * b)) = ⊥ := by
      rw [SubmoduleModel.Sub.map_map2, divCoeffMatrix_mul_lift_eq_zero F hSMulAddBLeTMul e, map_zero_eq_bot]
    exact SubmoduleModel.Sub.map_le_iff_le_comap3.1 h0.le

theorem ofReal_sum_le_sum_ofReal (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end BlockChain

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

open BlockChain in
theorem local_defect_lower_bound3 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8) {B : ℕ → SaturatedFamily A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    ENNReal.ofReal (1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) ≤
      A.localMapDefect ℓ F.nodeInterpolationMatrix (F.stackedSampledJets b B) +
        ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have hFrobLiftMapMem : A.placeImage ℓ ((F.stackedSampledJets b B).map (intMatrixCast ℚ F.nodeInterpolationMatrix)) ∈ (A.pl ℓ).T.C _ := (A.pure2 ℓ _).1.1
  have hMappedFrobLiftMem : (A.placeImage ℓ (F.stackedSampledJets b B)).map F.nodeInterpolationMatrix ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.mapMem F.nodeInterpolationMatrix _ (A.pure2 ℓ _).1.1
  have hBA : (A.placeImage ℓ (F.stackedSampledJets b B)).map F.nodeInterpolationMatrix ≤ A.placeImage ℓ ((F.stackedSampledJets b B).map (intMatrixCast ℚ F.nodeInterpolationMatrix)) :=
    A.map_frobenius_lift2 ℓ F.nodeInterpolationMatrix _
  have hsplit := sum_rel_chain_le (A.pl ℓ).T hFrobLiftMapMem hMappedFrobLiftMem hBA (fun s => divCoeffMatrix F b (s * b))
    (2 * F.radius8 / b)
  have hN2 : 1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.radius8 / b), (B (2 * F.radius8 - t * b)).growthRate *
        (((2 * F.radius8 - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ) := by
    unfold weightedGrowthSum
    generalize (∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) = s
    rw [sum_block_indices_eq_range hb hBDvd, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hWeightedNodeSumEq : ∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.radius8 / b),
        ∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ (B (2 * F.radius8 - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, sum_block_indices_eq_range hb hBDvd]
  have hy : ∀ t ∈ Finset.range (2 * F.radius8 / b),
      0 ≤ ∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ (B (2 * F.radius8 - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (ZeroEstimates.local_defect_nonneg ℓ (hfin _) _ _)
    unfold localValuationWeight
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * weightedGrowthSum F.radius8 b B * ∑ v, (padicValInt ℓ (F.nodePolyExceptEval v) : ℝ)) ≤
        A.localMapDefect ℓ F.nodeInterpolationMatrix (F.stackedSampledJets b B) +
          ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * ∑ i ∈ sampledJetOrders F.radius8 b, ZeroEstimates.localDefect2 ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.radius8 / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, hWeightedNodeSumEq, ENNReal.ofReal_sum_of_nonneg hy]
    refine (ofReal_sum_le_sum_ofReal _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((comapChain (A.pl ℓ).T (A.placeImage ℓ ((F.stackedSampledJets b B).map (intMatrixCast ℚ F.nodeInterpolationMatrix))) (fun s => divCoeffMatrix F b (s * b)) t).map
          (divCoeffMatrix F b (t * b)))
        ((comapChain (A.pl ℓ).T ((A.placeImage ℓ (F.stackedSampledJets b B)).map F.nodeInterpolationMatrix) (fun s => divCoeffMatrix F b (s * b)) t).map
          (divCoeffMatrix F b (t * b))) +
        ENNReal.ofReal (∑ v, F.localValuationWeight ℓ v * ZeroEstimates.localDefect2 ℓ (B (2 * F.radius8 - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := block_index_from_range F hb hBDvd ht'
      have hBLeTwiceRSubTB : b ≤ 2 * F.radius8 - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.exists_rel_lower_bound_jet ℓ (hfin (2 * F.radius8 - t * b)) hb hBLeTwiceRSubTB (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (InterpolationInjectivity.rel_mono_left _ (jet_image_le_chain F ℓ hb hBDvd B ht' e)).trans
        (InterpolationInjectivity.rel_anti_right _ (map_chain_le_localSum F ℓ hb hBDvd hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.radius8 / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.radius8 / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end UniformNodeData

end ZetaTheory.Probabilistic
