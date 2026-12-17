/- Reading edition
Combines an arithmetic error budget and a logarithmic size bound with masking hypotheses
to estimate transferred cones when one coordinate is shifted by an integer outside the
interpolation set.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.F.FrameInsertionNormLowerBound
public import P.AuxiliaryBounds.S.ShiftedModularDetermination
public import P.AuxiliaryBounds.S.ShearPerturbationEntropyBounds
public import P.AuxiliaryBounds.S.ShearInterpolationIndependentExtension
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.AuxiliaryBounds.C.ConstantProfileMassComparison

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem masking_error_arith_le {k scale12 T φ distBound3 scaledRadius nu heightSq lo : ℝ} (hk : 3 ≤ k) (hLowerBound17 : 0 ≤ scale12) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (hDetBound8 : distBound3 ≤ 4 * scale12 * T * φ) (hLevelNonneg2 : 0 ≤ scaledRadius) (hRadiusDef4 : scaledRadius ≤ scale12 * T) (hNuNonneg9 : 0 ≤ nu)
    (hNuLe14 : nu ≤ 2 * scale12 * T) (hLoPos3 : 0 ≤ lo) (hlo : lo ≤ scale12) (hHNonneg : 0 ≤ heightSq) (hH : heightSq ≤ T ^ 2) :
    (k * distBound3) * (k * (2 * scaledRadius)) + ((k + 1) * distBound3) * ((k + 1) * (2 * (scaledRadius + nu))) + lo ^ 2 * heightSq + 20 * scale12 ^ 2 * T ≤
      10 ^ 4 * scale12 ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have hKNonneg : 0 ≤ k := by linarith
  have hTPos4 : 0 ≤ T := by linarith
  have hTSqLe6 : T ≤ T ^ 2 := by nlinarith
  have hTSqLeFourth : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * distBound3) * (k * (2 * scaledRadius)) ≤ (k * (4 * scale12 * T * φ)) * (k * (2 * (scale12 * T))) := by gcongr
  have e2 : ((k + 1) * distBound3) * ((k + 1) * (2 * (scaledRadius + nu))) ≤
      ((k + 1) * (4 * scale12 * T * φ)) * ((k + 1) * (2 * (scale12 * T + 2 * scale12 * T))) := by gcongr
  have hLoSqProductLe : lo ^ 2 * heightSq ≤ scale12 ^ 2 * T ^ 2 := by gcongr
  have hKSuccSqLe : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ scale12 ^ 2 * T ^ 2 * φ := by positivity
  have hKSuccProductEq : ((k + 1) * (4 * scale12 * T * φ)) * ((k + 1) * (2 * (scale12 * T + 2 * scale12 * T))) =
      24 * (k + 1) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) := by ring
  have hKProductEq : (k * (4 * scale12 * T * φ)) * (k * (2 * (scale12 * T))) = 8 * k ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) := by ring
  have hKSuccTermLe : 24 * (k + 1) ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) := by nlinarith
  have hScaleSqTSqPhiLe : scale12 ^ 2 * T ^ 2 * φ ≤ scale12 ^ 2 * T ^ 4 * φ := by
    have : scale12 ^ 2 * φ * T ^ 2 ≤ scale12 ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left hTSqLeFourth (by positivity)
    linarith
  have hScaleSqTLeFourth : scale12 ^ 2 * T ≤ scale12 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (hTSqLe6.trans hTSqLeFourth) (by positivity)
  have hScaleSqTSqLeFourth : scale12 ^ 2 * T ^ 2 ≤ scale12 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hTSqLeFourth (by positivity)
  have hKSqNonneg : 0 ≤ k ^ 2 := by positivity
  have hKSqScaleTermLe : k ^ 2 * (scale12 ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (scale12 ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left hScaleSqTSqPhiLe hKSqNonneg
  nlinarith

private theorem log_prime_power_product_le_sq {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have hTPos4 : 0 ≤ T := by linarith
  have hLogLeT3 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact hTPos4
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hMRealPos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hLogMBound := hLogLeT3 M hMRealPos.le hM
  have hlq := hLogLeT3 _ (Nat.cast_nonneg _) hq
  have hLogPNonneg5 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hLogPNonneg5
  have hTSqLe6 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn hNLogPNonneg hTPos4
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have hQRealPos : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos hMRealPos (mul_pos (pow_pos (pow_pos hp0 _) _) hQRealPos)).ne',
      Real.log_mul hMRealPos.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) hQRealPos).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' hQRealPos.ne']
    simp only [Real.log_pow]
    linarith only [hc, hLogMBound, hlq, hn, hTSqLe6, hT]

open Classical in
theorem masked_transfer_estimate (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12)
    {τ : ℝ} (hτ : 0 ≤ τ) (hTauSmall4 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod M) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (hV : V none = lift2 X)
    (hVLeft : ∀ a, Loc (V (some (.inl a))) ∧ determinedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ determinedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Bounds5 τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (hNonzero25 : prob (fun ω => lift2 (shift2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lift2 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := shearedFieldElement S n b E none (some (.inr j))
    ∀ r, norm2 (fibreInterp p N (extendByZeroAtInfinity2 x) r) ^ 2 + 2 * N.card * lo * (Cone.mass2 p n (b none) +
        coneMassSum p n (fun a : σ₀ => b (some (.inl a)))) - shearErrorBound scale12 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      norm2 (fibreInterp p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (extendByZeroAtInfinity2 x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • partitionValue W fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, hEachNondegenerate, hRAux, hNondegE, hGrowth, hDist, -, -, hf1, hf2⟩ :=
    exists_shifted_import_determination j X T₀ T₁ hNondegData V hV hVLeft hV₁ E hE v' hNonzero25
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with hvDef
  set L : SampleDomain → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have hNoneNeSomeInr : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have hVNotMemN : v ∉ N := hv'
  have hF : ZeroEstimates.Cone.IsAdaptedProjectiveBasis (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two, L]
    · funext ω; simp [ratio_scalar_descends, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (projectiveForm (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [slot_compression_zero_eq_cast2, slot_compression_zero_eq_cast2, Units.val_one, one_mul]
        simp [L, projectiveForm, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have hIndepLZPrime : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × Nodes) × ((σ₁ → ZMod (p ^ n)) × Grid)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × Nodes) × (σ₁ → ZMod (p ^ n)) × Grid)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := Locality.nondegenerate_comp_equiv hGrowth e
    have h2 : Uniform2 (pair2 L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (nondegenerate_pair_iff.1 h2).2.2.mono (Locality.factors_through_self _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (aux4 : SampleDomain → Δ), Indep (E'' α) aux4 ∧ determinedBy (pair2 L Z') (pair2 (E'' α) aux4) ∧
        determinedBy (pair2 (E'' α) aux4) (pair2 L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × Nodes) × ((σ₁ → ZMod (p ^ n)) × Grid)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × Nodes × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × Grid)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := Locality.nondegenerate_comp_equiv hGrowth e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : Uniform2 (pair2 (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (nondegenerate_pair_iff.1 h2).2.2.mono (Locality.factors_through_self _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have hZNonneg3 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) hZNonneg3))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have hLeftCoordsEq : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have hZNonneg3 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun hLeftCoordsEq a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext hZNonneg3 (funext fun a' => congrFun hLeftCoordsEq a'.1))))
  have hPairBound := inserted_frame_norm_sq_lower_bound S none (some (.inr j)) b N hW hNoneNeSomeInr hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (hEval13 m μ hd).2) hInftyNotMem hk E'' hNondegE hVNotMemN hF hIndepLZPrime
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := shearedFieldElement S n b E'' none (some (.inr j)) with hx''
  have hScaleNonneg : 0 ≤ scale12 := le_trans (NNReal.coe_nonneg _) (hLowerBound17 none 0 0)
  have hTPos4 : 0 ≤ T := by linarith
  have hLogPNonneg5 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hLogPNonneg5
  have hScaleToNNReal : ((scale12.toNNReal : ℝ≥0) : ℝ) = scale12 := Real.coe_toNNReal _ hScaleNonneg
  have hBZeroLe : ∀ α, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b α 0 μ ≤ scale12.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, hScaleToNNReal]; exact hLowerBound17 α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set distBound3 : ℝ := 4 * (scale12.toNNReal : ℝ) * (√(c : ℝ) * entropyScale (8 * c * τ) (n * Real.log p)) with hDetBound8
  set scaledRadius : ℝ := (scale12.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with hRadiusDef4
  have hDetNonneg : 0 ≤ distBound3 := by rw [hDetBound8, entropyScale]; positivity
  have hLevelNonneg2 : 0 ≤ scaledRadius := by rw [hRadiusDef4]; positivity
  have hdist : ∀ w, dist (extendByZeroAtInfinity2 x w) (extendByZeroAtInfinity2 x'' w) ≤ distBound3 := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ distBound3
      simpa using hDetNonneg
    · exact sheared_element_dist_le_entropy S b hb hBZeroLe hNoneNeSomeInr hE.1 hNondegE hε0 hTauSmall4 hDist (s.val : ℤ)
  have hNondegFamilyProp : ∀ {F : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)}, (Uniform2 fun ω α => F α ω) →
      ∀ w, norm2 (extendByZeroAtInfinity2 (shearedFieldElement S n b F none (some (.inr j))) w) ≤ scaledRadius := by
    intro F hF w
    rcases w with _ | s
    · show norm2 (0 : W.M.F) ≤ scaledRadius
      simpa [norm2] using hLevelNonneg2
    · exact ZeroEstimates.Cone.norm_cone_sum_le S hb hBZeroLe (nondegenerate_shear5 hNoneNeSomeInr hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : norm2 (fibreInterp p N (extendByZeroAtInfinity2 x) r) ^ 2 ≤
      norm2 (fibreInterp p N (extendByZeroAtInfinity2 x'') r) ^ 2 + ((N.card : ℝ) * distBound3) * ((N.card : ℝ) * (2 * scaledRadius)) := by
    have e := fibre_interp_norm_sq_sub_le N (extendByZeroAtInfinity2 x) (extendByZeroAtInfinity2 x'') r
    have s1 := hsum N _ distBound3 hdist
    have s2 := hsum N (fun w => norm2 (extendByZeroAtInfinity2 x w) + norm2 (extendByZeroAtInfinity2 x'' w)) (2 * scaledRadius) fun w => by
      have := hNondegFamilyProp hE.1 w; have := hNondegFamilyProp hNondegE w; linarith
    have hProdLe25 : (∑ w ∈ N, dist (extendByZeroAtInfinity2 x w) (extendByZeroAtInfinity2 x'' w)) * ∑ w ∈ N, (norm2 (extendByZeroAtInfinity2 x w) + norm2 (extendByZeroAtInfinity2 x'' w))
        ≤ ((N.card : ℝ) * distBound3) * ((N.card : ℝ) * (2 * scaledRadius)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • partitionValue W (pair2 L Z') with hu
  have h2 : norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 x'') v u) r) ^ 2 ≤
      norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * distBound3) * (((N.card : ℝ) + 1) * (2 * (scaledRadius + norm2 u))) := by
    have e := fibre_interp_norm_sq_sub_le (insert v N) (Function.update (extendByZeroAtInfinity2 x'') v u)
      (Function.update (extendByZeroAtInfinity2 x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem hVNotMemN]; push_cast; ring
    have hu0 : 0 ≤ norm2 u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (extendByZeroAtInfinity2 x'') v u w)
      (Function.update (extendByZeroAtInfinity2 x) v u w)) distBound3 fun w => by
        by_cases hw : w = v
        · subst hw; simp [hDetNonneg]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => norm2 (Function.update (extendByZeroAtInfinity2 x'') v u w) +
      norm2 (Function.update (extendByZeroAtInfinity2 x) v u w)) (2 * (scaledRadius + norm2 u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := hNondegFamilyProp hE.1 w; have := hNondegFamilyProp hNondegE w; linarith
    rw [hcard] at s1 s2
    have hProdLe25 := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have hLocX : Loc X := by
    have := hNondegData.1.comp fun q : ZMod M × Nodes × Grid => q.1
    exact this
  have hLocTZero : Loc T₀ := hNondegData.1.comp fun q : ZMod M × Nodes × Grid => q.2.1
  have hLocShiftPair : Loc (pair2 (shift2 X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.pair2 (Loc.pair2 hLocX (hV₁ j).1) hLocTZero).comp
      fun q : (ZMod M × ℤ) × Nodes => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [pair2, shift2, Function.comp]
  set jointData := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with hFamilyAux
  have hRPairNondeg : Uniform2 (fun ω => (R₂ ω, R₀ ω)) := by
    have h := Locality.nondegenerate_comp_equiv hEachNondegenerate (Equiv.prodAssoc _ _ _).symm
    exact (nondegenerate_pair_iff.1 (show Uniform2 (pair2 (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have hJointIndepRPair : Indep jointData (fun ω => (R₂ ω, R₀ ω)) := hRAux.mono (Locality.factors_through_self _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have hEDetermined : determinedBy (fun ω α => E α ω) jointData := fun ω ω' h => congrArg Prod.fst h
  have hShiftPairDetermined : determinedBy (pair2 (shift2 X fun ω => v' * V (some (.inr j)) ω) T₀) jointData := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have hVCoordEq : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [pair2, shift2, hX, h0, hVCoordEq]
  have hPartitionPairEq : partitionValue W (pair2 L Z') = partitionValue W (pair2 (pair2 (shift2 X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine ShearInterpolation.partition_eq_of_mutual_determination (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have hLastEq5 := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 hLastEq5))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have hLastEq5 := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 hLastEq5)
  have hcomp : norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 x) v u) r) ^ 2 =
      norm2 (fibreInterp p (insert v N) (Function.update (extendByZeroAtInfinity2 x) v
        (lo.toNNReal • partitionValue W fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, hPartitionPairEq]
    exact ShearInterpolation.shear_interp_norm_sq_insert_indep S j b N hVNotMemN hb hE.1 hLocShiftPair hRPairNondeg hJointIndepRPair hEDetermined hShiftPairDetermined lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have hPairEstimate := ShearInterpolation.mass_lower_bound_combined (N := N) (hb none) (hb (some (.inr j))) hT hn (hLowerBound17 none) hint hk
    hEval13 hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.mass2 p n (b α) =
      coneMassSum p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at hPairBound
  have hLogLeT3 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact hTPos4
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hOneAddCardLeftLeC : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have hCardLeftLeT : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have hRPairEntropyLe : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [Uniform2.H hRPairNondeg, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (hOneAddCardLeftLeC.trans hcard) hn hNLogPNonneg hTPos4
    rw [e, _root_.sq]
    exact this
  have hRPairEntropyNonneg : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [Uniform2.H hRPairNondeg]; exact Real.log_natCast_nonneg _
  have hLZPrimeNondeg : Uniform2 (pair2 L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × Nodes) × ((σ₁ → ZMod (p ^ n)) × Grid)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × Nodes) × ((σ₁ → ZMod (p ^ n)) × Grid)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := Locality.nondegenerate_comp_equiv hGrowth e
    exact (nondegenerate_pair_iff.1 (show Uniform2 (pair2 (pair2 L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have hPartitionNormSqLe : norm2 (partitionValue W (pair2 L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [normFromZero_partitionElement_sq hLZPrimeNondeg.1, Uniform2.H hLZPrimeNondeg, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact log_prime_power_product_le_sq hT hn hCardLeftLeT hM hCardLe35
  have hNuLe14 : norm2 u ≤ 2 * scale12 * T := by
    have hF0 : 0 ≤ norm2 (partitionValue W (pair2 L Z')) := dist_nonneg
    have hPartitionNormLe : norm2 (partitionValue W (pair2 L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 hPartitionNormSqLe
    rw [hu, MetricCone.normOf_smul, ht]
    have := mul_le_mul (hlh.trans hhi) hPartitionNormLe hF0 hScaleNonneg
    linarith only [this]
  have hErrorNonneg : 0 ≤ entropyScale (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have hSqrtCLeT : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq hTPos4
  have hErrorLogPLe : entropyScale (8 * c * τ) (n * Real.log p) ≤ entropyScale (8 * c * τ) (3 * T ^ 2) := by
    unfold entropyScale
    have hTSqLe6 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have hNLogPLe : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, hTSqLe6, hT]
    have hEpsilonMulLe := mul_le_mul_of_nonneg_left hNLogPLe hε0
    exact Real.sqrt_le_sqrt (by linarith only [hEpsilonMulLe])
  have hDetLe : distBound3 ≤ 4 * scale12 * T * entropyScale (8 * c * τ) (3 * T ^ 2) := by
    rw [hDetBound8, hScaleToNNReal]
    have : √(c : ℝ) * entropyScale (8 * c * τ) (n * Real.log p) ≤ T * entropyScale (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul hSqrtCLeT hErrorLogPLe (Real.sqrt_nonneg _) hTPos4
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * scale12)
    linarith only [h4]
  have hOperatorLe : scaledRadius ≤ scale12 * T := by
    rw [hRadiusDef4, hScaleToNNReal]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn hNLogPNonneg hTPos4
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq hTPos4
    exact mul_le_mul_of_nonneg_left hs hScaleNonneg
  have hCombinedEstimate := masking_error_arith_le (k := (N.card : ℝ)) (nu := norm2 u) (by exact_mod_cast hk) hScaleNonneg hT hErrorNonneg hDetLe hLevelNonneg2 hOperatorLe dist_nonneg hNuLe14
    hlo.le (hlh.trans hhi) hRPairEntropyNonneg hRPairEntropyLe
  rw [ht] at hPairBound hPairEstimate hcomp
  unfold shearErrorBound
  clear * - hPairBound hPairEstimate h1 h2 hcomp hCombinedEstimate
  linarith only [hPairBound, hPairEstimate, h1, h2, hcomp, hCombinedEstimate]

end ZeroEstimates
