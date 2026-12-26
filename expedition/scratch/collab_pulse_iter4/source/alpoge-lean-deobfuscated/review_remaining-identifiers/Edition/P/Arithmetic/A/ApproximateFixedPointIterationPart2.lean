/- Reading edition
Builds chains of boxes with distinct moduli and fresh last names, shows the iteration
invariant is monotone in its parameters, and runs a bounded induction to reach an
approximate fixed point.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart2
import P.Auxiliary.U.UniformCoordinatesAndEntropy

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow)

section AuxiliaryProperties
variable {n : ℕ} {q : ℕ → ℕ}

private theorem digitIndex_ne_of_modulus_ne {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (hNonzero : q ≠ q') :
    digitIndex q l ≠ digitIndex q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [digitIndex] at this
  omega

private def chainOfIndices (hq : ∀ i, 2 ≤ q i) (hNonzero : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) : BoxChain n q where
  idx := idx
  box i := Classical.choose (exists_box_of_distinct_indices (hq i) (hq (i + 1)) (digitIndex_ne_of_modulus_ne (l :=
      idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (hNonzero i i.2)))
  box_endpoints i := Classical.choose_spec (exists_box_of_distinct_indices (hq i) (hq (i + 1))
      (digitIndex_ne_of_modulus_ne (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (hNonzero i i.2)))

private theorem exists_chain_fresh_last_name (hq : ∀ i, 2 ≤ q i) (hNonzero : ∀ i < n, q i ≠ q (i + 1)) (c :
    BoxChain n q) (I : Finset CoordSlot) :
    ∃ c' : BoxChain n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := exists_coord_index_outside (q n) I
  refine ⟨chainOfIndices hq hNonzero fun i => if i < n then c.idx i else l, fun i hi => by simp [chainOfIndices, hi], ?_⟩
  simpa [BoxChain.name, chainOfIndices] using hl

private theorem chain_coords_determinedBy_restriction {c : BoxChain n q} {I : Finset CoordSlot} (h : ∀ i < n, c.name i ∈ I) :
    determinedBy (fun ω (i : Fin n) => c.X i ω) (restrictTo I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [BoxChain.X, coord2, BoxChain.name] at this ⊢
  rw [this]
end AuxiliaryProperties

section SumProduct3
variable [logT] {A : ArithmeticModel} {d : DegreeTheory A} {n a : ℕ} {s : Sc} {𝒮 :
    ArithmeticCore.Scales.StructuralData A n 10 s} {T : PairedLevelSystems a 𝒮}
  {c c' : BoxChain n (size n s)} {I : Finset CoordSlot} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem sum_product_state_mono (h : SumProductState d T c I u uo R B ς e δ) {R' B' largerSigma e' δ' :
    ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (hSigmaLe : ς ≤ largerSigma) (he : e ≤ e') (hδ : δ ≤ δ') : SumProductState d T c I u uo R' B' largerSigma e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono hSigmaLe fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem sumProductState_congr_indices (h : SumProductState d T c I u uo R B ς e δ) (hc : ∀ i < n, c'.idx i = c.idx i) :
    SumProductState d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [BoxChain.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + project2 _ (lift2 (c'.X i)) ω) = fun ω i => E ω i + project2 _ (lift2 (c.X i)) ω := by
      funext ω i
      simp only [BoxChain.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def iterationState (d : DegreeTheory A) (T : PairedLevelSystems a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : BoxChain n (size n s)) (I : Finset CoordSlot) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    SumProductState d T c I u uo (s.lam * tOfScale s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4)
        (2 * k * s.invLambdaPow 3) (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ norm2 u ^ 2 + k * (tau2 n a s ^ 2 / 2) ≤ (s.lam * tOfScale s / 10) ^ 2
end SumProduct3

private theorem iteration_parameter_bounds {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (hEpsLeOne : ε ≤ 1) (h6 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (hkReal : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤ ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have hScalarCondition : 0 < t := by linarith
  have hSixthPowLower : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos hScalarCondition 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have hEpsSqMulLeEpsMul : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have hEpsMulLeL : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := h6.trans hε2
  have hPowFourMulSq : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have hTSqLower : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have hScaledTSqKLeL : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos hScalarCondition 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have hTwiceKAddTwoLeL : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hLFourthPos : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos hScalarCondition 4]
  · rw [le_div_iff₀ hScalarCondition]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos hScalarCondition 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos hScalarCondition 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn hTwiceKAddTwoLeL (by linarith) hScalarCondition.le
    have hTLeSixthPow : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have hOneLeL : 1 ≤ l := by nlinarith
    have hTLeEpsMulL : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem of_bounded_successor_iteration {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem find_approximate_fixed_point (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds)
    (hInitialTransfer : InitialChainShiftInvariance)
    (hEnergyStep : EnergyStep) : ApproximateFixedPoint := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, h6, -, -, -, hPolyWitness, hScaleAux⟩ := hScaleBounds hadm
  have hT : (10 : ℝ) ^ 6 ≤ tOfScale s := (ArithmeticCore.Scales.le_T_of_le_million le_rfl).trans hadm.ok.1
  have hScalarCondition : 0 < tOfScale s := by linarith
  have hl : tOfScale s ≤ s.lam := by simpa using hadm.ok.pow_le_lam (a := 1) (by have := K.m_add_four_le_al; omega)
  have hLamFifthLeJ : s.lam ^ 5 ≤ s.J := hadm.ok.lam_pow_le_J (by have := K.be_lower_bound; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans hLamFifthLeJ
  have hOneLeJPow : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < firstErrorBound n a s := pow_pos (inv_pos.2 hScalarCondition) _
  have hEpsLeOne : firstErrorBound n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 hScalarCondition.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ tOfScale s := (ArithmeticCore.Scales.le_T (n : ℝ)).trans hadm.ok.1
  have hti : s.invLambdaPow 3 = s.lam⁻¹ ^ 3 := rfl
  have hTauDef : tau2 n a s = firstErrorBound n a s * s.lam / tOfScale s := rfl
  have hnum := fun k hk => iteration_parameter_bounds (by linarith) hε0 hEpsLeOne h6 hn1 hnt (Nat.cast_nonneg k) hk
  have hTwoLeSize : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.baseSizeBound n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := hTwoLeSize i; omega⟩
  have hTwiceNextSizeScaledLe : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.budget n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.budget n 10 (3 * n + 51 - i)
    rw [e]
    exact hPolyWitness _
  have hNextSizeScaledLe : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := hTwiceNextSizeScaledLe i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have hNonzero : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := hTwiceNextSizeScaledLe i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast hTwoLeSize (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.budget n 10) := monotone_nat_of_le_succ fun k => by
      have := hPolyWitness k
      have : (s.budget n 10 k : ℝ) ≤ s.budget n 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.budget n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := exists_chain_fresh_last_name hTwoLeSize hNonzero (chainOfIndices hTwoLeSize hNonzero fun _ => 0) ∅
  obtain ⟨c₁, hc₁, hNewNameSpec2⟩ := exists_chain_fresh_last_name hTwoLeSize hNonzero c₀ (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [BoxChain.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have hLocZ : Loc Z := (Locality.loc_restrict I₁).of_determined (chain_coords_determinedBy_restriction mem₁)
  have hH : H Z ≤ tOfScale s ^ 2 / 400 := by
    refine (GrowthScaleModels.UniformCoordinates.entropy_le_log_card2 hLocZ).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ tOfScale s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, hApproxSpec⟩ := ArithmeticCore.Scales.exists_rat_approx_partitionElement hd 1 (by have := K.be_lower_bound; omega)
  obtain ⟨w, hw, hWitnessSpec⟩ := ArithmeticCore.Scales.eventually_scale_iff.1 hApproxSpec s hadm.ok Z hLocZ (by nlinarith)
  set ℓ := lowerScaleNN (etaOfScale s) s.lambdaNNReal
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ etaOfScale s := by unfold etaOfScale; positivity
    have hCoeLam : ((s.lambdaNNReal : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (etaOfScale s) s.lambdaNNReal).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, hCoeLam]
    exact max_le (by nlinarith) (by linarith)
  have hF : norm2 (partitionValue A.toEquivariantModel Z) ≤ tOfScale s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [normFromZero_partitionElement_sq hLocZ]; nlinarith) (by positivity)).2
  have start : iterationState d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • partitionValue (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (partitionElement_fixedByStabilizer hLocZ).mono (chain_coords_determinedBy_restriction mem₁) g hg]
    · refine ForMostGoodPrimes.of_forall2 (by simp) fun p => ⟨?_, ?_⟩
      · rw [ArithmeticModel.reduce_smul, TowerTransport.pushforward_smul,
          TowerTransport.pushforward_partitionElement _ hLocZ, ← reduce_partitionElement p.1 hLocZ,
          MetricCone.dist_smul_smul]
        have h1 := (lipschitz_reduce p.1 w _).trans hWitnessSpec
        have h2 : s.lam * s.invLambdaPow 1 = 1 := by
          rw [Sc.invLambdaPow, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.reduceFiltration p.1 w) (y := A.reduceFiltration p.1 (partitionValue A.toEquivariantModel Z))]
      · have := hInitialTransfer (T.low p) c₁ (hPrimeBounds hadm p).1 (hPrimeBounds hadm p).2.1 hNextSizeScaledLe hTwoLeSize mem₁
        convert this using 2
        simp
    · exact hNewNameSpec2
    · have hw' : norm2 w ≤ tOfScale s / 20 + s.invLambdaPow 1 := by
        have : norm2 w ≤ norm2 (partitionValue A.toEquivariantModel Z) + dist w (partitionValue A.toEquivariantModel Z) :=
          (dist_triangle w (partitionValue A.toEquivariantModel Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.invLambdaPow 1 ≤ tOfScale s / 20 := by simpa [Sc.invLambdaPow] using hinv
      have h3 : norm2 (ℓ • w) ≤ s.lam * tOfScale s / 10 := by
        rw [normOf_smul]
        nlinarith [ℓ.2, normOf_nonneg w]
      have h4 := pow_le_pow_left₀ (normOf_nonneg _) h3 2
      push_cast
      linarith
  have bound : ∀ k, iterationState d T k → 50 * firstErrorBound n a s ^ 2 * k ≤ tOfScale s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (tau2 n a s ^ 2 / 2) * (100 * tOfScale s ^ 2) ≤ (s.lam *
        tOfScale s / 10) ^ 2 * (100 * tOfScale s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (norm2 u)]) (by positivity)
    have h2 : (k : ℝ) * (tau2 n a s ^ 2 / 2) * (100 * tOfScale s ^ 2) =
        50 * firstErrorBound n a s ^ 2 * k * s.lam ^ 2 := by
      rw [hTauDef]; field_simp; ring
    have h3 : (s.lam * tOfScale s / 10) ^ 2 * (100 * tOfScale s ^ 2) =
        tOfScale s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine of_bounded_successor_iteration ⌊tOfScale s ^ 4 / (50 * firstErrorBound n a s ^ 2)⌋₊ start
      (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, hDisjoint, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, hSigmaLe, hNumericBound, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, hDisjoint, hN⟩)
  rw [← hTauDef] at hΨ hτ
  rw [← hti] at hSigmaLe hNumericBound
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hUNormLe : norm2 u ≤ 3 / 2 * s.lam * tOfScale s := by
    have h2 : norm2 u ^ 2 ≤ (s.lam * tOfScale s / 10) ^ 2 := by nlinarith [mul_nonneg hkReal (sq_nonneg (tau2 n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) hScalarCondition
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' localValues hst hDecomp hper using hEnergyStep T hd hadm hS (by linarith) (by linarith) hUNormLe hDisjoint
  by_cases hEventually17 : ∃ i, tau2 n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := hEventually17
    obtain ⟨c', hc', hNewNameSpec⟩ := exists_chain_fresh_last_name hTwoLeSize hNonzero c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, localValues i,
      sumProductState_congr_indices (sum_product_state_mono (hst i) ?_ ?_ ?_ ?_ ?_) hc', hNewNameSpec, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [hDecomp i]
  · left
    have hPsiLeTauSq : ∀ i, Ψ i ≤ tau2 n a s ^ 2 := fun i => not_lt.1 fun h => hEventually17 ⟨i, h⟩
    have hTauNonneg : 0 ≤ tau2 n a s := by linarith
    refine ⟨c, I, u, uo, sum_product_state_mono hS (by linarith) (by linarith) hNumericBound (by linarith) (by linarith), hDisjoint,
      (ForMostGoodPrimes.forall_fin hper).mono hSigmaLe fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (hPsiLeTauSq i)).trans_eq (Real.sqrt_sq hTauNonneg)
    linarith

end ArithmeticCore.E.PreliminaryApproximation
