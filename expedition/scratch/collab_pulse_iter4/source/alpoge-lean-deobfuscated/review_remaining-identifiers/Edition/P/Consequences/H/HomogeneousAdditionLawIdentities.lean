/- Reading edition
Constructs homogeneous polynomials from addition laws and defining equations, proves they
have no common nonzero zero, and derives normalized evaluation and differential
identities.
-/

module
public import P.Consequences.L.LawDerivationPairingIdentities
public import P.Consequences.C.CoefficientHeightSizeBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace AdditionLawIdentities
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_smul_of_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

private theorem homogeneous_pow_mul_X_pow {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem law_family_homogeneous {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (hHomog32 : ∀ j, ∃ n, (diagonal2 (law j o)).IsHomogeneous n) (hLawDeg : ∀ j, (diagonal2 (law j o)).totalDegree ≤ g)
    (hσ : Homogeneous2 σ) (hSigmaDeg : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (paddedGenerators g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := hHomog32 j
    exact homogeneous_pow_mul_X_pow hn 2 (2 * g) b (by norm_num) (by have := hLawDeg j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := homogeneous_pow_mul_X_pow hn 1 (2 * g) l one_pos (by have := hSigmaDeg i; omega)
    simpa [paddedGenerators] using this

private theorem exists_law_family_eval_ne_zero (S : ProductCompatibility) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : Homogeneous2 σ) (hDataZ : ZerosArePoints S σ) (hL : LawRepresentsDifference S σ law) {e : Fin (S.r + 1) → S.E}
    {chartIndex4 : Fin (S.r + 1)} (he : (0 : S.G.RationalPoint2 S.E).Has2 e) (he₀ : e chartIndex4 = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (paddedGenerators g chartIndex4 law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases hAllZero5 : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := hDataZ x hx hAllZero5
    have hPSigma : P.On2 σ := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates hσ hP).2 hAllZero5
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x hPSigma hPSigma hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, huSpec⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul he h0
    have hg : aeval x (diagonal2 (law j chartIndex4)) = u := by
      rw [aeval_diagonal]
      have := congrFun huSpec chartIndex4
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [paddedGenerators, hg, hu, hl]
  · push Not at hAllZero5
    obtain ⟨i, hi⟩ := hAllZero5
    exact ⟨.inr (i, l), by simp [paddedGenerators, hi, hl]⟩

private theorem weighted_law_squares_eq_one {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * paddedGenerators g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (lossWeight g o law a j) * aeval x (diagonal2 (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [paddedGenerators, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    lossWeight, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem differential_sum_eq_weighted_laws {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (weightedCrossSum g o law a i l) * D (x l) =
      ∑ j, aeval x (lossWeight g o law a j) * cotangentPairing (law j) o i x D := by
  simp only [weightedCrossSum, cotangentPairing, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end AdditionLawIdentities

open MvPolynomial NumberField Module AdditionLawIdentities in
theorem addition_law_result_of_identities : ChartCompatibilityOfDifferenceLaw := by
  intro G G' hIndexJ hLift S g m n σ law hΛ hσ hDataZ hL hg hmBound4 hLawDeg
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let polyFamily : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => bihomComponent (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : LawRepresentsDifference S σ polyFamily := by
    have h := lawRepresents_bihomComponents S hσ hL hLawDeg
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, hIndexJ⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [polyFamily] using hIndexJ⟩, fun J l hIndexJ => ?_⟩
    exact hs (eq.symm J) l hIndexJ
  have hHomog : ∀ J l, IsBihomogeneous (polyFamily J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => bihomComponent_isBihomogeneous _ _ _
  obtain ⟨chartIndex4, e, heC, he⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 S.E)
  have he₀ : e chartIndex4 = 1 := heC.2.1
  have hDegLe : ∀ J l, (polyFamily J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (hLawDeg (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (support_bihomComponent_subset _ _ _)
  have hDiagonalDegree : ∀ J, (diagonal2 (polyFamily J chartIndex4)).totalDegree ≤ g := fun J => (totalDegree_diagonal_le _).trans (hDegLe J chartIndex4)
  let f := paddedGenerators g chartIndex4 polyFamily σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    law_family_homogeneous (fun J => ⟨_, (hHomog J chartIndex4).diagonal_isHomogeneous⟩) hDiagonalDegree hσ hmBound4
  have hOnlyZero : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := exists_law_family_eval_ne_zero S hσ hDataZ hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => hLift ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom hOnlyZero b
  choose N a ha using hC
  refine ⟨fun i b l => weightedCrossSum g chartIndex4 polyFamily (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' chartIndex4 i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x hxMem hxo hAllZero5
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (lossWeight g chartIndex4 polyFamily (a b) J) * aeval y (diagonal2 (polyFamily J chartIndex4)) ^ 2 = 1 :=
      fun b y hyb hZero52 => weighted_law_squares_eq_one (ha b).1 hyb hZero52
    refine ⟨⟨hxMem, hxo, aeval_rho_eq_zero_of_sigma S hσ hDataZ hx0 hAllZero5⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.value2 a' o x D), ← hW o x hxo hAllZero5, Finset.mul_sum]
      simp only [Algebra.smul_def, differential_sum_eq_weighted_laws]
      calc ∑ J, S.ω.value2 a' o x D * (aeval x (lossWeight g chartIndex4 polyFamily (a o) J) * aeval x (diagonal2 (polyFamily J chartIndex4)) ^ 2)
          = ∑ J, aeval x (lossWeight g chartIndex4 polyFamily (a o) J) * (aeval x (diagonal2 (polyFamily J chartIndex4)) ^ 2 * S.ω.value2 a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (lossWeight g chartIndex4 polyFamily (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' chartIndex4 i)) * cotangentPairing (polyFamily J) chartIndex4 i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [logForm_eq_law_pairing S hΛ hσ hDataZ hL' he he₀ hxo hAllZero5 D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have hyEq : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have hZero52 : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [hyEq, AdditionLawIdentities.aeval_smul_of_homogeneous hd, hAllZero5 i, mul_zero]
      rw [hΛ b]
      simp only [chartLogDifferential, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (weightedCrossSum g chartIndex4 polyFamily (a b) i l) * D (y l)
      rw [differential_sum_eq_weighted_laws, differential_sum_eq_weighted_laws]
      set t := (x b)⁻¹
      let weightIndex : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (diagonal2 (polyFamily J chartIndex4)) = t ^ weightIndex J * aeval x (diagonal2 (polyFamily J chartIndex4)) := fun J => by
        rw [hyEq]
        exact aeval_smul_diagonal (hHomog J chartIndex4) t x
      have hScale : ∀ J, cotangentPairing (polyFamily J) chartIndex4 i y D = t ^ (2 * weightIndex J) * cotangentPairing (polyFamily J) chartIndex4 i x D := fun J => by
        rw [hyEq]
        exact cotangentPairing_smul (hHomog J) D chartIndex4 i t x
      have hK := fun J J' => pairing_cross_eq S hσ hDataZ hL' he he₀ hx0 hAllZero5 D J J' i
      have hWx := hW o x hxo hAllZero5
      have hWb := hW b y hyb hZero52
      calc ∑ J, aeval x (lossWeight g chartIndex4 polyFamily (a o) J) * cotangentPairing (polyFamily J) chartIndex4 i x D
          = (∑ J, aeval x (lossWeight g chartIndex4 polyFamily (a o) J) * cotangentPairing (polyFamily J) chartIndex4 i x D) *
              ∑ J', aeval y (lossWeight g chartIndex4 polyFamily (a b) J') * aeval y (diagonal2 (polyFamily J' chartIndex4)) ^ 2 := by
            rw [hWb, mul_one]
        _ = (∑ J, aeval x (lossWeight g chartIndex4 polyFamily (a o) J) * aeval x (diagonal2 (polyFamily J chartIndex4)) ^ 2) *
              ∑ J', aeval y (lossWeight g chartIndex4 polyFamily (a b) J') * cotangentPairing (polyFamily J') chartIndex4 i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', hScale J']
            linear_combination (aeval x (lossWeight g chartIndex4 polyFamily (a o) J) * aeval y (lossWeight g chartIndex4 polyFamily (a b) J') *
              t ^ (2 * weightIndex J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have hSigmaSumNonneg : 0 ≤ ∑ i, coeffHeight2 (σ i) := Finset.sum_nonneg fun i _ => coeff_height_nonneg _
    have hLawSumNonneg : 0 ≤ ∑ j, ∑ l, coeffHeight2 (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeff_height_nonneg _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, hsDef⟩ : ∃ s : ℝ, s = ∑ i, coeffHeight2 (σ i) + ∑ j, ∑ l, coeffHeight2 (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← hsDef]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have hLawCoeffHeight : ∀ j l, coeffHeight2 (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : coeffHeight2 (law j l) ≤ ∑ l, coeffHeight2 (law j l) :=
        Finset.single_le_sum (fun l _ => coeff_height_nonneg _) (Finset.mem_univ l)
      have h2 : ∑ l, coeffHeight2 (law j l) ≤ ∑ j, ∑ l, coeffHeight2 (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, coeffHeight2 (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => coeff_height_nonneg _) (Finset.mem_univ j)
      push_cast
      linarith
    have hSigmaLe : ∀ i, coeffHeight2 (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : coeffHeight2 (σ i) ≤ ∑ i, coeffHeight2 (σ i) :=
        Finset.single_le_sum (fun i _ => coeff_height_nonneg _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, hC0Def⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have hLawBounded : ∀ j l, IsSizeBounded C0 s (law j l) := fun j l => by
      have := isSizeBounded_of_degree_height (hLawDeg j l) (hLawCoeffHeight j l) hs0
      simpa [hC0Def, Fintype.card_sum, Fintype.card_fin] using this
    have hSigmaBounded : ∀ i, IsSizeBounded C0 s (σ i) := fun i => by
      refine (isSizeBounded_of_degree_height (hmBound4 i) (hSigmaLe i) hs0).mono ?_ hs0
      simp only [hC0Def, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hComponentSize : ∀ J l, IsSizeBounded C0 s (polyFamily J l) := fun J l => (hLawBounded _ _).bihomComponent _ _
    obtain ⟨C1, hC1Def⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have hC0SqLe : (C0 + 1) ^ 2 ≤ C1 := by rw [hC1Def]; nlinarith
    have hCZeroLeOne3 : C0 ≤ C1 := le_trans (by nlinarith) hC0SqLe
    have hDiagBounded : ∀ J, IsSizeBounded C1 s (diagonal2 (polyFamily J chartIndex4)) := fun J => ((hComponentSize J chartIndex4).diagonal2 hs).mono hC0SqLe hs0
    have hpS : ∀ J i l, IsSizeBounded C1 s (diagonal2 (pderiv (Sum.inl l) (polyFamily J i))) := fun J i l => by
      have := (((hComponentSize J i).pderiv2 hs (Sum.inl l)).diagonal2 hs)
      rw [hC1Def]
      exact this.mono (by nlinarith) hs0
    have hDiagAllBounded : ∀ J i, IsSizeBounded C1 s (diagonal2 (polyFamily J i)) := fun J i => ((hComponentSize J i).diagonal2 hs).mono hC0SqLe hs0
    obtain ⟨cTwo, hCTwoDef⟩ : ∃ cTwo, cTwo = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have hC1Le : C1 ≤ cTwo := by
      rw [hCTwoDef]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨cThree, hCThreeDef⟩ : ∃ cThree, cThree = 2 * (cTwo + cTwo) := ⟨_, rfl⟩
    have hEntryBounded : ∀ J i l, IsSizeBounded cThree s (crossDerivTerm (polyFamily J) chartIndex4 i l) := fun J i l => by
      have := ((hpS J i l).mul hs (hDiagBounded J)).sub2 hs ((hDiagAllBounded J i).mul hs (hpS J chartIndex4 l))
      rw [hCThreeDef, hCTwoDef]
      exact this
    obtain ⟨cFour, hCFourDef⟩ : ∃ cFour, cFour = cTwo + 2 * g := ⟨_, rfl⟩
    have hFBounded : ∀ κ, IsSizeBounded cFour s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((hDiagBounded J).mul hs (hDiagBounded J)).x_pow_mul b' (2 * g - 2 * (diagonal2 (polyFamily J chartIndex4)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← hCTwoDef] at h
        exact h.mono (C' := cFour) (by rw [hCFourDef]; omega) hs0
      · have h := (hSigmaBounded i').x_pow_mul l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := cFour) (by rw [hCFourDef]; have := hCZeroLeOne3.trans hC1Le; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have hHeightSumLe : ∑ κ, coeffHeight2 (f κ) + finrank ℚ S.k ≤ ((K * cFour + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, coeffHeight2 (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (cFour : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (hFBounded κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * cFour + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((cFour : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨degBound, hD0⟩ : ∃ degBound, degBound = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = degBound * (K * cFour + 1) := ⟨_, rfl⟩
    obtain ⟨boundConst, hBoundDef⟩ : ∃ boundConst, boundConst = degBound + H + (degBound + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, IsSizeBounded boundConst s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : coeffHeight2 (a b κ) ≤ (H : ℝ) * s := by
        calc coeffHeight2 (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, coeffHeight2 (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * cFour + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hHeightSumLe (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := isSizeBounded_of_degree_height (hd.trans hD0.symm.le) hh' hs0
      rw [hBoundDef]
      simpa [Fintype.card_fin] using this
    obtain ⟨cFive, hCFiveDef⟩ : ∃ cFive, cFive = 2 * (S.r + 1 + 1) ^ 2 * (boundConst + 2 * g) := ⟨_, rfl⟩
    have hWeightBounded : ∀ b J, IsSizeBounded cFive s (lossWeight g chartIndex4 polyFamily (a b) J) := fun b J => by
      have := IsSizeBounded.sum2 hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (diagonal2 (polyFamily J chartIndex4)).totalDegree)) (C := boundConst + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).x_pow_mul b' (2 * g - 2 * (diagonal2 (polyFamily J chartIndex4)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := boundConst + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← hCFiveDef] at this
      exact this
    obtain ⟨cSix, hCSixDef⟩ : ∃ cSix, cSix = (cFive + cThree + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨cSeven, hCSevenDef⟩ : ∃ cSeven, cSeven = 2 * (Fintype.card ι₁ + 1) ^ 2 * cSix := ⟨_, rfl⟩
    have hCoeffBounded : IsSizeBounded cSeven s (weightedCrossSum g chartIndex4 polyFamily (a b) i l) := by
      have := IsSizeBounded.sum2 hs Finset.univ
        (f := fun J => lossWeight g chartIndex4 polyFamily (a b) J * crossDerivTerm (polyFamily J) chartIndex4 i l) (C := cSix) fun J _ => by
          rw [hCSixDef]
          exact (hWeightBounded b J).mul hs (hEntryBounded J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← hCSevenDef] at this
      exact this
    have hbound : cSeven ≤ G' g := by
      have hG := hIndexJ.1
      have hLeIter2 : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.le_growth_iterate 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.thousand_le_iterate g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.val_add_le (hLeIter2 le_rfl) (c2 (by norm_num))
      have hRankLe : S.r + 1 ≤ G^[3] g := hG.val_add_le (hLeIter2 (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.val_add_le hRankLe hRankLe
      have hPowLe : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.twice_pow_le (up e1 (by norm_num)) e2
      have hC0Le : C0 ≤ G^[6] g := by
        rw [hC0Def]
        exact hG.val_add_le (up e1 (by norm_num)) hPowLe
      have hC1LeIter : C1 ≤ G^[10] g := by
        rw [hC1Def]
        have a1 : C0 + 1 ≤ G^[7] g := hG.val_add_le hC0Le (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.twice_pow_le a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.val_add_le a2 (c 8 (by norm_num) (by norm_num))
        exact hG.twice_pow_le a3 (c 9 (by norm_num) (by norm_num))
      have hC2LeIter : cTwo ≤ G^[13] g := by
        rw [hCTwoDef]
        have a1 : C1 + C1 ≤ G^[11] g := hG.val_add_le hC1LeIter hC1LeIter
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.val_add_le a1 (c 11 (by norm_num) (by norm_num))
        exact hG.twice_pow_le a2 (c 12 (by norm_num) (by norm_num))
      have hC3LeIter : cThree ≤ G^[15] g := by
        rw [hCThreeDef]
        exact hG.val_prod_le_add (c 14 (by norm_num) (by norm_num)) (hG.val_add_le hC2LeIter hC2LeIter)
      have eg : 2 * g ≤ G^[3] g := hG.val_prod_le_add (c2 (by norm_num)) (hLeIter2 le_rfl)
      have hC4LeIter : cFour ≤ G^[14] g := by
        rw [hCFourDef]
        exact hG.val_add_le hC2LeIter (up eg (by norm_num))
      have hPowFourLe : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.twice_pow_le (hG.val_add_le (hLeIter2 le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have hKLe : K ≤ G^[4] g := hKP.trans hPowFourLe
      have hDLe : degBound ≤ G^[5] g := by
        rw [hD0]
        exact hG.growth_le_step hPowFourLe
      have hHLe : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * cFour ≤ G^[15] g := hG.val_prod_le_add (up hKLe (by norm_num)) hC4LeIter
        have a2 : K * cFour + 1 ≤ G^[16] g := hG.val_add_le a1 (c 15 (by norm_num) (by norm_num))
        exact hG.val_prod_le_add (up hDLe (by norm_num)) a2
      have hBoundLe : boundConst ≤ G^[19] g := by
        rw [hBoundDef]
        have a1 : degBound + H ≤ G^[18] g := hG.val_add_le (up hDLe (by norm_num)) hHLe
        have a2 : degBound + 1 ≤ G^[6] g := hG.val_add_le hDLe (c 5 (by norm_num) (by norm_num))
        have a3 : (degBound + 1) ^ (S.r + 1) ≤ G^[7] g := hG.twice_pow_le a2 (up hRankLe (by norm_num))
        exact hG.val_add_le a1 (up a3 (by norm_num))
      have hC5Le : cFive ≤ G^[21] g := by
        rw [hCFiveDef]
        have a1 : boundConst + 2 * g ≤ G^[20] g := hG.val_add_le hBoundLe (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.val_add_le hRankLe (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.twice_pow_le a2 (c 4 (by norm_num) (by norm_num))
        have hFactorLe : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.val_prod_le_add (c 5 (by norm_num) (by norm_num)) a3
        exact hG.val_prod_le_add (up hFactorLe (by norm_num)) a1
      have hC6Le : cSix ≤ G^[24] g := by
        rw [hCSixDef]
        have a1 : cFive + cThree ≤ G^[22] g := hG.val_add_le hC5Le (up hC3LeIter (by norm_num))
        have a2 : cFive + cThree + 1 ≤ G^[23] g := hG.val_add_le a1 (c 22 (by norm_num) (by norm_num))
        exact hG.twice_pow_le a2 (c 23 (by norm_num) (by norm_num))
      have hCardLe : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have hC7Le : cSeven ≤ G^[25] g := by
        rw [hCSevenDef]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.val_add_le (hCardLe.trans hKLe) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.twice_pow_le a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.val_prod_le_add (c 6 (by norm_num) (by norm_num)) a2
        exact hG.val_prod_le_add (up a3 (by norm_num)) hC6Le
      exact hIndexJ.lift.le hC7Le (by norm_num)
    exact ⟨hCoeffBounded.1.trans hbound, hCoeffBounded.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end ArithmeticResults.LogCotangent2
