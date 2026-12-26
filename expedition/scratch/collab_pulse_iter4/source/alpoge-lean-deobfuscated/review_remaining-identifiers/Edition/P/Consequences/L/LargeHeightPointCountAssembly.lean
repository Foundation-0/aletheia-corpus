/- Reading edition
Combines function arithmetic, differential basis properties, local auxiliary bounds and
additional uniform estimates to derive a counting bound for points of large height.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
import P.Consequences.H.HeightAndGrowthAuxiliaryLemmas
import P.Arithmetic.T.TraceMatrixAndBivariateDegreeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds
open LargeHeightPlaceCountAssembly

theorem assemble_large_height_point_count : LargeHeightPlaceCountAssembly := by
  intro signBit hSpan G G' hlift hrep hData hcover hUniform N Q err hFiberSum F K _ _ _ _ P t₀ y₀ g g' hK hgen hMinConjHeight hHomogRel
    hgg' hQ
  classical
  have hG := hlift.1
  set H := height2 P with hHDef
  have hHNonneg : 0 ≤ H := height_nonneg12 P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, hBasisData, hBasis12, hSpec30⟩ := hData F K P t₀ y₀ g H hK hMinConjHeight hHomogRel le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, hXiSpec, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ hBasisData
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set growthBound := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := le_nat_mul_one_add hH₁ (one_le_growth2 hG g₁)
  have hH2LeH3 : H₂ ≤ H₃ := le_nat_mul_one_add (hH₁.trans hH₂) (one_le_growth2 hG g₂)
  have hH3LeH4 : H₃ ≤ H₄ := le_nat_mul_one_add ((hH₁.trans hH₂).trans hH2LeH3) (one_le_growth2 hG g₃)
  have hG1LeG2 : g₁ ≤ g₂ := le_growth5 hG g₁
  have hG2LeG3 : g₂ ≤ g₃ := le_growth5 hG g₂
  have hg34 : g₃ ≤ g₄ := le_growth5 hG g₃
  have hModel := hBasisData.model
  have hDt : 𝓑.D 𝓑.t = 1 := 𝓑.hTrans4
  obtain ⟨-, hRep2_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ hModel hDt (degree_le_mono2 hBasisData.degree hG1LeG2)
    (hBasisData.height_le.trans hH₂)
  obtain ⟨-, hRep3_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ hModel hDt
    (degree_le_mono2 hBasisData.degree (hG1LeG2.trans hG2LeG3)) ((hBasisData.height_le.trans hH₂).trans hH2LeH3)
  obtain ⟨hRep4a, hRep4_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ hModel hDt
    (degree_le_mono2 hBasisData.degree ((hG1LeG2.trans hG2LeG3).trans hg34)) (((hBasisData.height_le.trans hH₂).trans hH2LeH3).trans hH3LeH4)
  obtain ⟨hli, -, hCardLe, -, -⟩ := hSpan F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans hCardLe))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have hDrNe : 𝓑.D r ≠ 0 := derivation_ne_zero_of_transcendental hK 𝓑.D hDt (transcendental_ratio_of_linearIndependent hK hli ha)
  have hTwoG1 : 2 * g₁ ≤ g₂ := (two_mul_add_one_le_growth2 hG g₁).trans' (Nat.le_succ _)
  have hCompat2_3 : ∀ a, DegreeCompatible F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := hBasisData.hSuccDegreeLePow a.1
    have := degree_compatible_parameter_pow_mul (hH₁) (hBasisData.basis a.1).2 (a.2 : ℕ)
    exact degree_compatible_mono this (by omega) hH₂
  have hCompatInv : DegreeCompatible F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (hRep2_2 s₀ s₀ (hCompat2_3 a₀) (hCompat2_3 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have hCompatR3 : DegreeCompatible F 𝓑.t y₁ g₄ H₄ r :=
    (hRep3_2 s₁ s₀⁻¹ (degree_compatible_mono (hCompat2_3 a₁) hG2LeG3 hH2LeH3) hCompatInv).1 _ (Or.inr (Or.inl rfl))
  have hOneLeG4_2 : 1 ≤ g₄ := one_le_growth2 hG g₃
  have hH4Nonneg : 0 ≤ H₄ := ((hH₁.trans hH₂).trans hH2LeH3).trans hH3LeH4
  have hCompatMono : ∀ f, DegreeCompatible F 𝓑.t y₁ g₁ H₁ f → DegreeCompatible F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    degree_compatible_mono hf ((hG1LeG2.trans hG2LeG3).trans hg34) ((hH₂.trans hH2LeH3).trans hH3LeH4)
  set goodPlaces : Set (points2 F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, residueValue O (𝓑.ω l) ≠ 0 ∧ residueValue O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (residueValue O 𝓑.t) ≠ 0 ∧ residueValue O s₀ ≠ 0 ∧
    ht (residueValue O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (residueValue O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (residueValue O b) ≤ G g₄ * (1 + H₄ + ht (residueValue O 𝓑.t))} with hGrowth9
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have hBadCard : goodPlacesᶜ.encard ≤ β := by
    have hZeroCount : ∀ a, DegreeCompatible F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : points2 F K | residueValue O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((hRep4_2 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, DegreeCompatible F 𝓑.t y₁ g₄ H₄ a → DegreeCompatible F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : points2 F K | (G g₄ : ℝ) * (1 + H₄ + ht (residueValue O a)) < ht (residueValue O b)}.encard ≤ G g₄ :=
      fun a b ha hb hNe => (hRep4_2 a b ha hb).2.2 hNe
    have hCompat4_2 : ∀ a, DegreeCompatible F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      degree_compatible_mono (hCompat2_3 a) (hG2LeG3.trans hg34) (hH2LeH3.trans hH3LeH4)
    have hTCompat : DegreeCompatible F 𝓑.t y₁ g₄ H₄ 𝓑.t := degreeCompatible_param hOneLeG4_2 hH4Nonneg
    have hYCompat : DegreeCompatible F 𝓑.t y₁ g₄ H₄ y₁ := degreeCompatible_y hOneLeG4_2 hH4Nonneg
    have hDtNe : 𝓑.D 𝓑.t ≠ 0 := by rw [hDt]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← hModel.natDegree_eq]
      exact hBasisData.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := basis_table_det_ne_zero 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound.nat_degree_det_le_card_mul3 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound.natDegree_table_le 𝓑 hBasisData.hSuccDegreeLePow l l' 0
    have hroots : {O : points2 F K | p.eval (residueValue O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : points2 F K | p.eval (residueValue O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : points2 F K | residueValue O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : points2 F K | residueValue O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (signBit F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, DegreeCompatible F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ DegreeCompatible F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨hCompatMono _ (hBasisData.basis l).1, hCompatMono _ (hBasisData.basis l).2⟩
    have hOmegaNe : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have hDualNe : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.deltaBound l l
      simp [h] at this
    have hOmegaZeros : (⋃ l, {O : points2 F K | residueValue O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => hZeroCount _ (hbasis l).1 (hOmegaNe l)).trans ?_
      simp
    have hDualZeros : (⋃ l, {O : points2 F K | residueValue O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => hZeroCount _ (hbasis l).2 (hDualNe l)).trans ?_
      simp
    set badPlaces := {O : points2 F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set rootPlaces := {O : points2 F K | p.eval (residueValue O 𝓑.t) = 0}
    set s0Zeros := {O : points2 F K | residueValue O s₀ = 0}
    set heightBad := {O : points2 F K | (G g₄ : ℝ) * (1 + H₄ + ht (residueValue O r)) < ht (residueValue O 𝓑.t)}
    set C : K → Set (points2 F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (residueValue O 𝓑.t)) < ht (residueValue O b)}
    have hsub : goodPlacesᶜ ⊆ badPlaces ∪ (⋃ l, {O : points2 F K | residueValue O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : points2 F K | residueValue O (𝓑.dual l) = 0}) ∪ rootPlaces ∪ s0Zeros ∪ heightBad ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hGrowthLe9⟩, h7⟩, hMulLe80⟩, hSqExpand5⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 hGrowthLe9, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 hMulLe80
      · exact not_lt.1 hSqExpand5
    have key : ∀ (s t : Set (points2 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have hIterEq3 := hZeroCount s₀ (hCompat4_2 a₀) hs₀
    have hDistRT := hc3 r 𝓑.t hCompatR3 hTCompat hDrNe
    have hDistTY := hc3 𝓑.t y₁ hTCompat hYCompat hDtNe
    have hDistTT0 := hc3 𝓑.t t₀ hTCompat (hCompatMono _ hBasis12) hDtNe
    have hDistTY0 := hc3 𝓑.t y₀ hTCompat (hCompatMono _ hSpec30) hDtNe
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ hRep4a hOmegaZeros) hDualZeros) hroots) hIterEq3) hDistRT) hDistTY) hDistTT0) hDistTY0).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have hTopLeftEqOne : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, hTopLeftEqOne]
      omega
    exact_mod_cast hβ'
  set ScaleBounds3 : Set (points2 F K) := {O | G' g * (1 + H + e) < ht (residueValue O t₀) + ht (residueValue O y₀)} with hPrimeBound8
  by_contra hPowLe
  rw [not_le] at hPowLe
  set T := ScaleBounds3 ∩ goodPlaces with hT
  have hGridSpec : G (growthBound + N g') + β ≤ G' (g + N g') ∧ G growthBound ≤ g' ∧ 64 * (1 + G (g₄ + growthBound)) ^ 8 ≤ G' g := by
    have hle := le_growth5 hG
    have h2 := two_mul_add_one_le_growth2 hG
    have hmono := hG.1
    have hIterEq3 : g₄ = G^[4] g := rfl
    have hgB : growthBound ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have hGrowthLe9 : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have hSqExpand5 : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have hPowerLowerBound := Nat.le_mul_self g₃
        rw [hSqExpand5]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have hGLe : G (g₄ + growthBound) ≤ G^[6] g := by
      have : g₄ + growthBound ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + growthBound) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have hNineLe : 9 ≤ G (g₄ + growthBound) := by
      have := twenty_seven_le_growth hG (b := g₄ + growthBound) (by omega)
      omega
    have hIterLift : ∀ b, G^[7] b ≤ G' b := fun b => (iterate_mono6 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have hgLeC : g ≤ c := Nat.le_add_right _ _
      have hGridLe : growthBound ≤ G^[4] c := hgB.trans ((hmono.iterate 4) hgLeC)
      have hNLe : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (iterate_mono6 hG c (Nat.zero_le 4))
      have hs : growthBound + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have hGLeIter : G (growthBound + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have hTwentySevenLe : 27 ≤ G g₄ := twenty_seven_le_growth hG (by have := twenty_seven_le_growth hG (b := g₃ + 1) (by omega); omega)
        have hg1LeG2 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have hAux := twelve_cube_le_self_pow (G g₄) (by omega)
        have hGBound := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left hg1LeG2 3
          have hMulLe80 : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ hg1LeG2
          have hSqExpand5 : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have hPowerLowerBound : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have hTopLeftEqOne : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [hTopLeftEqOne]
          linarith
        have hGrowthLe9 : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) hgLeC
        exact hb.trans (hAux.trans (hGBound.trans hGrowthLe9))
      have h7 := h2 (G^[6] c)
      have hMulLe80 : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := hIterLift c
      omega
    · have : G growthBound ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := iterate_mono6 hG g (by norm_num)
      have := hIterLift g
      omega
    · have h1 := scaled_eighth_pow_le_self_pow _ hNineLe
      have h3 := hG.2 (G (g₄ + growthBound))
      have h4 : G (G (g₄ + growthBound)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono hGLe
      have := hIterLift g
      omega
  have hTcard : (G (growthBound + N g') : ℕ∞) < T.encard := by
    have h1 : ScaleBounds3.encard ≤ T.encard + goodPlacesᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ goodPlaces
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (growthBound + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast hGridSpec.1
    exact absurd ((hPowLe.trans_le h1).trans_le ((add_le_add hle hBadCard).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with hUDef4
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ DegreeCompatible F 𝓑.t y₁ growthBound H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (hXiSpec u hu).1 (by rw [h0, map_zero]), degree_compatible_mono (hXiSpec u hu).2 (by omega) hH2LeH3⟩
    · obtain ⟨v, hvMem, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(hXiSpec v hvMem).1, degree_compatible_mono ((hRep2_2 v v (hXiSpec v hvMem).2 (hXiSpec v hvMem).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have hUCard2 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have hCardSum : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ growthBound := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, hEval, hz, hEvalSmul⟩ := hUniform N Q err hFiberSum F K P₁ 𝓑.t y₁ 𝓑.D growthBound g' H₃ Empty Unit 𝒰
    (singleCopyModel 𝓑.D) Empty.elim Subtype.val 𝒰 S T hModel hDt (degree_le_mono2 hBasisData.degree (by omega))
    ((hBasisData.height_le.trans hH₂).trans hH2LeH3) (fun j => j.elim) hCardSum
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, quotOfSize_of_eq_var (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans hH2LeH3⟩) hGridSpec.2.1 hQ hTcard
  obtain ⟨⟨hOMem, hOProps⟩, hΦ, -⟩ := hx ()
  set O := x () with hODef
  obtain ⟨⟨htMemO, hyMemO, hDualMem2⟩, hOmegaMem, hDetMem, hs0Val, hτ, hb⟩ := hOProps
  obtain ⟨phiO, hPhiOMap, hValMul5, hInvMemO⟩ := (signBit F K).1 O
  have hUMem6 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have hZVal : ∀ f ∈ O.1, z.val f = residueValue O f := fun f hf => (hEval.mem (Sum.inr ()) f hf).2
  have hValNe : ∀ u ∈ Ξ, residueValue O u ≠ 0 ∧ residueValue O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨hZVal u (hUMem6 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      hZVal _ (hUMem6 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have hOmegaDualMem : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨mem_of_point_eval_ne_zero (hOmegaMem l).1, mem_of_point_eval_ne_zero (hOmegaMem l).2⟩
  have hsMem9 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem htMemO _) (hOmegaDualMem a.1).2
  have hs0Mem := hsMem9 a₀
  have hs0InvMem : s₀⁻¹ ∈ O.1 := hInvMemO s₀ hs0Val
  have hRVal : residueValue O r = residueValue O s₁ / residueValue O s₀ := by
    rw [hr, value_mul2 hPhiOMap (hsMem9 a₁) hs0InvMem, value_inv hPhiOMap hs0Mem hs0InvMem hs₀, div_eq_mul_inv]
  have hLogDeriv : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ residueValue O (𝓑.D u / u) = residueValue O (𝓑.D u) / residueValue O u := by
    intro u hu
    have huMemU := hUMem6 u (Finset.mem_union_left _ hu)
    have hDuMem := hUMem6 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have hInvMem := hInvMemO u (hValNe u hu).1
    have hu0 : u ≠ 0 := fun h0 => (hXiSpec u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hDuMem hInvMem, ?_⟩
    rw [div_eq_mul_inv, value_mul2 hPhiOMap hDuMem hInvMem, value_inv hPhiOMap huMemU hInvMem hu0, div_eq_mul_inv]
  set H' := ht (residueValue O 𝓑.t) + ht (residueValue O y₁) + ∑ l, (ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l)))
  have hHtOmega : ∀ l, ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l)) ≤
      ∑ l, (ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l)))
      (fun _ _ => add_nonneg (ht_nonneg6 _) (ht_nonneg6 _)) (Finset.mem_univ l)
  have hOGood : IsGoodPoint 𝓑 y₁ H' O := by
    refine ⟨hDualMem2, hDetMem, fun f hf => ?_⟩
    have h0 := ht_nonneg6 (residueValue O 𝓑.t)
    have h1 := ht_nonneg6 (residueValue O y₁)
    have h2 : 0 ≤ ∑ l, (ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (ht_nonneg6 _) (ht_nonneg6 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨htMemO, by linarith⟩
    · exact ⟨hyMemO, by linarith⟩
    · have := hHtOmega l
      have := ht_nonneg6 (residueValue O (𝓑.dual l))
      exact ⟨(hOmegaDualMem l).1, by linarith⟩
    · have := hHtOmega l
      have := ht_nonneg6 (residueValue O (𝓑.ω l))
      exact ⟨(hOmegaDualMem l).2, by linarith⟩
  have hcov := hloc O H' hOGood fun u hu => (hValNe u hu).1
  set E := (G growthBound : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁))) / (g' + 1) + e
    with hE
  have hExtend := hEvalSmul (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(hXiSpec u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have hBound := ht_div_le_of_local_bounds Ξ (residueValue O) (fun k => residueValue O (𝓑.D k)) S (G g₁) E (x₁ := residueValue O s₁)
    (x₂ := residueValue O s₀) hs0Val hValNe
    (fun w ν hν hMem => by
      obtain ⟨u, hu, hUnitProp2⟩ := (hcov w).1 ν hν hMem
      exact ⟨u, hu, by rw [← (hLogDeriv u hu).2]; exact hUnitProp2 a₁, by rw [← (hLogDeriv u hu).2]; exact hUnitProp2 a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, hUnitProp2⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (hUnitProp2 a₁ a₁).1, (hUnitProp2 a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := hExtend (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (hEval.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [hZVal _ (hUMem6 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = residueValue O (𝓑.D k) / residueValue O k := fun k hk => by
        rw [← (hLogDeriv k hk).2]
        exact hZVal _ (hLogDeriv k hk).1
      have ha' : (fun v => residueValue O (𝓑.D (a v)) / residueValue O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => residueValue O (𝓑.D (b w)) / residueValue O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← hRVal] at hBound
  have hunit : ∑ i : Unit, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁)) = ht (residueValue O 𝓑.t) + ht (residueValue O y₁) := by
    simp [hODef]
  rw [hE, hunit] at hBound
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + growthBound) with hMDef
  have hGLeM := hG.1
  have hGBounded : ∀ b, b ≤ g₄ + growthBound → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast hGLeM hb
  have hg01 : g ≤ g₁ := le_growth5 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := hGridSpec.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast hGridSpec.2.2
  exact false_of_height_estimates (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (cFifth := G g₄) (cSixth := G growthBound)
    (Nat.cast_nonneg _) hHNonneg he0
    ⟨Nat.cast_nonneg _, hGBounded _ (by omega)⟩ ⟨Nat.cast_nonneg _, hGBounded _ (by omega)⟩
    ⟨Nat.cast_nonneg _, hGBounded _ (by omega)⟩ ⟨Nat.cast_nonneg _, hGBounded _ (by omega)⟩
    ⟨Nat.cast_nonneg _, hGBounded _ (by omega)⟩ ⟨Nat.cast_nonneg _, hGBounded _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => ht_nonneg6 _) (ht_nonneg6 _) (ht_nonneg6 _) (ht_nonneg6 _) hBound hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) hOMem

end ArithmeticResults.Curves2
