/- Reading edition
Combines translation formulas and weighted resultant estimates to enlarge a subspace one
basis vector at a time while controlling polynomial degrees, family sizes, and
coefficients.
-/

module
public import P.Consequences.A.AsymptoticRestrictionStatements
public import P.Consequences.H.HomogeneousFormsAndBasisCoordinates
public import P.Consequences.W.WeightedResultantSubspaceExtension
public import P.Arithmetic.S.ShearResultantHomogeneity
public import P.Arithmetic.S.ShearResultantTranslationInvariance
public import P.Arithmetic.L.LineCommonZeroCriterion

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

namespace WeightedResultantElimination

open MvPolynomial ArithmeticCore.V.Vojta EliminationFromFiltrationBounds

private theorem translate_monomial {L J : Type} [Field L] [DecidableEq J] (j₀ : J) (γ : J →₀ ℕ)
    (a : L) :
    translateVariable j₀ (monomial γ a) =
      Polynomial.C (monomial (γ.erase j₀) a) * (Polynomial.X + Polynomial.C (X j₀)) ^ γ j₀ := by
  have hγ : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
    ext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Finsupp.erase_ne]
  have hRenameC : translateVariable j₀ (monomial (γ.erase j₀) a) = Polynomial.C (monomial (γ.erase j₀) a) := by
    rw [translateVariable, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hj Finsupp.erase_same
    rw [ite_eq_right hj', add_zero, map_pow]
  have hsplit : monomial γ a = monomial (γ.erase j₀) a * X j₀ ^ γ j₀ := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hγ]
  have hX : translateVariable j₀ (X j₀ : MvPolynomial J L) = Polynomial.X + Polynomial.C (X j₀) := by
    rw [translateVariable, aeval_X, ite_eq_left rfl, add_comm]
  rw [hsplit, map_mul, map_pow, hRenameC, hX]

private theorem coeff_coeff_translate {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L)
    (i : ℕ) (β : J →₀ ℕ) :
    ((translateVariable j₀ F).coeff i).coeff β = ((β j₀ + i).choose i : L) * F.coeff
        (β + Finsupp.single j₀ i) := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  conv_rhs => rw [F.as_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [translate_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, X_pow_eq_monomial,
    ← map_natCast (C : L →+* MvPolynomial J L), mul_comm
        (monomial _ (1 : L)), C_mul_monomial, mul_one,
    monomial_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hik : i ≤ γ j₀
  · have key : γ.erase j₀ + Finsupp.single j₀ (γ j₀ - i) = β ↔ γ = β + Finsupp.single j₀ i := by
      constructor
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp only [hj, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
          omega
        · simp [hj, Finsupp.erase_ne]
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, Finsupp.erase_ne]
    by_cases h : γ = β + Finsupp.single j₀ i
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
      have hβ : β j₀ + i = γ j₀ := by rw [h]; simp
      rw [hβ, mul_comm]
    · rw [ite_eq_right (mt key.mp h), ite_eq_right h, mul_zero]
  · have hch : (γ j₀).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : γ ≠ β + Finsupp.single j₀ i := by
      intro h
      have := congrArg (fun f : J →₀ ℕ => f j₀) h
      simp at this
      omega
    rw [hch, ite_eq_right h]
    simp

private theorem support_card_le_of_homogeneous3 {L J : Type} [Field L] [Fintype J] {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) : F.support.card ≤ (n + 1) ^ Fintype.card J := by
  classical
  have hle : ∀ β ∈ F.support, ∀ j, β j ≤ n := by
    intro β hβ j
    have hIndexWeightEq : Finsupp.degree β = n := by
      by_contra h
      exact (mem_support_iff.mp hβ) (hF.coeff_eq_zero h)
    exact hIndexWeightEq ▸ Finsupp.le_degree j β
  calc F.support.card ≤ (Finset.univ : Finset (J → Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn
            (fun β j => (⟨min (β j) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))) (by
          intro β _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro β hβ γ hγ h
        ext j
        have := congrFun h j
        simp only [Fin.mk.injEq] at this
        rwa [min_eq_left (hle β hβ j), min_eq_left (hle γ hγ j)] at this
    _ = (n + 1) ^ Fintype.card J := by simp

private theorem translate_coeff_support_card_le {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L) (i : ℕ) : ((translateVariable j₀ F).coeff i).support.card ≤ F.support.card := by
  refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single j₀ i) ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, mem_support_iff] at hβ ⊢
    rw [coeff_coeff_translate] at hβ
    exact right_ne_zero_of_mul hβ
  · intro β _ γ _ h
    exact add_right_cancel h

private theorem translate_coeff_mem (hsum : SumIntDetClosure) {L M J : Type} [Field L] [CharZero L]
    [DecidableEq J]
    {K : ℕ} (S : LeveledWeightedFiltration L M K) (wt : J → M → ℤ) (j₀ : J) {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hFc : ∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ l) (i : ℕ) (β : J →₀ ℕ) :
    ((translateVariable j₀ F).coeff i).coeff β ∈ S.V (α + i • wt j₀ + β.sum fun j k => k • wt j) ρ
    (l + n) := by
  rw [coeff_coeff_translate]
  by_cases h0 : F.coeff (β + Finsupp.single j₀ i) = 0
  · rw [h0, mul_zero]
    exact S.zero_mem _ _ _
  have hIndexWeightEq : Finsupp.degree (β + Finsupp.single j₀ i) = n := by
    by_contra h
    exact h0 (hF.coeff_eq_zero h)
  have hle : β j₀ + i ≤ n := by
    have := Finsupp.le_degree j₀ (β + Finsupp.single j₀ i)
    simpa [hIndexWeightEq] using this
  have hch : (((β j₀ + i).choose i : ℤ) : L) ∈ S.V 0 0 n :=
    (hsum L M K S).2.1 _ n (by
      simpa using (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hle))
  have hmul := S.mul_mem _ _ _ _ _ _ _ _ hch (hFc (β + Finsupp.single j₀ i))
  have hw : (0 : M → ℤ) + (α + (β + Finsupp.single j₀ i).sum fun j k => k • wt j) =
      α + i • wt j₀ + β.sum fun j k => k • wt j := by
    rw [Finsupp.sum_add_index' (h := fun j k => k • wt j) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun j k => k • wt j)
          (zero_smul ℕ _)]
    abel
  rw [Int.cast_natCast, hw, zero_add, add_comm n l] at hmul
  exact hmul

private theorem nat_linear_combination_coeff_mem (hsum : SumIntDetClosure) {L M J : Type} [Field L] [CharZero L] {K : ℕ}
    (S : LeveledWeightedFiltration L M K) (wt : J → M → ℤ) {l : ℕ} (P : Fin l → MvPolynomial J L) (c : Fin l → ℕ)
    (α : M → ℤ)
    (ρ : ℝ) (lam cExp4 lExp2 : ℕ) (hc : ∀ i, c i ≤ 2 ^ cExp4) (hl : l ≤ 2 ^ lExp2)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (∑ i, (c i : L) • P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + cExp4 + lExp2) := by
  obtain ⟨hs, hz, -⟩ := hsum L M K S
  rw [coeff_sum]
  refine hs (Fin l) Finset.univ (fun i => ((c i : L) • P i).coeff β) _ ρ (lam + cExp4) lExp2
      (by simpa using hl)
    fun i _ => ?_
  have h1 : ((c i : ℤ) : L) ∈ S.V 0 0 cExp4 := hz (c i) cExp4 (by simpa using hc i)
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 (hP i β)
  rw [Int.cast_natCast, zero_add, zero_add, add_comm cExp4 lam] at h2
  simpa [coeff_smul, smul_eq_mul] using h2

private theorem weighted_resultant_mem (hsum : SumIntDetClosure) {R M : Type} [CommRing R] [Algebra ℚ R] {K : ℕ}
    (S' : LeveledWeightedFiltration R M K) (w : M → ℤ) {f g : Polynomial R} (n : ℕ) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hf : ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ l)
        (hg : ∀ i : ℕ, g.coeff i ∈ S'.V (α + i • w) ρ l) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ)
        ((n + n) * (l + (n + n))) := by
  have h := (hsum R M K S').2.2 (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ))
      (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) l ?_
  · rw [Fintype.card_fin] at h
    rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, EliminationFromFiltrationBounds.sum_fin_double_eq_square_add_twice,
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact S'.zero_mem _ _ _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact S'.zero_mem _ _ _

private theorem translated_resultant_coeff_mem (hsum : SumIntDetClosure) (hSieveInput : PolynomialRestrictionExtension) {L M J : Type}
    [Field L]
    [CharZero L] [Fintype J] [DecidableEq J] {K : ℕ} (S : LeveledWeightedFiltration L M K) (wt : J → M → ℤ) (j₀ : J)
    (n : ℕ)
    {l' : ℕ} (P₁ : MvPolynomial J L) (P : Fin l' → MvPolynomial J L) (c : Fin l' → ℕ) (α : M → ℤ)
    (ρ : ℝ)
    (lam : ℕ) (hc : ∀ i, c i ≤ (n * l') ^ l') (hPHomogeneous : P₁.IsHomogeneous n)
        (hHomog34 : ∀ i, (P i).IsHomogeneous n)
    (hP₁ : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (Polynomial.resultant (translateVariable j₀ P₁) (translateVariable j₀ (∑ i, (c i : L) • P i)) n n).coeff β ∈
      S.V ((2 * n) • α + n ^ 2 • wt j₀ + β.sum fun j k => k • wt j) (2 * n * ρ)
        ((n + n) * (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J + (n + n))) := by
  have hQ := nat_linear_combination_coeff_mem hsum S wt P c α ρ lam ((n * l') ^ l') l'
    (fun i => (hc i).trans ((n * l') ^ l').lt_two_pow_self.le) l'.lt_two_pow_self.le hP
  have hCoeffMemV : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ
      (lam + (n * l') ^ l' + l') :=
    fun β => S.mono _ _ _ _ _ le_rfl (by omega) (hP₁ β)
  have hSumHomog : (∑ i, (c i : L) • P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact (hHomog34 i).C_mul _
  obtain ⟨S', -, -, hSpanS, hout⟩ := hSieveInput L M K S ((n + 1) ^ Fintype.card J) J wt
  have entry : ∀ F : MvPolynomial J L, F.IsHomogeneous n →
      (∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + (n * l') ^ l' + l')) →
        ∀ i : ℕ, (translateVariable j₀ F).coeff i ∈ S'.V (α + i • wt j₀) ρ
          (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J) := by
    intro F hF hFc i
    refine hSpanS _ _ _ _ (translate_coeff_mem hsum S wt j₀ hF hFc i) ?_
    exact (translate_coeff_support_card_le j₀ F i).trans ((support_card_le_of_homogeneous3 hF).trans
      ((n + 1) ^ Fintype.card J).lt_two_pow_self.le)
  exact hout _ _ _ _ (weighted_resultant_mem hsum S' (wt j₀) n (entry P₁ hPHomogeneous hCoeffMemV) (entry _ hSumHomog hQ)) β

private theorem exists_resultant_family_fin (L : Type) [Field L] [CharZero L] (g : ℕ) (W : Submodule L (Fin g → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L) (hs : InvariantHomogeneousSystem W n ℋ)
    (hWitness : v ∉ W) :
    ∃ (i₁ : Fin ℋ.card) (hLevel13 : Finset (MvPolynomial (Fin g) L)),
      InvariantHomogeneousSystem (W ⊔ Submodule.span L {v}) (n ^ 2) hLevel13 ∧ hLevel13.card ≤ n * ℋ.card ∧
        ∀ H' ∈ hLevel13, ∃ κ : Fin (n * ℋ.card), H' = ArithmeticCore.HankelDeterminantsAndCurves.eliminationResultants n v
          (ℋ.equivFin.symm i₁ : MvPolynomial (Fin g) L)
              (fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)) κ := by
  classical
  let enumH : Fin ℋ.card → MvPolynomial (Fin g) L := fun i =>
      (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have hMemH6 : ∀ i, enumH i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, enumH i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [enumH]⟩
  have hZeroIff : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (enumH i) = 0) ↔ y ∈ ArithmeticCore.HankelDeterminantsAndCurves.scalarExtensionSubspace
          (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact aeval_eq_zero_of_mem_invariant_span hn W (enumH i) (hs.homogeneous _ (hMemH6 i))
        (hs.invariant _ (hMemH6 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (enumH i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine hWitness (mem_of_mem_span_base_change (Ω := AlgebraicClosure L) W v ((hZeroIff _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L,
        MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P =
          algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • enumH j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (hMemH6 j)).C_mul _
  have hScaledEq2 : ∀ κ, ArithmeticCore.HankelDeterminantsAndCurves.eliminationResultants n v (enumH i₁) enumH κ =
      ArithmeticCore.HankelDeterminantsAndCurves.directionalResultant n v (enumH i₁) (H₂ κ) := fun κ => rfl
  refine ⟨i₁, Finset.univ.image (ArithmeticCore.HankelDeterminantsAndCurves.eliminationResultants n v (enumH i₁) enumH), ⟨?_, ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), fun H' hOneLeH3 => ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [hScaledEq2, sq]
    exact ArithmeticCore.HankelDeterminantsAndCurves.shear_resultant_isHomogeneous L g n v _ _ (hs.homogeneous _ (hMemH6 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := ArithmeticCore.HankelDeterminantsAndCurves.shear_resultant_translation_invariant L g n v _ _ (hs.homogeneous _ (hMemH6 i₁)) (hH₂ κ)
    have ti₂ : ArithmeticCore.HankelDeterminantsAndCurves.IsTranslationInvariant (H₂ κ) w₀ := by
      unfold ArithmeticCore.HankelDeterminantsAndCurves.IsTranslationInvariant
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (hMemH6 j) w₀ hw₀]
    rw [hScaledEq2]
    exact translation_invariant_add (hinv.2 w₀ (hs.invariant _ (hMemH6 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (ArithmeticCore.HankelDeterminantsAndCurves.line_common_zero_criterion L (AlgebraicClosure L) g n ℋ.card enumH W v i₁
      (fun j => hs.homogeneous _ (hMemH6 j)) hZeroIff hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hOneLeH3
    exact ⟨κ, rfl⟩

private theorem linear_substitution_sum_smul {L A J : Type} [Field L] [Fintype J] {l : ℕ} (u : J → A → L)
    (a : Fin l → L)
    (F : Fin l → MvPolynomial A L) : segmentPoint u (∑ i, a i • F i) = ∑ i, a i • segmentPoint u (F i) := by
  simp only [segmentPoint, map_sum, map_smul]

private theorem exists_invariant_system_of_resultants (L A : Type) [Field L] [CharZero L] [Finite A] (W : Submodule L (A → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial A L)) (v : A → L) (hs : InvariantHomogeneousSystem W n ℋ) (hWitness : v ∉ W) :
    ∃ hLevel13 : Finset (MvPolynomial A L), InvariantHomogeneousSystem (W ⊔ Submodule.span L {v}) (n ^ 2) hLevel13 ∧
      ∃ l ≤ ℋ.card, hLevel13.card ≤ n * l ∧ ∀ H' ∈ hLevel13, ∃ (H₁ : MvPolynomial A L)
          (enumH : Fin l → MvPolynomial A L)
        (c : Fin l → ℕ), H₁ ∈ ℋ ∧ (∀ i, enumH i ∈ ℋ) ∧ (∀ i, c i ≤ (n * l) ^ l) ∧
        ∀ (J : Type) [Fintype J] [DecidableEq J] (u : J → A → L) (j₀ : J), u j₀ = v →
          segmentPoint u H' = Polynomial.resultant (translateVariable j₀ (segmentPoint u H₁))
            (translateVariable j₀ (∑ i, (c i : L) • segmentPoint u (enumH i))) n n := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have hNotMem : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have hWEq : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact hWitness (hWEq ▸ hw)
  obtain ⟨i₁, hiOne, hsF, hiProp, hResultantSpec⟩ := exists_resultant_family_fin L _ (W.map φ) n hn
    (ℋ.image (MvPolynomial.rename e)) (φ v) (homogeneous_system_rename_equiv e hs) hNotMem
  have hpre : ∀ i : Fin (ℋ.image (MvPolynomial.rename e)).card, ∃ H ∈ ℋ,
      MvPolynomial.rename e H =
          ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i : MvPolynomial _ L) :=
    fun i => Finset.mem_image.mp ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i).2
  choose enumH hMemH6 hCastEq13 using hpre
  refine ⟨hiOne.image (MvPolynomial.rename e.symm), ?_, _, Finset.card_image_le,
    Finset.card_image_le.trans hiProp, fun H' hOneLeH3 => ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact homogeneous_system_rename_equiv e.symm hsF
  obtain ⟨elem, hElemMem, rfl⟩ := Finset.mem_image.mp hOneLeH3
  obtain ⟨κ, rfl⟩ := hResultantSpec elem hElemMem
  have hκ : (κ : ℕ) + 1 ≤ n * (ℋ.image (MvPolynomial.rename e)).card := κ.isLt
  refine ⟨enumH i₁, enumH, fun i => ((κ : ℕ) + 1) ^ ((i : ℕ) + 1), hMemH6 i₁, hMemH6, fun i => ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hκ _).trans (Nat.pow_le_pow_right (by omega) i.isLt)
  · intro J _ _ u j₀ hu
    have hRenameEval : ∀ H : MvPolynomial A L,
        segmentPoint (fun j => u j ∘ e.symm) (MvPolynomial.rename e H) = segmentPoint u H := by
      intro H
      rw [segmentPoint_rename]
      congr 1
      funext j a
      simp
    rw [segmentPoint_rename, ArithmeticCore.HankelDeterminantsAndCurves.eliminationResultants,
      segmentPoint_directional_resultant (fun j => u j ∘ e.symm) (φ v) j₀ (by rw [hu]; rfl), linear_substitution_sum_smul]
    congr 2
    · rw [← hCastEq13 i₁, hRenameEval]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hCastEq13 i, hRenameEval, Nat.cast_pow]

private theorem add_mul_pow_le_next_iterate (hB : GrowthClosureProperties) {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ}
    (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  obtain ⟨-, -, -, -, h, -⟩ := hB G hG
  obtain ⟨h1, h2, h3, -⟩ := h i b x y hx hy
  exact ⟨h1, h2, h3⟩

private theorem le_iterate_of_le_of_le4 (hB : GrowthClosureProperties) {G : ℕ → ℕ} (hG : Good G) {i j b x : ℕ}
    (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b := by
  obtain ⟨-, -, -, h, -⟩ := hB G hG
  exact hx.trans (h i j b b hij le_rfl)

private theorem elimination_step_growth_bounds (hB : GrowthClosureProperties) {G : ℕ → ℕ} (hG : Good G) {x N l lam c : ℕ} (hN : N ≤ x)
    (hl : l ≤ x) (hLamLowerBound : lam ≤ x) (hc : c ≤ x) :
    N ^ 2 ≤ G^[99] x ∧ N * l ≤ G^[99] x ∧
      (N + N) * (lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N)) ≤ G^[99] x := by
  have z : ∀ y, y ≤ x → y ≤ G^[0] x := fun y hy => by simpa using hy
  have up : ∀ {i j y}, y ≤ G^[i] x → i ≤ j → y ≤ G^[j] x := fun hy hij => le_iterate_of_le_of_le4 hB hG hy hij
  have one : 1 ≤ G^[1] x := by
    obtain ⟨h, -⟩ := hB G hG
    have := h x
    simp only [Function.iterate_one]
    omega
  have hN1 : N ≤ G^[1] x := up (z N hN) (by norm_num)
  have hlLe : l ≤ G^[1] x := up (z l hl) (by norm_num)
  have hNlLe : N * l ≤ G^[1] x := (add_mul_pow_le_next_iterate hB hG (z N hN) (z l hl)).2.1
  have hNN : N + N ≤ G^[1] x := (add_mul_pow_le_next_iterate hB hG (z N hN) (z N hN)).1
  have hPowLe : (N * l) ^ l ≤ G^[2] x := (add_mul_pow_le_next_iterate hB hG hNlLe hlLe).2.2
  have hNOneLe : N + 1 ≤ G^[2] x := (add_mul_pow_le_next_iterate hB hG hN1 one).1
  have hpc : (N + 1) ^ c ≤ G^[3] x := (add_mul_pow_le_next_iterate hB hG hNOneLe (up (z c hc) (by norm_num))).2.2
  have s1 : lam + (N * l) ^ l ≤ G^[3] x := (add_mul_pow_le_next_iterate hB hG (up (z lam hLamLowerBound) (by norm_num)) hPowLe).1
  have s2 : lam + (N * l) ^ l + l ≤ G^[4] x := (add_mul_pow_le_next_iterate hB hG s1 (up (z l hl) (by norm_num))).1
  have hSumFive : lam + (N * l) ^ l + l + N ≤ G^[5] x :=
      (add_mul_pow_le_next_iterate hB hG s2 (up (z N hN) (by norm_num))).1
  have hSumSix : lam + (N * l) ^ l + l + N + (N + 1) ^ c ≤ G^[6] x :=
    (add_mul_pow_le_next_iterate hB hG hSumFive (up hpc (by norm_num))).1
  have hSumSeven : lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N) ≤ G^[7] x :=
    (add_mul_pow_le_next_iterate hB hG (up hSumSix (by norm_num)) (up hNN (by norm_num))).1
  have hNNBound := (add_mul_pow_le_next_iterate hB hG (up hNN (by norm_num)) hSumSeven).2.1
  refine ⟨up ?_ (by norm_num : 1 ≤ 99), up hNlLe (by norm_num), up hNNBound (by norm_num)⟩
  rw [sq]
  exact (add_mul_pow_le_next_iterate hB hG (z N hN) (z N hN)).2.1

private theorem exists_bounded_family_for_span (hB : GrowthClosureProperties) (hsum : SumIntDetClosure) (hSieveInput : PolynomialRestrictionExtension)
    {G : ℕ → ℕ}
    (hG : Good G) {L A : Type} [Field L] [CharZero L] [Fintype A] (n g : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : InvariantHomogeneousSystem ⊥ n ℋ)
    (hng : n ≤ g)
    (hCardLe48 : ℋ.card ≤ g) (s : Finset A) :
    ∃ (N : ℕ) (hLevel13 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      InvariantHomogeneousSystem (Submodule.span L (v '' ↑s)) N hLevel13 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      N ≤ G^[99 * s.card] g ∧ hLevel13.card ≤ G^[99 * s.card] g ∧
      ∀ (M J : Type) [Fintype J] (K : ℕ) (S : LeveledWeightedFiltration L M K) (wt : J → M → ℤ) (u : J → A → L)
          (j : A → J)
        (η : ℝ), Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (segmentPoint u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ H ∈ hLevel13, ∀ β : J →₀ ℕ, (segmentPoint u H).coeff β ∈
            S.V (∑ b, e b • wt (j b) + β.sum fun i k => k • wt i) (2 ^ s.card * η * N)
                (G^[99 * s.card] g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, by simpa using hng,
        by simpa using hCardLe48, ?_⟩
    intro M J _ K S wt u j η _ _ hEta14 H hH β
    simpa using hEta14 H hH β
  | insert b s hb ih =>
    obtain ⟨N, hLevel13, e, hN, hNProp, he, hSpanData, hcb, hsize⟩ := ih
    obtain ⟨correction, hCorr, l, hl, hDegree, hScaledEq2⟩ := exists_invariant_system_of_resultants L A _ N hN hLevel13 (v b) hNProp
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    have hgx : g ≤ G^[99 * s.card] g := le_iterate_of_le_of_le4 hB hG (i := 0) (by simp) (Nat.zero_le _)
    have hIterSplit : G^[99 * (insert b s).card] g = G^[99] (G^[99 * s.card] g) := by
      rw [Finset.card_insert_of_notMem hb, ← Function.iterate_add_apply]
      congr 1
      ring
    have hIterMono := fun c (hc : c ≤ G^[99 * s.card] g) =>
      elimination_step_growth_bounds hB hG (lam := G^[99 * s.card] g) hSpanData (hl.trans hcb) le_rfl hc
    refine ⟨N ^ 2, correction, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_,
        ?_, ?_, ?_⟩
    · have hSpanInsert : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [hSpanInsert]
      exact hCorr
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · rw [hIterSplit]
      exact (hIterMono 0 (Nat.zero_le _)).1
    · rw [hIterSplit]
      exact hDegree.trans (hIterMono 0 (Nat.zero_le _)).2.1
    · intro M J _ K S wt u j η hEtaSpec hu hEta14 H hH β
      obtain ⟨H₁, enumH, c, hH₁, hMemH6, hc, hrel⟩ := hScaledEq2 H hH
      rw [hrel J u (j b) (hu b)]
      have h := translated_resultant_coeff_mem hsum hSieveInput S wt (j b) N (segmentPoint u H₁) (fun i => segmentPoint u (enumH i)) c
        (∑ c, e c • wt (j c)) (2 ^ s.card * η * N) (G^[99 * s.card] g) hc
        (CoordinateBoundFromElimination.segmentPoint_isHomogeneous u (hNProp.homogeneous _ hH₁))
        (fun i => CoordinateBoundFromElimination.segmentPoint_isHomogeneous u (hNProp.homogeneous _ (hMemH6 i)))
        (hsize M J K S wt u j η hEtaSpec hu hEta14 _ hH₁)
            (fun i => hsize M J K S wt u j η hEtaSpec hu hEta14 _ (hMemH6 i)) β
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η *
          ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rw [hα, hρ] at h
      refine S.mono _ _ _ _ _ le_rfl ?_ h
      rw [hIterSplit]
      exact (hIterMono _ (hEtaSpec.trans hgx)).2.2

end WeightedResultantElimination

open WeightedResultantElimination MvPolynomial in
theorem weighted_resultant_elimination : WeightedResultantElimination := by
  classical
  intro hB hsum hSieveInput G G' hJ13 F A _ _ _ _ n g ℋ v a hn h₀ hg
  have hG := hJ13.1
  obtain ⟨m, hLevel13, e, hm, hNProp, he, -, -, hsize⟩ := exists_bounded_family_for_span hB hsum hSieveInput hG n g hn ℋ v h₀
      (by omega)
    (by omega) (Finset.univ.erase a)
  obtain ⟨R, hR, hRSpec⟩ := CoordinateBoundFromElimination.exists_eval_basis_ne_zero v a hNProp
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, hRSpec, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ K S wt u j η hη hEtaAux hu hEta14 i
    have h := hsize M J K S wt u j η hEtaAux hu hEta14 R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      CoordinateBoundFromElimination.coeff_single_eq_eval_basis_vector (CoordinateBoundFromElimination.segmentPoint_isHomogeneous u (hNProp.homogeneous R hR)),
      CoordinateBoundFromElimination.eval_single_segmentPoint,
      CoordinateBoundFromElimination.eval_eq_mul_repr_pow_of_invariant v a (hNProp.homogeneous R hR) (hNProp.invariant R hR)] at h
    refine S.mono _ _ _ _ _ ?_ ?_ h
    · have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
      nlinarith
    · obtain ⟨-, -, -, hmono, -, -, hCardBound, -⟩ := hB G hG
      have hCardA : Fintype.card A ≤ g := by omega
      have hk : (Finset.univ.erase a).card ≤ G^[97] g :=
        (hcard.trans hCardA).trans (hmono 0 97 g g (by norm_num) le_rfl)
      have hx := hCardBound g (Finset.univ.erase a).card (fun k => G^[99 * k] g) hk
        (hmono 0 99 g g (by norm_num) le_rfl) (fun k _ => by
          rw [← Function.iterate_add_apply]
          exact le_of_eq (by congr 1; ring))
      have hJ2 := hJ13.2 g
      rw [Function.iterate_one] at hJ2
      exact (hmono 0 99 _ _ (by norm_num) le_rfl).trans (hx.trans hJ2)

end ArithmeticResults.Curves2
