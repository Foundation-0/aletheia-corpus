import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.PolarisationJets

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial Finset Polarisation

variable {r k : ℕ}

private def IsFirst (I : Finset (Fin (r * k))) : Prop := firstCopies (k := k) (typeOf I) = I

private instance : DecidablePred (IsFirst (r := r) (k := k)) := fun _ => decEq _ _

private theorem le_of_mem_exps {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ exps r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (mem_exps.1 h).2).le.trans hm

private theorem card_firstCopies {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (firstCopies (k := k) μ).card = μ.degree := by
  rw [← degree_typeOf, typeOf_firstCopies hμ]

private theorem isFirst_firstCopies {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    IsFirst (firstCopies (k := k) μ) := by
  unfold IsFirst
  rw [typeOf_firstCopies hμ]

private def firstEquiv {m : ℕ} (hm : m ≤ k) :
    {I : JetIndex m (r * k) // IsFirst I.1} ≃ {μ // μ ∈ exps r m} where
  toFun I := ⟨typeOf I.1.1, typeOf_mem_exps I.1⟩
  invFun μ := ⟨⟨firstCopies μ.1, by
    rw [card_firstCopies (le_of_mem_exps hm μ.2)]
    exact mem_exps.1 μ.2⟩, isFirst_firstCopies (le_of_mem_exps hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (typeOf_firstCopies (le_of_mem_exps hm μ.2))

private def polarMatrix {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (JetIndex m (r * k)) (JetIndex m (r * k)) R := fun I I' =>
  if IsFirst I.1 then monoCoeff Φ (typeOf I.1) (typeOf I'.1) else if I' = I then 1 else 0

private theorem isUnit_det_polarMatrix {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : IsInverse m Φ G) :
    IsUnit (polarMatrix (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => IsFirst I.1) (fun I hI I' hI' => by
    simp only [polarMatrix, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (polarMatrix (k := k) m Φ) (fun I => ¬IsFirst I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold polarMatrix
    rw [ite_eq_right I.2]
    by_cases hII : I = I'
    · subst hII
      simp
    · rw [ite_eq_right hII, ite_eq_right (fun h => hII (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ exps r m} {μ // μ ∈ exps r m} R := fun μ ν =>
    monoCoeff Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ exps r m} {μ // μ ∈ exps r m} R := fun μ ν =>
    monoCoeff G μ.1 ν.1
  have hfirst : Matrix.toSquareBlockProp (polarMatrix (k := k) m Φ) (fun I => IsFirst I.1) =
      A.submatrix (firstEquiv hm) (firstEquiv hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold polarMatrix
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact lowOrder_aeval_monomial hG ν.1 0 (by
        rw [map_zero]
        exact (mem_exps.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (mem_exps.1 μ.2).2
    rw [coeff_aeval_eq_sum hΦ hT (mem_exps.1 μ.2).2, coeff_monomial, ← sum_coe_sort (exps r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ exps r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * monoCoeff Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, hfirst, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def polarRank {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : JetIndex m (r * k)) : ℕ :=
  if IsFirst I.1 then m * Fintype.card (JetIndex m (r * k)) + ρ (typeOf I.1)
  else
    (Fintype.equivFin (JetIndex m (r * k)) I : ℕ) + Fintype.card (JetIndex m (r * k)) * I.1.card

private theorem polarRank_lt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : JetIndex m (r * k)}
    (hI : ¬IsFirst I.1) : polarRank ρ I < m * Fintype.card (JetIndex m (r * k)) := by
  simp only [polarRank, ite_eq_right hI]
  have h1 := (Fintype.equivFin (JetIndex m (r * k)) I).2
  have h2 : Fintype.card (JetIndex m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (JetIndex m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem le_polarRank {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : JetIndex m (r * k)}
    (hI : IsFirst I.1) : m * Fintype.card (JetIndex m (r * k)) ≤ polarRank ρ I := by
  simp only [polarRank, ite_eq_left hI]
  omega

private theorem polarRank_lt_of_card_lt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : JetIndex m (r * k)} (hI : ¬IsFirst I.1) (hI' : ¬IsFirst I'.1)
    (h : I.1.card < I'.1.card) :
    polarRank ρ I < polarRank ρ I' := by
  simp only [polarRank, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (JetIndex m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (JetIndex m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem card_le_of_polarRank_lt {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : JetIndex m (r * k)} (hI : ¬IsFirst I.1) (hI' : ¬IsFirst I'.1)
    (h : polarRank ρ I < polarRank ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (polarRank_lt_of_card_lt ρ hI' hI hc).le)

private theorem polarRank_injective {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (exps r m)) :
    Function.Injective (polarRank (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : IsFirst I.1 <;> by_cases hI' : IsFirst I'.1
  · simp only [polarRank, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (typeOf_mem_exps I) (typeOf_mem_exps I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg firstCopies this).trans hI'))
  · have := polarRank_lt ρ hI'
    have := le_polarRank ρ hI
    omega
  · have := polarRank_lt ρ hI
    have := le_polarRank ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (polarRank_lt_of_card_lt ρ hI hI' hc).ne
    · simp only [polarRank, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (polarRank_lt_of_card_lt ρ hI' hI hc).ne'

private theorem monomial_typeOf_ite (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (typeOf J) (if J = a then x else 0) = if J = a then monomial (typeOf a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def swapRel (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem diagOf_swapRel (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : typeOf I₀ = typeOf I) :
    diagOf (swapRel N I I₀) = 0 := by
  simp only [diagOf, swapRel, map_sub, sum_sub_distrib, monomial_typeOf_ite, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem derivAt_swapRel {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    derivAt s (swapRel N I I₀) I' =
      N * jetRow (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * jetRow (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [derivAt, swapRel, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem jetRow_self {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    jetRow x I I = 1 := by
  simp [jetRow]

private theorem jetRow_of_not_subset {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : jetRow x I J = 0 := by
  simp [jetRow, h]

private def polarOf (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = firstCopies α then P.coeff α else 0

private theorem diagOf_polarOf {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    diagOf (polarOf (k := k) P) = P := by
  simp only [diagOf, polarOf, map_sum, monomial_typeOf_ite]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [typeOf_firstCopies (hP α hα)]

private theorem weightLe_polarOf {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    WeightLe ℓ (polarOf (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = firstCopies α
  · obtain ⟨α, hα, rfl⟩ := h
    have hval : polarOf (k := k) P (firstCopies α) = P.coeff α := by
      rw [polarOf, sum_eq_single α]
      · simp
      · intro β hβ hne
        rw [ite_eq_right]
        intro heq
        apply hne
        rw [← typeOf_firstCopies (k := k) (hP β hβ), ← heq, typeOf_firstCopies (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [hval, card_firstCopies (hP α hα)]
    exact hle α
  · have hval : polarOf (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [hval, Int.cast_zero, abs_zero, zero_mul]
    exact hB

section Forms
variable {F : Type} [Field F]

private theorem jetForm_first {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : JetIndex m (r * k)} (hI : IsFirst I.1) :
    jetForm (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polarMatrix m Φ) I c =
      (aeval Φ (taylorAt s (diagOf c))).coeff (typeOf I.1) := by
  rw [coeff_taylorAt_diagOf s hΦ c hc (by rw [degree_typeOf]; exact I.2.2)]
  unfold jetForm polarMatrix
  simp only [hI, ite_true]
  rfl

private theorem jetForm_not_first {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : JetIndex m (r * k)} (hI : ¬IsFirst I.1) :
    jetForm (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polarMatrix m Φ) I c =
      derivAt s c I.1 := by
  unfold jetForm polarMatrix
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end Forms

theorem polarise : Polarise := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨PF⟩
  obtain ⟨G, hG⟩ := PF.inv
  have hΦ : ∀ i, constantCoeff (PF.Φ i) = 0 := fun i => (hG.1 i).1
  have hH0 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : JetIndex m (r * k), ∀ i, typeOf I.1 i ≤ k :=
    fun I => le_of_mem_exps hm (typeOf_mem_exps I)
  have hwt : ∀ I : JetIndex m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := polarMatrix m PF.Φ
    unit := isUnit_det_polarMatrix hm hG
    adapted := ?_
    rank := polarRank PF.rank
    rank_inj := polarRank_injective PF.rank_inj
    step := fun I => if IsFirst I.1 then PF.step (typeOf I.1) else 1
    step_ne := ?_
    wt := fun I => if IsFirst I.1 then PF.wt (typeOf I.1) else ℓ * I.1.card
    wt_le := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold polarMatrix at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (monoCoeff_eq_zero hΦ (by rw [degree_typeOf, degree_typeOf]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact PF.step_ne _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp hH0
  · intro I
    split_ifs
    · exact PF.wt_le _ (typeOf_mem_exps I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : IsFirst I.1
    · obtain ⟨P, hP, hco, hzero, hle⟩ := PF.shift (typeOf I.1) (typeOf_mem_exps I) N
      have hPk : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := diagOf_polarOf hPk
      have hval : value (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (polarOf P) = 0 := by
        rw [value_eq_aeval, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨polarOf P, hval, ?_, ?_, ?_⟩
      · rw [jetForm_first s hΦ _ hval hI, hdiag, hco]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : IsFirst I'.1
        · rw [jetForm_first s hΦ _ hval hI', hdiag]
          refine hzero _ (typeOf_mem_exps I') ?_
          simp only [polarRank, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((polarRank_lt _ hI').le.trans (le_polarRank _ hI)))
      · refine weightLe_polarOf hPk (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have htype : typeOf (firstCopies (k := k) (typeOf I.1)) = typeOf I.1 :=
        typeOf_firstCopies (hbound I)
      have hne : I.1 ≠ firstCopies (typeOf I.1) := fun h => hI h.symm
      have hcard : (firstCopies (k := k) (typeOf I.1)).card = I.1.card := by
        rw [← degree_typeOf, htype, degree_typeOf]
      have hfirst0 : IsFirst (firstCopies (k := k) (typeOf I.1)) := by
        unfold IsFirst
        rw [htype]
      have hval : value (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (swapRel N I.1 (firstCopies (typeOf I.1))) = 0 := by
        rw [value_eq_aeval, diagOf_swapRel N htype, map_zero]
      refine ⟨swapRel N I.1 (firstCopies (typeOf I.1)), hval, ?_, ?_, ?_⟩
      · rw [jetForm_not_first s PF.Φ _ hI, derivAt_swapRel, jetRow_self,
          jetRow_of_not_subset _ (fun hs => hne (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : IsFirst I'.1
        · rw [jetForm_first s hΦ _ hval hI', diagOf_swapRel N htype]
          simp [taylorAt]
        · have hc := card_le_of_polarRank_lt PF.rank hI hI' hlt
          rw [jetForm_not_first s PF.Φ _ hI', derivAt_swapRel, jetRow_of_not_subset,
            jetRow_of_not_subset, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ hfirst0)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [swapRel, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right hne, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = firstCopies (typeOf I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : JetIndex m (r * k) => IsFirst I.1)]
    have hoff : ∑ I : {I : JetIndex m (r * k) // ¬IsFirst I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if IsFirst I.1.1 then PF.wt (typeOf I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (firstEquiv hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ PF.total
    rw [← sum_coe_sort (exps r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := le_of_mem_exps hm μ.2
    simp [firstEquiv, isFirst_firstCopies hμ, typeOf_firstCopies hμ, card_firstCopies hμ]

theorem polarise_holds : Polarise := polarise

end AbcNumberFields.DegreeFree
