/- Reading edition
Combines Galois transport of prime determinant matrices with Hecke representatives and
finite place height estimates to establish the stated pole bound.
-/

module
public import P.AdditionalResults.H.HeckeRootValuationsAndOrbitProducts
public import P.AdditionalResults.P.PrimeHeckePolynomialCongruence
public import P.AdditionalResults.C.CompatibleMatricesAndGaussianBounds
public import P.Consequences.L.LatticeAndModularJEqualityPart2
public import P.AdditionalResults.O.OrderSumsBelowLogHeight

@[expose] public section

open ArithmeticResults StatementData UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.G
noncomputable section

variable {τ τ' τ'' : ℍ} {X X' : EntrywiseBound} {p : ℕ}

theorem exists_frame_with_tau (τ : ℍ) : ∃ P : SixthRootPoint, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (latticeDiscriminant τ) (n := 6) (by norm_num)
  ⟨⟨τ, u, h⟩, rfl⟩

theorem jInvariant_eq_c4_cube (P : SixthRootPoint) : modularJ P.τ = P.c₄ ^ 3 := by
  rw [← lattice_j_eq_modular_j, latticeJ, SixthRootPoint.c₄, div_pow, ← pow_mul, P.u_pow_six]

theorem withoutCM_of_affineCompatible (c : WithoutComplexMultiplication2 τ) (h : IsMobiusTransform X τ τ') : WithoutComplexMultiplication2 τ' := by
  intro Y hY
  obtain ⟨k, hk⟩ := c _ (H.affineCompatible_mul (H.affineCompatible_adjugate2 h) (H.affineCompatible_mul hY h))
  have d := h.1.ne'
  have e := congrArg (fun A ↦ X * A * X.adjugate) hk
  simp only [← mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at e
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one] at e
  have f (i j) : X.det * (X.det * Y i j) = k * (X.det * (1 : EntrywiseBound) i j) := congrFun₂ e i j
  have a := f 0 0
  have b := f 1 1
  have a' := f 0 1
  have b' := f 1 0
  simp [d] at a b a' b'
  have : Y 1 1 = Y 0 0 := mul_left_cancel₀ d (mul_left_cancel₀ d (b.trans a.symm))
  refine ⟨Y 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

theorem heckeMatrix_compatible_and_det (hp : p.Prime) (B : Option (Fin p)) (τ : ℍ) :
    IsMobiusTransform (heckeMatrix p B) τ (heckeAction p B τ) ∧ (heckeMatrix p B).det = p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have := τ.im_pos
  cases B with
  | none =>
    refine ⟨⟨by simpa [heckeMatrix] using hp.pos, ?_⟩, by simp [heckeMatrix]⟩
    rw [heckeAction, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [heckeMatrix]
  | some k =>
    refine ⟨⟨by simpa [heckeMatrix] using hp.pos, ?_⟩, by simp [heckeMatrix]⟩
    rw [heckeAction, ofComplex_apply_of_im_pos (by simp; positivity)]
    simp [heckeMatrix]
    field_simp

theorem exists_heckeAction_j_eq (hp : p.Prime) (h : IsMobiusTransform X τ τ') (d : X.det = p) : ∃ B, modularJ (heckeAction p B τ) = modularJ τ' := by
  obtain ⟨γ, x, hx, e⟩ := ModularInvariant.exists_sl2_smul_heckeAct X h.1
  rw [d, Int.toNat_natCast] at hx
  have e1 := e τ
  have n : (X 1 0 * τ + X 1 1 : ℂ) ≠ 0 := fun n ↦ UpperHalfPlane.ne_zero _ (by rw [e1, n, div_zero])
  rw [h.2, mul_div_cancel_left₀ _ n] at e1
  have e2 : modularJ (ModularInvariant.heckeAct x τ) = modularJ τ' := by
    rw [← UpperHalfPlane.ext e1]
    exact (ModularForm.jInvariant_smul _ _).symm
  have := prod_heckeAction_eq_representatives hp (fun t ↦ modularJ t - modularJ τ') τ
  rw [Finset.prod_eq_zero hx (sub_eq_zero.2 e2), Finset.prod_eq_zero_iff] at this
  obtain ⟨B, -, hB⟩ := this
  exact ⟨B, sub_eq_zero.1 hB⟩

theorem j_eq_of_reduce_left_multiple (hp : p.Prime) (h : IsMobiusTransform X τ τ') (d : X.det = p) (h' : IsMobiusTransform X' τ τ'') (d' : X'.det = p)
    {M : ModMatrix p} (e : reduceMod p X' = M * reduceMod p X) : modularJ τ'' = modularJ τ' := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z : reduceMod p (X' * X.adjugate) = 0 := by
    rw [H.reduceMod_mul2, H.reduce_adjugate, e, mul_assoc, mul_adjugate, H.det_reduce, d]
    simp
  have hDvd (i j) : (p : ℤ) ∣ (X' * X.adjugate) i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ z i j)
  choose g hg using hDvd
  have hAdjEq : X' * X.adjugate = (p : ℤ) • Matrix.of g := by
    ext i j
    exact hg i j
  have hDetOne : (Matrix.of g).det = 1 := by
    have := congrArg det hAdjEq
    rw [det_mul, det_adjugate, det_smul, d, d', Fintype.card_fin] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 p0) (by linear_combination -this)
  have c := H.affineCompatible_mul h' (H.affineCompatible_adjugate2 h)
  rw [hAdjEq, H.affineCompatible_smul_iff p0] at c
  rw [H.affineCompatible_target_unique c (H.affineCompatible_sl2_smul ⟨_, hDetOne⟩ τ')]
  exact ModularForm.jInvariant_smul _ _

def HeckeConjugateCompatible (τ : ℍ) (σ : RingAut ℂ) (M : ModMatrix p) : Prop := ∀ X τ', IsMobiusTransform X τ τ' → X.det = p →
  ∃ X' τ'' M', IsMobiusTransform X' τ τ'' ∧ X'.det = p ∧ σ (modularJ τ') = modularJ τ'' ∧ reduceMod p X' * M = M' * reduceMod p X

theorem heckeConjugateCompatible_pow {σ : RingAut ℂ} {M : ModMatrix p} (h : HeckeConjugateCompatible τ σ M) (n : ℕ) : HeckeConjugateCompatible τ (σ ^ n) (M ^ n) := by
  induction n with
  | zero => exact fun X τ' a b ↦ ⟨X, τ', 1, a, b, rfl, by simp⟩
  | succ n ih =>
    intro X τ' a b
    obtain ⟨boundConstant, t1, correction, a1, hScaledLe, c1, d1⟩ := h X τ' a b
    obtain ⟨nextConstant, t2, M2, a2, hTagCapacity, c2, d2⟩ := ih boundConstant t1 a1 hScaledLe
    refine ⟨nextConstant, t2, M2 * correction, a2, hTagCapacity, by rw [pow_succ, ← c2, ← c1]; rfl, ?_⟩
    rw [pow_succ, ← mul_assoc, d2, mul_assoc, d1, mul_assoc]

theorem hAct2 [Fact p.Prime] (hC : GaloisConjugateTorsion) (hI : GaloisTransportOfMatrices) {σ : RingAut ℂ} {P P' : SixthRootPoint} {M : ModMatrix p} (c : WithoutComplexMultiplication2 P.τ)
    (e : P'.τ = P.τ) (r : GaloisTorsionMatrix σ P P' p M) : HeckeConjugateCompatible P.τ σ M := by
  intro X τ' a b
  have p1 := (Fact.out : p.Prime).one_lt
  obtain ⟨Q, rfl⟩ := exists_frame_with_tau τ'
  obtain ⟨⟨Q', hQC4Map, hQAux⟩, q⟩ := hC σ Q
  obtain ⟨M', r', -⟩ := (q Q' (withoutCM_of_affineCompatible c a) hQC4Map hQAux).2 p p1
  have hSigmaEq : σ (modularJ Q.τ) = modularJ Q'.τ := by rw [jInvariant_eq_c4_cube, jInvariant_eq_c4_cube, map_pow, hQC4Map]
  obtain ⟨X', x1, hXSpec16, -, hXConj⟩ := hI σ P Q P' Q' X c a (by rw [jInvariant_eq_c4_cube, jInvariant_eq_c4_cube, map_pow, r.1]) hSigmaEq
  rw [e] at x1
  rcases hXConj p M M' p1 r r' with x | x
  · exact ⟨X', _, M', x1, hXSpec16.trans b, hSigmaEq, x⟩
  · exact ⟨X', _, -M', x1, hXSpec16.trans b, hSigmaEq, by rw [x, neg_mul]⟩

section Field
variable {K : Type} [Field K] [NumberField K]

theorem one_lt_valuation_of_order_neg3 {w : HeightOneSpectrum (𝓞 K)} {j : K} (h : projectiveVanishingOrder w j < 0) : 1 < w.valuation K j := by
  have n : w.valuation K j ≠ 0 := fun n ↦ by simp [projectiveVanishingOrder, n] at h
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [projectiveVanishingOrder] using h

theorem finite_negative_order_places (j : K) : {w : HeightOneSpectrum (𝓞 K) | projectiveVanishingOrder w j < 0}.Finite :=
  (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun _ h ↦ one_lt_valuation_of_order_neg3 h

theorem sum_pole_order_log_le (j : K) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ v ∈ s, ((max (-projectiveVanishingOrder v j) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ K * ht j := by
  have d : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [ht, mul_div_cancel₀ _ d]
  rcases eq_or_ne j 0 with rfl | h
  · simp [projectiveVanishingOrder]
  · exact NumberFieldHeights.sum_pole_orders_le_logHeight h s

theorem pole_mass_le_of_order_alternative (hW : ∀ w : HeightOneSpectrum (𝓞 K), hEvalSingle w ≤ finrank ℚ K) {j j' : K}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), projectiveVanishingOrder w j < 0 → projectiveVanishingOrder w (6 * p : K) = 0 →
      p ≤ -projectiveVanishingOrder w j ∨ p ≤ -projectiveVanishingOrder w j') : p * badReductionHeight p j ≤ finrank ℚ K * (ht j + ht j') := by
  have d : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [mul_add]
  refine le_trans ?_ (add_le_add (sum_pole_order_log_le j (finite_negative_order_places j).toFinset) (sum_pole_order_log_le j' (finite_negative_order_places j).toFinset))
  rw [badReductionHeight, finiteHeightSum, finsum_eq_sum_of_support_subset _ (s := (finite_negative_order_places j).toFinset), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← add_mul, mul_div_right_comm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    split_ifs with c
    · have a : (hEvalSingle w : ℝ) / finrank ℚ K ≤ 1 := (div_le_one d).2 (by exact_mod_cast hW w)
      refine (mul_le_of_le_one_right p.cast_nonneg a).trans ?_
      have : (p : ℤ) ≤ max (-projectiveVanishingOrder w j) 0 + max (-projectiveVanishingOrder w j') 0 := by
        have := h w c.1 c.2
        omega
      exact_mod_cast this
    · have : (0 : ℤ) ≤ max (-projectiveVanishingOrder w j) 0 + max (-projectiveVanishingOrder w j') 0 := by omega
      rw [zero_div, mul_zero]
      exact_mod_cast this
  · intro w hw
    by_contra c
    have c' : ¬projectiveVanishingOrder w j < 0 := by simpa using c
    simp [c'] at hw

theorem valuation_two_eq_one2 {w : HeightOneSpectrum (𝓞 K)} (p0 : p ≠ 0) (h : projectiveVanishingOrder w (6 * p : K) = 0) : w.valuation K 2 = 1 := by
  have n : w.valuation K (6 * p) ≠ 0 := by simp [p0]
  have a : w.valuation K (6 * p) = 1 := by
    rw [← WithZero.exp_log n, neg_eq_zero.1 h, WithZero.exp_zero]
  have b (n : ℕ) : w.valuation K n ≤ 1 := by simpa using w.valuation_le_one (K := K) n
  rw [show (6 * p : K) = (2 : ℕ) * (3 * p : ℕ) by push_cast; ring, map_mul] at a
  exact_mod_cast (b 2).antisymm (a.ge.trans (mul_le_of_le_one_right' (b _)))

end Field

theorem badReductionHeightBound2_holds (hW : FinitePlaceFacts2) (hE : Ext) (hC : GaloisConjugateTorsion) (hI : GaloisTransportOfMatrices) : BadReductionHeightBound2 := by
  intro p hp K _ _ ι τ j hTauSpec hj
  have pp : p.Prime := hp.out
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  obtain ⟨Ψ, d1, d2, hΨ⟩ := modularPolynomialCongruence p pp
  obtain ⟨hWAux, -, -, hWFin⟩ := hW K
  have eqv (w : HeightOneSpectrum (𝓞 K)) : ∃ O : ValuationSubring ℂ,
      (O.valuation.comap ι).IsEquiv (w.valuation K) := by
    obtain ⟨O, h⟩ := hWFin ι w
    exact ⟨O, Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (h x).1⟩
  refine ⟨fun φ s hd ↦ ?_, fun τ' j' X hj' c d ↦ pole_mass_le_of_order_alternative (fun w ↦ (hWAux w).2) fun w a b ↦ ?_⟩
  · refine (pole_mass_le_of_order_alternative (j' := 0) (fun w ↦ (hWAux w).2) fun w a b ↦ Or.inl ?_).trans_eq (by simp [ht])
    obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modularJ τ) := hj ▸ e.one_lt_iff_one_lt.2 (one_lt_valuation_of_order_neg3 a)
    have h2 : O.valuation 2 = 1 := by simpa [map_ofNat] using e.eq_one_iff_eq_one.2 (valuation_two_eq_one2 pp.ne_zero b)
    obtain ⟨⟨B, hB⟩, hPsiAux⟩ := exists_distinct_and_inv_sum_valuation odd pp.one_lt d1 d2 hx h2 (hΨ τ)
    let Γ : Subgroup (RingAut ℂ) :=
      { carrier := {σ | ∀ x, σ (ι x) = ι x}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} h h' x ↦ (congrArg a (h' x)).trans (h x)
        inv_mem' := fun {a} h x ↦ a.symm_apply_eq.2 (h x).symm }
    have act : ∀ σ ∈ Γ, ∃ M : ModMatrix p, HeckeConjugateCompatible τ σ M ∧ M ^ (2 * (p ^ 2 - 1)) = 1 := by
      intro σ hσ
      obtain ⟨P, P', M, c, rfl, e', r, m⟩ := s.fix σ hσ
      exact ⟨M, hAct2 hC hI s.cm e' r, pow_eq_one_of_projective_commute odd r.2.2.1 s.tr hd m⟩
    obtain ⟨F, m, pm, fix, hF⟩ := exists_invariant_valuation_one (O := O) (x := modularJ τ) pp Γ
      (Set.finite_range fun B ↦ modularJ (heckeAction p B τ)) (N := 2 * (p ^ 2 - 1)) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, -⟩ := act σ hσ
        obtain ⟨X', t, -, x1, hXSpec16, hXConj, -⟩ := h _ _ (heckeMatrix_compatible_and_det pp B τ).1 (heckeMatrix_compatible_and_det pp B τ).2
        exact hXConj ▸ exists_heckeAction_j_eq pp x1 hXSpec16) (by
        rintro σ hσ _ ⟨B, rfl⟩
        obtain ⟨M, h, h1⟩ := act σ hσ
        obtain ⟨X', t, M', x1, hXSpec16, hXConj, hSpec⟩ := heckeConjugateCompatible_pow h _ _ _ (heckeMatrix_compatible_and_det pp B τ).1 (heckeMatrix_compatible_and_det pp B τ).2
        rw [h1, mul_one] at hSpec
        exact hXConj.trans (j_eq_of_reduce_left_multiple pp (heckeMatrix_compatible_and_det pp B τ).1 (heckeMatrix_compatible_and_det pp B τ).2 x1 hXSpec16 hSpec)) (by
        intro h
        rcases (Nat.Prime.dvd_mul pp).1 h with h | h
        · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
        · have := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ pp.pos) (dvd_pow_self p two_ne_zero)).1 h
          exact absurd (Nat.le_of_dvd one_pos this) (by omega)) ⟨B, rfl⟩ ⟨none, rfl⟩ hB (by
        rintro _ ⟨B, rfl⟩ _ ⟨B', rfl⟩ n
        exact hPsiAux B B' fun h ↦ n (by rw [h]))
    obtain ⟨f, rfl⟩ := (hE K ι).2 F fix
    have h1 : w.valuation K (f ^ p * j ^ m) = 1 := e.eq_one_iff_eq_one.1 (by simpa [hj] using hF)
    rw [map_mul, map_pow, map_pow] at h1
    have h3 := congrArg WithZero.log h1
    rw [WithZero.log_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1), WithZero.log_pow,
      WithZero.log_pow, WithZero.log_one, nsmul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ m * -projectiveVanishingOrder w j := ⟨-WithZero.log (w.valuation K f), by rw [projectiveVanishingOrder]; linear_combination h3⟩
    exact Int.le_of_dvd (by omega) (((Nat.prime_iff_prime_int.1 pp).dvd_or_dvd h4).resolve_left
      (by exact_mod_cast pm))
  · obtain ⟨O, e⟩ := eqv w
    have hx : 1 < O.valuation (modularJ τ) := hj ▸ e.one_lt_iff_one_lt.2 (one_lt_valuation_of_order_neg3 a)
    obtain ⟨B, hB⟩ := exists_heckeAction_j_eq pp c d
    have p0 : (0 : ℤ) < p := by omega
    rcases root_valuation_dichotomy d1 d2 hx ((hΨ τ (modularJ τ')).symm.trans
      (Finset.prod_eq_zero (Finset.mem_univ B) (sub_eq_zero.2 hB.symm))) with h | h
    · have h1 : w.valuation K j' = w.valuation K (j ^ p) := e.eq_iff.1 (by simpa [hj, hj'] using h)
      have h3 : projectiveVanishingOrder w j' = p * projectiveVanishingOrder w j := by simp [projectiveVanishingOrder, h1]
      exact Or.inr (by nlinarith)
    · have h1 : w.valuation K (j' ^ p) = w.valuation K j := e.eq_iff.1 (by simpa [hj, hj'] using small h)
      have h3 : projectiveVanishingOrder w j = p * projectiveVanishingOrder w j' := by simp [projectiveVanishingOrder, ← h1]
      exact Or.inl (Int.le_of_dvd (by omega) ⟨-projectiveVanishingOrder w j', by rw [h3, mul_neg]⟩)

end
end LargeGaloisImages.G
