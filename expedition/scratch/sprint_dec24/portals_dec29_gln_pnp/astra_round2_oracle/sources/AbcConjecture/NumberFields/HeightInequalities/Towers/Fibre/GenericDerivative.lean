import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.PrimitiveElement

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial

namespace GenericDerivative

variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]

def reindex : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl

def toPoly : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F reindex).trans (optionEquivLeft F _)

def baseEval (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))

def combination (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l

theorem optionEquivLeft_pderiv {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]

omit [Fintype ι] in
theorem toPoly_pderiv (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    toPoly (pderiv (.inr none) p) = Polynomial.derivative (toPoly p) := by
  have h := pderiv_rename (R := F) (reindex (ι := ι) (s := s)).injective (.inr none) p
  simp only [toPoly, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact optionEquivLeft_pderiv _

theorem aeval_genericPoint (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (genericPoint x t) p = (toPoly p).eval₂ (baseEval t).toRingHom (combination x) := by
  have hX : ∀ n, aeval (genericPoint x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (toPoly (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (baseEval t).toRingHom (combination x) := by
    rintro (l | _ | i) <;> simp [toPoly, reindex, baseEval, genericPoint, combination]
  induction p using MvPolynomial.induction_on with
  | C a => simp [toPoly, baseEval, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]

omit [Fintype ι] in
theorem baseEval_injective {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (baseEval (F := F) (ι := ι) t) := by
  have h : (baseEval (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [baseEval, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective

theorem exists_irreducible_dvd {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩

theorem totalDegree_aeval_le {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm

theorem totalDegree_pderiv_le {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _

theorem exists_eval_ne_zero [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact hne μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))

theorem eval_aeval_genericPoint (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (genericPoint x t) p) = aeval (linePoint μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [genericPoint, linePoint, mul_comm]

theorem pderiv_aeval_genericPoint (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (genericPoint x t) p) = aeval (genericPoint x t) (pderiv (.inl l) p) +
      C (x l) * aeval (genericPoint x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (genericPoint x t n) =
      aeval (genericPoint x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (genericPoint x t) (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [genericPoint]
      · simp [genericPoint, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [genericPoint, pderiv_X, Pi.single_apply]
    · simp [genericPoint]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring

theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L] [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R} (hp : Irreducible p)
    (hdeg : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) : (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg) (algebraMap B L θ) =
      algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have hirrk := ((hp.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hirrk, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => hdeg (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])

theorem totalDegree_genericPoint_le (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (genericPoint x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [genericPoint]

theorem aeval_pderiv_ne_zero [CharZero F] {x : ι → K} {t : Fin s → K} (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V) (hz : aeval (genericPoint x t) V = 0) :
    aeval (genericPoint x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (toPoly V) :=
    (MulEquiv.irreducible_iff (toPoly (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (toPoly V).eval₂ (baseEval t).toRingHom (combination x) = 0 := by
    rw [← aeval_genericPoint]
    exact hz
  have hdeg : (toPoly V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (toPoly V).coeff 0 = 0 := baseEval_injective ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [aeval_genericPoint, toPoly_pderiv]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F)) (FractionRing (MvPolynomial ι K)) _
    (baseEval_injective ht) hirr hdeg hpz

end GenericDerivative

open GenericDerivative in
theorem genericDerivative : GenericDerivative := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := exists_irreducible_dvd (aeval (genericPoint x t)).toRingHom hW hz
  replace hV : aeval (genericPoint x t) V = 0 := hV
  have hD := aeval_pderiv_ne_zero ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have hcK : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have hvals : ∀ P, aeval (genericPoint x t) (C c * P) = C (algebraMap F K c) * aeval (genericPoint x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (genericPoint x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, hvals]
    exact mul_ne_zero (by simpa using hcK) hD
  have hdeg : (aeval (genericPoint x t) (pderiv (.inr none) (C c * V))).totalDegree ≤ W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have hU0 : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := totalDegree_aeval_le (R := F) (A := K) (genericPoint x t) (totalDegree_genericPoint_le x t)
      (pderiv (.inr none) (C c * V))
    have h2 := totalDegree_pderiv_le (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 hU0]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, hμQ⟩ := exists_eval_ne_zero hQ hdeg
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← eval_aeval_genericPoint, hvals, hV, mul_zero, map_zero]
  · rwa [← eval_aeval_genericPoint]
  · intro l
    have h := pderiv_aeval_genericPoint x t l (C c * V)
    rw [hvals, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, eval_aeval_genericPoint, eval_aeval_genericPoint] at h2
    linear_combination -h2

end AbcNumberFields.Extra.Towers.Fibre
