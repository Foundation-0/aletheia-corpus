/- Reading edition
Shows a prime homogeneous plane cubic cannot be fixed by a self-map of degree at least
two, combining prime pullback, linear-form primality, saturation, Jacobian and polar
trilinear-form reductions.
-/

import P.AdditionalResults.I.InvariantCurvesOfPlaneEndomorphisms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.Construction17
open MvPolynomial ArithmeticBackground
open SupplementaryConditions.L (Invariant2 IsPeriodicCurve ratio_scalar_descends directionalDeriv noCommonZero)
section
variable (κ : Type) [Field κ]
def primePullbackPrime : Prop := ∀ N (f : ArithmeticBackground.HomogeneousSelfMap κ N) (p : ArithmeticCompatibleForms κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def LinearGeometryAxioms : Prop := (∀ A B : ArithmeticCompatibleForms κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (ratio_scalar_descends n) ∧ ∀ A : ArithmeticCompatibleForms κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (ratio_scalar_descends n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → ratio_scalar_descends n ∣ A
def saturationByCoprimeForm : Prop := ∀ (A B D u : ArithmeticCompatibleForms κ 2) (n : ℕ), CoordDual A → CoordDual B → CoordDual D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → noCommonZero A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def SaturationReduction : Prop := LinearGeometryAxioms κ → saturationByCoprimeForm κ
def SelfMapDivisorAxioms : Prop := ∀ N (f : ArithmeticBackground.HomogeneousSelfMap κ N), 2 ≤ f.d → (∀ q, Prime q → Invariant2 f q → q ^ (f.d - 1) ∣ f.base_scale_input) ∧
  (∀ q l n, Invariant2 (f.pow l) q → Invariant2 (f.pow (l * n)) q) ∧
  ∀ s : Finset (ArithmeticCompatibleForms κ N), (∀ q ∈ s, IsPeriodicCurve f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def pullbackImpliesFactorBounds : Prop := primePullbackPrime κ → SelfMapDivisorAxioms κ
def polynomialClosureProperties : Prop := ∀ q : ArithmeticCompatibleForms κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ ratio_scalar_descends n ∣ directionalDeriv v q ∧
  noCommonZero (ratio_scalar_descends n) (directionalDeriv w q) q
def cubicTangentReduction : Prop := LinearGeometryAxioms κ → polynomialClosureProperties κ
def noInvariantCubic : Prop := ∀ (f : ArithmeticBackground.HomogeneousSelfMap κ 2) (q : ArithmeticCompatibleForms κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ Invariant2 f q
def cubicExclusionReduction : Prop := primePullbackPrime κ → LinearGeometryAxioms κ → saturationByCoprimeForm κ → SelfMapDivisorAxioms κ → polynomialClosureProperties κ → noInvariantCubic κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem exists_prime_contraction_of_integral {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with hPEq
  set Q : Ideal R := P.under R with hQDef
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have hQNeBot : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, hqMem, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ hQNeBot
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hqMem
  obtain ⟨P', hPLe, hP', hPLies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have hSpanUnder : Ideal.span {q} = P'.under R := hPLies.over
  have hPrimeNeBot : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := hSpanUnder ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, hrMem, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' hPrimeNeBot
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (hPLe hrMem)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have hpMem5 : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c hrMem
  have hPEq2 : P' = P := le_antisymm hPLe ((Ideal.span_singleton_le_iff_mem _).2 hpMem5)
  have hQSpan : Q = Ideal.span {q} := by rw [hSpanUnder, hPEq2]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← hQSpan]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem wittAdditionPullback : primePullbackPrime κ := by
  intro N f p hp
  exact exists_prime_contraction_of_integral f.pull.toRingHom f.pull_injective f.pull_is_integral p hp
theorem mem_radical_of_vanishing {N : ℕ} (I : Ideal (ArithmeticCompatibleForms κ N)) (q : ArithmeticCompatibleForms κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem isRelPrime_of_trivial_common_zero (A B : ArithmeticCompatibleForms κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : ArithmeticCompatibleForms κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine mem_radical_of_vanishing (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : ArithmeticCompatibleForms κ 1) ^ m0) ((X 1 : ArithmeticCompatibleForms κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem exists_nonzero_root_of_eval_zero (B : ArithmeticCompatibleForms κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra hNonzero
  have hr := isRelPrime_of_trivial_common_zero B B (fun y hy _ => by
    by_contra hy0
    exact hNonzero ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem prime_linear_form {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (ratio_scalar_descends n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : ArithmeticCompatibleForms κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : ratio_scalar_descends n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : ArithmeticCompatibleForms κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [ratio_scalar_descends, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : ArithmeticCompatibleForms κ N →ₐ[κ] ArithmeticCompatibleForms κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : ArithmeticCompatibleForms κ N →ₐ[κ] ArithmeticCompatibleForms κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have hPsiFix : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hPhiFix : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : ArithmeticCompatibleForms κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (ArithmeticCompatibleForms κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, hPsiFix, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (ArithmeticCompatibleForms κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, hPhiFix, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : ArithmeticCompatibleForms κ N ≃ₐ[κ] ArithmeticCompatibleForms κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = ratio_scalar_descends n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : ArithmeticCompatibleForms κ N ≃* ArithmeticCompatibleForms κ N)).mpr X_prime

theorem linearGeometryAxioms_holds : LinearGeometryAxioms κ := by
  refine ⟨isRelPrime_of_trivial_common_zero, fun n hn => ⟨prime_linear_form n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro hPullNeZero
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : ArithmeticCompatibleForms κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → ArithmeticCompatibleForms κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (ratio_scalar_descends n) = 0 := by
      intro z
      simp only [ratio_scalar_descends, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have hEvalZero : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, hzRoot⟩ := exists_nonzero_root_of_eval_zero (bind₁ g A) (by
      rw [hb, hg, hEvalZero]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, hPullNeZero])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, hzRoot]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := prime_linear_form _ hn
    have hI : (Ideal.span {ratio_scalar_descends (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {ratio_scalar_descends (crossProduct p s)}).radical := by
      refine mem_radical_of_vanishing _ A (fun y hy => ?_)
      have hy0 : eval y (ratio_scalar_descends (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [ratio_scalar_descends, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem pow_mem_span_of_no_common_zero (A B D : ArithmeticCompatibleForms κ 2) (h : noCommonZero A B D) (p : ArithmeticCompatibleForms κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : ArithmeticCompatibleForms κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem eval_zero_of_homogeneous_pos_degree {σ : Type} (A : MvPolynomial σ κ) (hA : CoordDual A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem finite_normalized_common_zeros (A B D : ArithmeticCompatibleForms κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : noCommonZero A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : ArithmeticBackground.HomogeneousSelfMap κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      hSolutions := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, hpMonic, hp⟩ := f.pull_is_integral (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (hpMonic.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ArithmeticBackground.HomogeneousSelfMap.pull]
      · intro j
        fin_cases j <;>
          simp [ArithmeticBackground.HomogeneousSelfMap.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q hqNeZero7 hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (hqNeZero7 i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem restrict_then_lift_eq_self (c0 c1 : κ) (q : ArithmeticCompatibleForms κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) (bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) ((![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem linear_form_dvd_sub_restrict (c0 c1 : κ) (x : ArithmeticCompatibleForms κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem eval_restrict_to_plane (c0 c1 : κ) (A : ArithmeticCompatibleForms κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : ArithmeticCompatibleForms κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : ArithmeticCompatibleForms κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem mem_span_of_linear_mul_mem (hL : LinearGeometryAxioms κ) (A B : ArithmeticCompatibleForms κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : ArithmeticCompatibleForms κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have hRel := restrict_then_lift_eq_self c0 c1
  have hcong := linear_form_dvd_sub_restrict c0 c1
  have hBind := eval_restrict_to_plane c0 c1
  have hBindZero : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have hFormNeZero4 : (X 2 + C c0 * X 0 + C c1 * X 1 : ArithmeticCompatibleForms κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → ArithmeticCompatibleForms κ 1)) = ρ at hRel hcong hBind hBindZero
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → ArithmeticCompatibleForms κ 2)) = σ at hRel hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : ArithmeticCompatibleForms κ 2) = l at hcong hBindZero hFormNeZero4 hu
  have hDvdOfZero : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA hyCond
    rw [hBind] at hyA hyCond
    have := h _ hyA hyCond (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, hBindZero, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, hRel, hγ']
    ring
  obtain ⟨kerWitness, hBeta⟩ := hDvdOfZero _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * kerWitness * B := by linear_combination hαβ - B * hBeta
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, hBindZero]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [hBind]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨kerWitnessA, hα1⟩ := hDvdOfZero _ hα
  have hLinearComb : l * u = l * (kerWitnessA * A + kerWitness * B) := by
    linear_combination (-1 : ArithmeticCompatibleForms κ 2) * hαβ + A * hα1 + B * hBeta
  rw [mul_left_cancel₀ hFormNeZero4 hLinearComb]
  exact Ideal.mem_span_pair.2 ⟨kerWitnessA, kerWitness, rfl⟩

theorem exists_plane_avoiding_finite (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem saturation_reduction : SaturationReduction κ := by
  unfold SaturationReduction saturationByCoprimeForm
  intro hL A B D u n hA hB hD hDHomog hCop hSpan hN hu
  have core : ∀ v : ArithmeticCompatibleForms κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v hWitness
    have hS := finite_normalized_common_zeros A B D hA.2 hB.2 hD.2 hDHomog hCop hSpan hN
    obtain ⟨c0, c1, hc⟩ := exists_plane_avoiding_finite _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, eval_zero_of_homogeneous_pos_degree D hD hSpan] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA hyCond hyZero
      by_contra hy0
      have hEvalDNe : eval y D ≠ 0 := fun h' => hy0 (hN y hyA hyCond h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ hSpan
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, aeval_smul_of_homogeneous2 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, aeval_smul_of_homogeneous2 hB.2 z y,
            show aeval y B = eval y B from rfl, hyCond, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, aeval_smul_of_homogeneous2 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ hEvalDNe]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * hyZero
    obtain ⟨m, hm⟩ := pow_mem_span_of_no_common_zero A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ hWitness)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : ArithmeticCompatibleForms κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply mem_span_of_linear_mul_mem hL A B c0 c1 (eval_zero_of_homogeneous_pos_degree B hB hCop) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem pow_dvd_jacobian_of_fixed (hcop : primePullbackPrime κ) {N : ℕ} (g : ArithmeticBackground.HomogeneousSelfMap κ N) (q : ArithmeticCompatibleForms κ N) (hq : Prime q) (h : Invariant2 g q) :
    q ^ (g.d - 1) ∣ g.base_scale_input := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', hNotDvd⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (hNotDvd q).1 h1
  obtain ⟨i0, hNotDvdPull⟩ := exists_pderiv_not_dvd_of_squarefree hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => hNotDvdPull ((hNotDvd _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (ArithmeticCompatibleForms κ N) := Matrix.of fun i j => pderiv j (g.F i) with hIndexJ
  set w : Fin (N + 1) → ArithmeticCompatibleForms κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : ArithmeticCompatibleForms κ N) * pderiv j q)) := by
    intro j
    have h5 := g.pderiv_pull_aux q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, hIndexJ, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hAdjMul : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have hCoord := congrFun hAdjMul i0
    rw [Pi.smul_apply, smul_eq_mul] at hCoord
    have hVecMulCoord : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [hCoord, hVecMulCoord]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, hIndexJ] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem fixed_pow_mul_of_fixed {N : ℕ} (f : ArithmeticBackground.HomogeneousSelfMap κ N) (q : ArithmeticCompatibleForms κ N) (l n : ℕ) (h : Invariant2 (f.pow l) q) :
    Invariant2 (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, HomogeneousSelfMap.pow_zero_pull, HomogeneousSelfMap.pow_degree, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, HomogeneousSelfMap.pow_add2, HomogeneousSelfMap.comp_pull, hc, map_mul, map_pow, hc', HomogeneousSelfMap.comp_degree, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem pullback_divisor_axioms : pullbackImpliesFactorBounds κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => pow_dvd_jacobian_of_fixed hcop f q hq h, fun q l n h => fixed_pow_mul_of_fixed f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : ArithmeticCompatibleForms κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ Invariant2 (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ Invariant2 (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, Invariant2 (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact fixed_pow_mul_of_fixed f q _ m (hlq q hq).2
  have hProdPos : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix hProdPos
  have hgd : 2 ≤ (f.pow L).d := by
    rw [HomogeneousSelfMap.pow_degree]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.base_scale_input := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' hNonzero => ?_)
      fun q hq => pow_dvd_jacobian_of_fixed hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun hDvd =>
      hNonzero (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 hDvd))
    exact hr.pow
  have hPowHomog : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have hProdHomogeneous := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) hPowHomog
  have hNonzero : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := hProdHomogeneous.totalDegree hNonzero
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.jacobian_det_ne_zero2
  have h3 := g.jacobian_det_is_homogeneous.totalDegree g.jacobian_det_ne_zero2
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def cubicPolarForm (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem pderiv_comm7 (i j : Fin 3) (p : ArithmeticCompatibleForms κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem euler_homogeneous_identity (φ : ArithmeticCompatibleForms κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem eval_eq_eval_zero_of_degree_zero (φ : ArithmeticCompatibleForms κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem exists_polar_tensor_of_cubic (q : ArithmeticCompatibleForms κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = cubicPolarForm t y y y / 6) ∧
      ∀ v y, eval y (directionalDeriv v q) = cubicPolarForm t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have hSymm12 : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, pderiv_comm7 i j q]
  have hSymm23 : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, pderiv_comm7 j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := euler_homogeneous_identity _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_eq_eval_zero_of_degree_zero _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := euler_homogeneous_identity _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have hEvalCubic : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := euler_homogeneous_identity _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have hT010 : t 0 1 0 = t 0 0 1 := (hSymm23 0 1 0)
  have hSwapLastZeroTwoZero : t 0 2 0 = t 0 0 2 := (hSymm23 0 2 0)
  have hSwapLastZeroTwoOne : t 0 2 1 = t 0 1 2 := (hSymm23 0 2 1)
  have hT100 : t 1 0 0 = t 0 0 1 := ((hSymm12 1 0 0).trans (hSymm23 0 1 0))
  have hSwapFirstOneZeroOne : t 1 0 1 = t 0 1 1 := (hSymm12 1 0 1)
  have hSwapFirstOneZeroTwo : t 1 0 2 = t 0 1 2 := (hSymm12 1 0 2)
  have hT110 : t 1 1 0 = t 0 1 1 := ((hSymm23 1 1 0).trans (hSymm12 1 0 1))
  have hT120 : t 1 2 0 = t 0 1 2 := ((hSymm23 1 2 0).trans (hSymm12 1 0 2))
  have hSwapLastOneTwoOne : t 1 2 1 = t 1 1 2 := (hSymm23 1 2 1)
  have hT200 : t 2 0 0 = t 0 0 2 := ((hSymm12 2 0 0).trans (hSymm23 0 2 0))
  have hPermTwoZeroOne : t 2 0 1 = t 0 1 2 := ((hSymm12 2 0 1).trans (hSymm23 0 2 1))
  have hSwapFirstTwoZeroTwo : t 2 0 2 = t 0 2 2 := (hSymm12 2 0 2)
  have hT210 : t 2 1 0 = t 0 1 2 := (((hSymm12 2 1 0).trans (hSymm23 1 2 0)).trans (hSymm12 1 0 2))
  have hPermTwoOneOne : t 2 1 1 = t 1 1 2 := ((hSymm12 2 1 1).trans (hSymm23 1 2 1))
  have hSwapFirstTwoOneTwo : t 2 1 2 = t 1 2 2 := (hSymm12 2 1 2)
  have hPermTwoTwoZero : t 2 2 0 = t 0 2 2 := ((hSymm23 2 2 0).trans (hSymm12 2 0 2))
  have hPermTwoTwoOne : t 2 2 1 = t 1 2 2 := ((hSymm23 2 2 1).trans (hSymm12 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [hEvalCubic]
    simp only [Fin.sum_univ_three, hT010, hSwapLastZeroTwoZero, hSwapLastZeroTwoOne, hT100, hSwapFirstOneZeroOne, hSwapFirstOneZeroTwo, hT110, hT120, hSwapLastOneTwoOne, hT200, hPermTwoZeroOne, hSwapFirstTwoZeroTwo, hT210, hPermTwoOneOne, hSwapFirstTwoOneTwo, hPermTwoTwoZero, hPermTwoTwoOne]
    unfold cubicPolarForm; ring
  · have : eval y (directionalDeriv v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [directionalDeriv, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, hT010, hSwapLastZeroTwoZero, hSwapLastZeroTwoOne, hT100, hSwapFirstOneZeroOne, hSwapFirstOneZeroTwo, hT110, hT120, hSwapLastOneTwoOne, hT200, hPermTwoZeroOne, hSwapFirstTwoZeroTwo, hT210, hPermTwoOneOne, hSwapFirstTwoOneTwo, hPermTwoTwoZero, hPermTwoTwoOne]
    unfold cubicPolarForm; ring

theorem div_solve_linear_combination (n S R yi aCoord bi : κ) (h : n ≠ 0) (e : yi * n = S * aCoord + R * bi) :
    yi = S / n * aCoord + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem exists_comb_of_cross_dot_zero (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have hNonzero : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases hNonzero with h | h | h
  · have h0 := div_solve_linear_combination (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := div_solve_linear_combination (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := div_solve_linear_combination (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := div_solve_linear_combination (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := div_solve_linear_combination (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := div_solve_linear_combination (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := div_solve_linear_combination (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := div_solve_linear_combination (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := div_solve_linear_combination (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem polar_smul_first_two (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    cubicPolarForm t (c • y) (c • y) z = c ^ 2 * cubicPolarForm t y y z := by
  unfold cubicPolarForm; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem polar_smul_last (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    cubicPolarForm t y y (c • z) = c * cubicPolarForm t y y z := by
  unfold cubicPolarForm; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem polar_expand_last_basis (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    cubicPolarForm t y y u = u 0 * cubicPolarForm t y y ![1, 0, 0] + u 1 * cubicPolarForm t y y ![0, 1, 0]
      + u 2 * cubicPolarForm t y y ![0, 0, 1] := by
  simp [cubicPolarForm]; ring

theorem polar_eval_conic_point (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    cubicPolarForm t y y ![1, x, x ^ 2] = cubicPolarForm t y y ![1, 0, 0] + cubicPolarForm t y y ![0, 1, 0] * x
      + cubicPolarForm t y y ![0, 0, 1] * x ^ 2 := by
  simp [cubicPolarForm]; ring

theorem polar_cubic_binomial_expand (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * cubicPolarForm t a a a + s ^ 2 * r * (3 * cubicPolarForm t a a b)
        + s * r ^ 2 * (3 * cubicPolarForm t a b b) + r ^ 3 * cubicPolarForm t b b b := by
  unfold cubicPolarForm; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def restrictedCubicPoly (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (cubicPolarForm t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * cubicPolarForm t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * cubicPolarForm t a b b) * Polynomial.X + Polynomial.C (cubicPolarForm t b b b)

noncomputable def quadraticPolarPoly (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (cubicPolarForm t y y ![1, 0, 0]) + Polynomial.C (cubicPolarForm t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (cubicPolarForm t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem eval_restrictedCubicPoly (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (restrictedCubicPoly t a b) =
      cubicPolarForm t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [polar_cubic_binomial_expand]
  simp only [restrictedCubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem eval_quadraticPolarPoly (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (quadraticPolarPoly t y) = cubicPolarForm t y y ![1, x, x ^ 2] := by
  rw [polar_eval_conic_point]
  simp only [quadraticPolarPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem quadraticPolarPoly_ne_zero (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : cubicPolarForm t y y u ≠ 0) : quadraticPolarPoly t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := eval_quadraticPolarPoly t y 0
  have e1 := eval_quadraticPolarPoly t y 1
  have e2 := eval_quadraticPolarPoly t y (-1)
  rw [h0, Polynomial.eval_zero, polar_eval_conic_point] at e0 e1 e2
  rw [polar_expand_last_basis]
  have hPolarE0 : cubicPolarForm t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have hPolarE1 : cubicPolarForm t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : cubicPolarForm t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [hPolarE0, hPolarE1, h2']; ring

theorem exists_vector_separating_line_zeros (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hExistsNonzero3 : ∃ s r : κ, cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (aeval_smul_of_isHomogeneous25 : ∀ s r : κ, s • a + r • b ≠ 0 →
      cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, cubicPolarForm t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      cubicPolarForm t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : restrictedCubicPoly t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := hExistsNonzero3
    apply hsr
    have e0 := eval_restrictedCubicPoly t a b 0
    have e1 := eval_restrictedCubicPoly t a b 1
    have e2 := eval_restrictedCubicPoly t a b (-1)
    have hLinearComb := eval_restrictedCubicPoly t a b 2
    rw [h0, Polynomial.eval_zero, polar_cubic_binomial_expand] at e0 e1 e2 hLinearComb
    have hc0 : cubicPolarForm t b b b = 0 := by linear_combination -e0
    have hPolar3 : 3 * cubicPolarForm t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : cubicPolarForm t a a a = 0 := by
      linear_combination (-1/6 : κ) * hLinearComb + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * cubicPolarForm t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [polar_cubic_binomial_expand]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * hPolar3 + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let lineDir : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((restrictedCubicPoly t a b).roots.toFinset.biUnion
      fun σ => (quadraticPolarPoly t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (quadraticPolarPoly t lineDir).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • lineDir := by ext i; simp [lineDir]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have hScalarNeZero2 : lineDir ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [polar_smul_first_two, polar_smul_last] at hF
    rw [polar_smul_first_two] at hT
    have hCubicZero2 : cubicPolarForm t lineDir lineDir lineDir = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have hMixedZero : cubicPolarForm t lineDir lineDir ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := aeval_smul_of_isHomogeneous25 1 0 hScalarNeZero2 hCubicZero2
    have hg := quadraticPolarPoly_ne_zero t lineDir u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, eval_quadraticPolarPoly]
    exact hMixedZero
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have hCombinationNeZero : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [polar_smul_first_two, polar_smul_last] at hF
    rw [polar_smul_first_two] at hT
    have hCubicZero2 : cubicPolarForm t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have hMixedZero : cubicPolarForm t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := aeval_smul_of_isHomogeneous25 σ 1 hCombinationNeZero hCubicZero2
    have hg := quadraticPolarPoly_ne_zero t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, eval_restrictedCubicPoly]
      exact hCubicZero2
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, eval_quadraticPolarPoly]
      exact hMixedZero

noncomputable def cubicPolarFormRing (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem map_cubicPolarFormRing (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (cubicPolarFormRing R t a b c) = cubicPolarFormRing S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold cubicPolarFormRing
  simp only [map_add, map_mul]

theorem polar_linear_first_sum (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, cubicPolarForm t (fun i => if i = j then 1 else 0) x y * v j = cubicPolarForm t v x y := by
  simp only [cubicPolarForm, Fin.sum_univ_three]
  simp
  ring

noncomputable def polarMinorMatrix (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => cubicPolarFormRing _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => cubicPolarFormRing _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => cubicPolarFormRing _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem eval_polarMinorMatrix (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (polarMinorMatrix t b) = Matrix.of ![
      fun j => cubicPolarForm t (fun i => if i = j then 1 else 0) a a,
      fun j => cubicPolarForm t (fun i => if i = j then 1 else 0) a b,
      fun j => cubicPolarForm t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [polarMinorMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      map_cubicPolarFormRing, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem exists_polar_vanishing_on_line (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : ArithmeticCompatibleForms κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, cubicPolarForm t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have hbNe : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (polarMinorMatrix t b).det = 0 := by
    rw [RingHom.map_det, eval_polarMinorMatrix]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [cubicPolarForm]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b hbNe
  rw [RingHom.map_det, eval_polarMinorMatrix] at hA
  obtain ⟨v, hvNe, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : cubicPolarForm t v a a = 0 := by
    have := congrFun hWitness 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [polar_linear_first_sum] at this
  have h2 : cubicPolarForm t v a b = 0 := by
    have := congrFun hWitness 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [polar_linear_first_sum] at this
  have h3 : cubicPolarForm t v b b = 0 := by
    have := congrFun hWitness 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [polar_linear_first_sum] at this
  have ha0_2 : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, hvNe, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using ha0_2
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold cubicPolarForm at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem polar_swap_first_two (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    cubicPolarForm t a b c = cubicPolarForm t b a c := by
  unfold cubicPolarForm; ring

theorem polar_swap_last_two (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    cubicPolarForm t a b c = cubicPolarForm t a c b := by
  unfold cubicPolarForm; ring

theorem polar_cubic_expand_symm (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    cubicPolarForm t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * cubicPolarForm t x x x + 3 * s ^ 2 * r * cubicPolarForm t x x y
        + 3 * s * r ^ 2 * cubicPolarForm t y y x + r ^ 3 * cubicPolarForm t y y y := by
  unfold cubicPolarForm; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem cross_eq_zero_of_two_singular (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hExistsNonzero3 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, cubicPolarForm t p p u = 0) (hy : ∀ u, cubicPolarForm t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, hNonzero⟩ := hExistsNonzero3 y p h
  apply hNonzero
  rw [polar_cubic_expand_symm, hy, hy, hp, hp]
  ring

noncomputable def cubicPolarFormPoly (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem eval_cubicPolarFormPoly (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (cubicPolarFormPoly t a b c) =
      cubicPolarForm t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold cubicPolarFormPoly cubicPolarForm
  simp only [map_add, map_mul, eval_C]

theorem exists_zero_on_plane_of_polar (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : ArithmeticCompatibleForms κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (useVars : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if useVars then cubicPolarForm t y y y else cubicPolarForm t c y y) = 0 := by
  have hA := hz (cubicPolarFormPoly t (if useVars then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [eval_cubicPolarFormPoly] at hy
    cases useVars <;> simpa using hy
  · rw [eval_cubicPolarFormPoly]
    unfold cubicPolarForm
    cases useVars <;> simp

noncomputable def basisCombination (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem polar_basisCombination (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    cubicPolarForm t (basisCombination e1 e2 p x) (basisCombination e1 e2 p y)
      (basisCombination e1 e2 p z) =
    cubicPolarForm (fun i j k => cubicPolarForm t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold cubicPolarForm basisCombination
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem basisCombination_linear (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    basisCombination e1 e2 p (s • x + r • y) =
      s • basisCombination e1 e2 p x + r • basisCombination e1 e2 p y := by
  unfold basisCombination
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem basisCombination_surjective (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = basisCombination e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold basisCombination
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem eq_zero_of_basisCombination_eq_zero (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : basisCombination e1 e2 p x = 0) : x = 0 := by
  have h0 : basisCombination e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold basisCombination; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : basisCombination e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold basisCombination; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : basisCombination e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold basisCombination; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem cross_eq_zero_of_basisCombination (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (basisCombination e1 e2 p x) (basisCombination e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (basisCombination e1 e2 p x)
      (basisCombination e1 e2 p y) ⬝ᵥ basisCombination e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold basisCombination; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have hCrossOrth : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := hCrossOrth (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem polar_vanishes_on_line_of_equations (t : Fin 3 → Fin 3 → Fin 3 → κ) (hFirstMixedZero : t 0 0 2 = 0) (hSecondMixedZero : t 0 2 2 = 0)
    (htAux : t 1 2 2 = 0) (hTriple : t 2 2 2 = 0) (α β γ lam mu : κ)
    (hEqFirst4 : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (hEqThird2 : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    cubicPolarForm t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold cubicPolarForm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hFirstMixedZero, hSecondMixedZero, htAux, hTriple]
  linear_combination s ^ 2 * hEqFirst4 + 2 * s * r * E2 + r ^ 2 * hEqThird2

theorem exists_line_solution_of_coeffs (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with hBDef
    set C := t 1 1 2 with hCEq
    set α : κ := (1 - C) / (2 * B) with hα
    have hLinEq : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with hLamBound
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with hR5
    set nuCoeff : κ := -(α * t 0 1 1 + t 1 1 1) with hCube
    set mu : κ := nuCoeff - C * r2 / B with hmAux
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [hLamBound]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + hR5
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = nuCoeff := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination hLinEq, hmAux]; field_simp; ring
      linear_combination this + hCube

theorem polar_cubic_cone_reduction (t : Fin 3 → Fin 3 → Fin 3 → κ) (hFirstMixedZero : t 0 0 2 = 0) (hSecondMixedZero : t 0 2 2 = 0)
    (htAux : t 1 2 2 = 0) (hTriple : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    cubicPolarForm t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * cubicPolarForm t x x x := by
  unfold cubicPolarForm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hFirstMixedZero, hSecondMixedZero, htAux, hTriple, hB, hC]
  ring
theorem exists_line_avoiding_singular_point (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : ArithmeticCompatibleForms κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (hExistsNonzero3 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, cubicPolarForm t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, cubicPolarForm t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have hSingleNe : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, hE1Mem, hne1, hQ⟩ := exists_zero_on_plane_of_polar t hz p (Pi.single j 1) hSingleNe false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have hCrossNe : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact hE1Mem ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact hCrossNe (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with hESq
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have hCrossAnti : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [hCrossAnti, hESq, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => cubicPolarForm t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have hPolarParam : ∀ x y z, cubicPolarForm t (basisCombination e1 e2 p x) (basisCombination e1 e2 p y)
      (basisCombination e1 e2 p z) = cubicPolarForm t' x y z :=
    fun x y z => polar_basisCombination t e1 e2 p x y z
  have hFirstMixedZero : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [polar_swap_last_two, polar_swap_first_two, polar_swap_last_two]; exact hQ
  have hSecondMixedZero : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [polar_swap_first_two, polar_swap_last_two]; exact hp e1
  have htAux : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [polar_swap_first_two, polar_swap_last_two]; exact hp e2
  have hTriple : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have hCrossImp : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, cubicPolarForm t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := hExistsNonzero3 (basisCombination e1 e2 p x) (basisCombination e1 e2 p y)
      (fun h => hxy (cross_eq_zero_of_basisCombination e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← hPolarParam, basisCombination_linear]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := hCrossImp _ _ hc
    apply hsr
    unfold cubicPolarForm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hFirstMixedZero, hSecondMixedZero, htAux, hTriple, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, huMem, huSpec⟩ := exists_zero_on_plane_of_polar t hz p (Pi.single j 1) hSingleNe true
    simp only [ite_true] at huSpec
    obtain ⟨x, rfl⟩ := basisCombination_surjective e1 e2 p hD u
    rw [hPolarParam] at huSpec
    have hxNe : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : basisCombination e1 e2 p x = x 2 • p := by
        unfold basisCombination; rw [hx.1, hx.2]; simp
      rw [hu] at huMem ⊢
      rw [dotProduct_smul, smul_eq_mul] at huMem
      rw [(mul_eq_zero.mp huMem).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases hxNe with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := hCrossImp _ _ hc
    apply hsr
    rw [polar_cubic_cone_reduction t' hFirstMixedZero hSecondMixedZero htAux hTriple hB hC x s r, huSpec, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, hEqFirst4, E2, hEqThird2⟩ := exists_line_solution_of_coeffs t' hd hBC
  have hp3 : p = basisCombination e1 e2 p ![0, 0, 1] := by
    unfold basisCombination; simp
  refine ⟨basisCombination e1 e2 p ![α, β, γ], basisCombination e1 e2 p ![1, 0, lam],
    basisCombination e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := eq_zero_of_basisCombination_eq_zero e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (cross_eq_zero_of_basisCombination e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← basisCombination_linear, hPolarParam]
    exact polar_vanishes_on_line_of_equations t' hFirstMixedZero hSecondMixedZero htAux hTriple α β γ lam mu hEqFirst4 E2 hEqThird2 s r
  · intro s r hNonzero h
    apply hNonzero
    rw [← basisCombination_linear] at h ⊢
    have h' : crossProduct (basisCombination e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (basisCombination e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := cross_eq_zero_of_basisCombination e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, basisCombination]

theorem eval_linearForm_eq_dot (n y : Fin 3 → κ) : eval y (ratio_scalar_descends n) = n ⬝ᵥ y := by
  simp [ratio_scalar_descends, dotProduct, map_sum]

theorem polar_cycle (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    cubicPolarForm t a b c = cubicPolarForm t c a b := by
  unfold cubicPolarForm; ring

theorem linearForm_isHomogeneous_one2 (n : Fin 3 → κ) : (ratio_scalar_descends n).IsHomogeneous 1 := by
  unfold ratio_scalar_descends
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem cubic_nonzero_on_plane (hL : LinearGeometryAxioms κ) (q : ArithmeticCompatibleForms κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have log_house_one_div_le : ratio_scalar_descends (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have hPrime : Prime (ratio_scalar_descends (crossProduct a b)) := (hL.2 _ hab).1
  have hAssoc := hPrime.associated_of_dvd hq log_house_one_div_le
  obtain ⟨r, hr⟩ := hAssoc.symm.dvd
  have hFormNeZero4 : ratio_scalar_descends (crossProduct a b) ≠ 0 := hPrime.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact hFormNeZero4 hr
  have h1 : (ratio_scalar_descends (crossProduct a b)).totalDegree = 1 := (linearForm_isHomogeneous_one2 _).totalDegree hFormNeZero4
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem cubic_tangent_reduction : cubicTangentReduction κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := exists_polar_tensor_of_cubic q hhom
  have hz : ∀ A : ArithmeticCompatibleForms κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [eval_linearForm_eq_dot] at hy1, hy2⟩
  have hExistsNonzero3 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := cubic_nonzero_on_plane hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, cubicPolarForm t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        cubicPolarForm t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, cubicPolarForm t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, cubicPolarForm t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, hWitness, hab, hva, hDvdSpec⟩ := exists_line_avoiding_singular_point t hz hExistsNonzero3 p hp0 hp
      refine ⟨v, a, b, hWitness, hab, hva, fun s r hNonzero _ => ?_⟩
      by_contra h
      push Not at h
      exact hDvdSpec s r hNonzero (cross_eq_zero_of_two_singular t hExistsNonzero3 p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, hWitness, hab, hva⟩ := exists_polar_vanishing_on_line t hz
      exact ⟨v, a, b, hWitness, hab, hva, fun s r hNonzero _ => hs _ hNonzero⟩
  obtain ⟨v, a, b, hWitness, hab, hva, aeval_smul_of_isHomogeneous25⟩ := key
  obtain ⟨w, hw⟩ := exists_vector_separating_line_zeros t a b hab (hExistsNonzero3 a b hab) aeval_smul_of_isHomogeneous25
  refine ⟨v, w, crossProduct a b, hWitness, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (directionalDeriv v q)).2 a b rfl (fun α β => ?_)
    rw [hP, polar_cycle, hva, zero_div]
  · intro y hy1 hy2 hyZero2
    rw [eval_linearForm_eq_dot] at hy1
    obtain ⟨s, r, rfl⟩ := exists_comb_of_cross_dot_zero a b y hab hy1
    apply hw s r
    · rw [hF] at hyZero2
      linear_combination 6 * hyZero2
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem mulVec_cross_vecMul {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross_isHomogeneous {x y : Fin 3 → ArithmeticCompatibleForms κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem dvd_of_mem_span_low_degree {A B u : ArithmeticCompatibleForms κ 2} {e : ℕ} (hA : CoordDual A) (hB : CoordDual B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.dvd_homogeneous_component (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.dvd_homogeneous_component (dvd_mul_left B b) e
    have hTNeZero : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 hTNeZero
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem jacobian_eq_const_mul_pow (f : ArithmeticBackground.HomogeneousSelfMap κ 2) (q : ArithmeticCompatibleForms κ 2) (hq : q.IsHomogeneous 3) (hqNeZero7 : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.base_scale_input) : ∃ c : κ, c ≠ 0 ∧ f.base_scale_input = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.jacobian_det_ne_zero2
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) hqNeZero7) hg0
  rw [← hg, f.jacobian_det_is_homogeneous.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ hqNeZero7)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem cubic_exclusion_reduction : cubicExclusionReduction κ := by
  intro hPrimePullback hLogBounds2 hPullback3 hHyp polynomial_closure_properties f q hd hq hq3 hfix
  obtain ⟨v, w, n, hWitness, hn, log_house_one_div_le, hvwSpec⟩ := polynomial_closure_properties q hq hq3
  obtain ⟨hl, hPrimeSpec⟩ := hLogBounds2.2 n hn
  have hqNeZero7 : q ≠ 0 := hq.ne_zero
  have hE : ¬ ratio_scalar_descends n ∣ directionalDeriv w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (hPrimeSpec q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (hvwSpec y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', hcNe, hc'⟩ := jacobian_eq_const_mul_pow f q hq3 hqNeZero7 ((hHyp 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact hqNeZero7 (f.pull_injective (by rw [hc, map_zero]))
  have hLinHomog : ∀ m : Fin 3 → κ, (ratio_scalar_descends m : ArithmeticCompatibleForms κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have hQuadHomog : ∀ u : Fin 3 → κ, (directionalDeriv u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : directionalDeriv w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have hPullC : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have hEvalPull : ∀ (y : Fin 3 → κ) (A : ArithmeticCompatibleForms κ 2), eval y (f.pull A) = eval (f.map_mem2 y) A := fun y A => by
    simpa using f.aeval_pull y A
  obtain ⟨J, hIndexJ⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (ArithmeticCompatibleForms κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have hJacDet : f.base_scale_input = J.det := by rw [hIndexJ]; rfl
  have hJacobianEntry : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [hIndexJ]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → ArithmeticCompatibleForms κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → ArithmeticCompatibleForms κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨crossConst, hCrossConst⟩ : ∃ crossConst : Fin 3 → ArithmeticCompatibleForms κ 2, crossConst = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ArithmeticCompatibleForms κ 2, a = crossProduct (Matrix.vecMul crossConst J) Q := ⟨_, rfl⟩
  have hGJ : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.pderiv_pull q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, hJacobianEntry]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have hJMulVec : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct crossConst G := by
    have h1 := mulVec_cross_vecMul J crossConst G
    rw [hGJ, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (directionalDeriv u q) = ∑ i, C (u i) * G i := fun u => by
    simp [directionalDeriv, map_sum, map_mul, hPullC, hG]
  have hcomp : ∀ k, crossProduct crossConst G k = C (w k) * f.pull (directionalDeriv v q) - C (v k) * f.pull (directionalDeriv w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, hCrossConst, Fin.sum_univ_three] <;> ring
  have hPullNeZero : f.pull (ratio_scalar_descends n) ≠ 0 := (map_ne_zero_iff _ f.pull_injective).2 hl.ne_zero
  have hA := CoordDual.of_homogeneous_ne_zero (f.pull_is_homogeneous (hLinHomog n)) hPullNeZero
  have hB := CoordDual.of_homogeneous_ne_zero (f.pull_is_homogeneous (hQuadHomog w)) ((map_ne_zero_iff _ f.pull_injective).2 hw0)
  have hQf := CoordDual.of_homogeneous_ne_zero hq3 hqNeZero7
  have hPullPair : noCommonZero (f.pull (ratio_scalar_descends n)) (f.pull (directionalDeriv w q)) q := by
    intro y h1 h2 h3
    apply f.hSolutions y
    have h4 : f.map_mem2 y = 0 := hvwSpec _ (by rw [← hEvalPull]; exact h1) (by rw [← hEvalPull]; exact h2)
      (by rw [← hEvalPull, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [HomogeneousSelfMap.map_mem2] using h5
  have hMemSpanOfDvd : ∀ X, f.pull (ratio_scalar_descends n) ∣ X → X ∈ Ideal.span {f.pull (ratio_scalar_descends n), f.pull (directionalDeriv w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have hPullDvd : f.pull (ratio_scalar_descends n) ∣ f.pull (directionalDeriv v q) := map_dvd f.pull log_house_one_div_le
  have hXI : ∀ k, crossProduct crossConst G k ∈ Ideal.span {f.pull (ratio_scalar_descends n), f.pull (directionalDeriv w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hMemSpanOfDvd _ hPullDvd))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hDetNe : J.det ≠ 0 := hJacDet ▸ f.jacobian_det_ne_zero2
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (ratio_scalar_descends n), f.pull (directionalDeriv w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) hJMulVec
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct crossConst G) i :=
      mul_left_cancel₀ hDetNe (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have hVecMulHomog : ∀ j, (Matrix.vecMul crossConst J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, hCrossConst, hJacobianEntry]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have hQHomog : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have hAHomog : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (cross_isHomogeneous hVecMulHomog hQHomog i).C_mul _
  have hAa : ∀ i, f.pull (ratio_scalar_descends n) ∣ C (c * f.d) * a i := fun i =>
    dvd_of_mem_span_low_degree hA.1 hB.1 (hAHomog i) (by rw [hB.2]; omega)
      (hPullback3 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) hPullPair
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have hNotUnit : ¬ IsUnit (f.pull (ratio_scalar_descends n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, hpDvd⟩ := WfDvdMonoid.exists_irreducible_factor hNotUnit hPullNeZero
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have hMulVecEq : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct crossConst G k := by
    intro k
    have h1 := congrFun hJMulVec k
    simp only [Pi.smul_apply, smul_eq_mul, ← hJacDet, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) hqNeZero7)
    linear_combination h1
  have hDvdMulVec : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (hpDvd.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hWitness
  have hpDvdPull : p ∣ f.pull (directionalDeriv w q) := by
    have h1 := hDvdMulVec k
    rw [hMulVecEq k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hcNe).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (directionalDeriv w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (hpDvd.trans hPullDvd) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := hPrimePullback 2 f p hp
  have h1 : q' ∣ ratio_scalar_descends n := (hiff _).1 hpDvd
  have h2 : q' ∣ directionalDeriv w q := (hiff _).1 hpDvdPull
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem no_invariant_cubic : noInvariantCubic κ := cubic_exclusion_reduction wittAdditionPullback linearGeometryAxioms_holds (saturation_reduction linearGeometryAxioms_holds) (pullback_divisor_axioms wittAdditionPullback) (cubic_tangent_reduction linearGeometryAxioms_holds)

end SupplementaryConditions.Construction17
