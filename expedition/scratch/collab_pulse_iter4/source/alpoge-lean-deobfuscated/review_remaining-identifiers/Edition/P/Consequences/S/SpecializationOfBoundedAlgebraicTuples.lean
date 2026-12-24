/- Reading edition
Combines polynomial size estimates with algebraic independence to obtain specializations
of algebraic tuples when the defining leading coefficients remain nonzero.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.V.ValuationControlledAlgebraExtension
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.S.SplitVariablePolynomialSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace BoundedSpecialisation

variable {σ τ : Type}

theorem bounded_mono91 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem bounded_C {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g 0 0 0).2.2.2.1 m hm

theorem bounded_aeval {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g' P P
  exact h hP f hf

theorem bounded_finset_prod {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g 0 0
  exact (h s f hf).2

theorem bounded_coeff_sum_alg_equiv6 {g : ℕ} {P : MvPolynomial (σ ⊕ τ) ℤ} (hP : Bounded2 g P) (m : σ →₀ ℕ) :
    Bounded2 g ((sumAlgEquiv ℤ σ τ P).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g 0 0
  exact h P hP m

theorem univariateCoefficientBound_optionEquivLeft {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : Bounded2 g P) :
    UnivariateCoefficientBound g (optionEquivLeft ℤ σ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h P hP

theorem eval2_optionEquivLeft_aeval {K : Type} [CommRing K] (s : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval s : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x = aeval (fun o => o.elim x s) H := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul, Polynomial.eval₂_mul, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe, aeval_X, Option.elim]

theorem aeval_aeval2 {ν A B : Type} [CommRing A] [CommRing B] [Algebra A B] (f : σ → MvPolynomial ν A) (x : ν → B)
    (P : MvPolynomial σ ℤ) : aeval x (aeval f P) = aeval (fun i => aeval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_comp_ringHom_int {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (f : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (f ∘ x) p = f (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_int_ne_zero_of_algebraic_independent {C Ω : Type} [Field C] [Field Ω] [CharZero Ω] [Algebra C Ω] {u : σ → C}
    (hu : AlgebraicIndependent ℚ fun i => algebraMap C Ω (u i)) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) :
    aeval u p ≠ 0 := by
  intro h
  apply hp
  have h2 : aeval (fun i => algebraMap C Ω (u i)) p = 0 := by
    rw [show (fun i => algebraMap C Ω (u i)) = algebraMap C Ω ∘ u from rfl, aeval_comp_ringHom_int, h, map_zero]
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h2
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hu (h2.trans (map_zero _).symm)).trans (map_zero _).symm)

theorem isAlgClosed_and_aeval_injective {Ω C τ' : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (u : σ → C) (t : τ' → Ω) (hind : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t))
    (hRangeAux : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) :
    IsAlgClosed C ∧ Function.Injective (aeval t : MvPolynomial τ' C →ₐ[C] Ω) := by
  set F := gen fun i => algebraMap C Ω (u i)
  let K := algebraicClosure F Ω
  have hmem : ∀ x : C, algebraMap C Ω x ∈ K := fun x => mem_algebraicClosure_iff.2 ((hRangeAux _).1 ⟨x, rfl⟩)
  let e : C →+* K := (algebraMap C Ω).codRestrict K hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun x y h => (algebraMap C Ω).injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hRangeAux y).2 (mem_algebraicClosure_iff.1 y.2)
    exact ⟨x, Subtype.ext hx⟩
  haveI : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  refine ⟨IsAlgClosed.of_ringEquiv K C (RingEquiv.ofBijective e hbij).symm, ?_⟩
  have h1 : AlgebraicIndependent ℚ (Sum.elim t fun i => algebraMap C Ω (u i)) := by
    have := hind.comp (Equiv.sumComm τ' σ) (Equiv.injective _)
    convert this using 1
    ext (_ | _) <;> rfl
  have h3 : AlgebraicIndependent F t :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 h1).2
  have h4 : AlgebraicIndependent K t := h3.algebraicClosure
  have hce : (algebraMap K Ω).comp e = algebraMap C Ω := RingHom.ext fun _ => rfl
  have hc : ∀ r : MvPolynomial τ' C, aeval t (map e r) = aeval t r := fun r => by
    rw [aeval_def, aeval_def, eval₂_map, hce]
  intro p q hpq
  exact MvPolynomial.map_injective e hbij.1 (h4 ((hc p).trans (hpq.trans (hc q).symm)))

end BoundedSpecialisation

namespace BoundedSpecialisation

theorem exists_specialisation_of_roots {Ω C τ' ι : Type} [Field Ω] [Field C] [IsAlgClosed C] [Algebra C Ω] [Fintype ι]
    (t : τ' → Ω) (w : ι → Ω) (ht : Function.Injective (aeval t : MvPolynomial τ' C →ₐ[C] Ω))
    (P : ι → Polynomial (MvPolynomial τ' C))
    (hP : ∀ l, (P l).eval₂ ((aeval t : MvPolynomial τ' C →ₐ[C] Ω) : MvPolynomial τ' C →+* Ω) (w l) = 0) (c : τ' → C)
    (hc : ∀ l, eval c (P l).leadingCoeff ≠ 0) :
    ∃ w' : ι → C, SpecializesPolynomialRelations C (Sum.elim t w) (Sum.elim c w') := by
  classical
  letI : Algebra (MvPolynomial τ' C) Ω := (aeval t : MvPolynomial τ' C →ₐ[C] Ω).toRingHom.toAlgebra
  have halg : ∀ r, algebraMap (MvPolynomial τ' C) Ω r = aeval t r := fun _ => rfl
  let χ : MvPolynomial ι (MvPolynomial τ' C) →ₐ[MvPolynomial τ' C] Ω := aeval w
  let f : MvPolynomial τ' C := ∏ l, (P l).leadingCoeff
  let φ : MvPolynomial τ' C →+* C := eval c
  have hPhiNe : φ f ≠ 0 := by
    simp only [φ, f, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hc l
  have hf : f ≠ 0 := fun h => hPhiNe (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral (MvPolynomial τ' C) (f • w l) := by
    intro l
    have h1 : IsIntegral (MvPolynomial τ' C) ((P l).leadingCoeff • w l) :=
      isIntegral_leadingCoeff_smul (p := P l) (x := w l) (by rw [Polynomial.aeval_def]; exact hP l)
    have e : f = (∏ l' ∈ Finset.univ.erase l, (P l').leadingCoeff) * (P l).leadingCoeff :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ l)).symm
    rw [e, mul_smul]
    exact h1.smul _
  have hχ : ∀ y : χ.range, ∃ n : ℕ, IsIntegral (MvPolynomial τ' C) (f ^ n • χ.range.val y) := by
    rintro ⟨_, p, rfl⟩
    show ∃ n : ℕ, IsIntegral (MvPolynomial τ' C) (f ^ n • χ p)
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨0, by rw [pow_zero, one_smul, aeval_C]; exact isIntegral_algebraMap⟩
    | add p q hp hq =>
      obtain ⟨n, hn⟩ := hp
      obtain ⟨k, hk⟩ := hq
      refine ⟨n + k, ?_⟩
      have e : f ^ (n + k) • χ (p + q) = f ^ k • (f ^ n • χ p) + f ^ n • (f ^ k • χ q) := by
        rw [map_add, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm k n]
      rw [e]
      exact (hn.smul _).add (hk.smul _)
    | mul_X p i hp =>
      obtain ⟨n, hn⟩ := hp
      refine ⟨n + 1, ?_⟩
      rw [map_mul, pow_succ, ← smul_mul_smul_comm]
      exact hn.mul (by simpa [χ] using hint i)
  obtain ⟨ψ, hψ, -⟩ := ValuationControlledExtension.extend2 (fun a b h => ht h) χ.range.val f hf hχ φ hPhiNe
  let ρ := χ.rangeRestrict
  refine ⟨fun l => ψ (ρ (X l)), fun q hq => ?_⟩
  let Θ : MvPolynomial (τ' ⊕ ι) C →+* MvPolynomial ι (MvPolynomial τ' C) :=
    eval₂Hom ((MvPolynomial.C : MvPolynomial τ' C →+* _).comp MvPolynomial.C)
      (Sum.elim (fun j => MvPolynomial.C (X j)) X)
  have hPsiC : ∀ r, ψ (ρ (MvPolynomial.C r)) = φ r := fun r => by
    rw [← algebraMap_eq, AlgHom.commutes]
    exact RingHom.congr_fun hψ r
  have h1 : ∀ q, χ (Θ q) = aeval (Sum.elim t w) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [Θ, χ, halg]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul]
      rw [hp]
      congr 1
      cases i with
      | inl j => simp only [Θ, eval₂Hom_X', Sum.elim_inl, χ, aeval_C, halg, aeval_X]
      | inr l => simp only [Θ, eval₂Hom_X', Sum.elim_inr, χ, aeval_X]
  have h2 : ∀ q, ψ (ρ (Θ q)) = aeval (Sum.elim c fun l => ψ (ρ (X l))) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have := hPsiC (MvPolynomial.C a)
      simp only [φ, eval_C] at this
      simpa [Θ] using this
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul]
      rw [hp]
      congr 1
      cases i with
      | inl j =>
        have := hPsiC (X j)
        simp only [φ, eval_X] at this
        simpa only [Θ, eval₂Hom_X', Sum.elim_inl, aeval_X] using this
      | inr l => simp only [Θ, eval₂Hom_X', Sum.elim_inr, aeval_X]
  have h3 : ρ (Θ q) = 0 := Subtype.ext ((h1 q).trans hq)
  rw [← h2, h3, map_zero]

end BoundedSpecialisation

theorem bounded_specialisation_holds : BoundedSpecialisation := by
  intro G G' hGLe g Ω C τ τ' ι _ _ _ _ _ _ _ _ u t w hcard hind hRangeAux hsize
  classical
  have hL : Lift G G' := IteratedLift.lift (i := 0) hGLe
  have hLeG : ∀ b x, x ≤ (b + 2) ^ (b + 2) → x ≤ G' b := fun b x hx =>
    hL.le (i := 1) (hx.trans (hGLe.1.2 b)) (by norm_num)
  obtain ⟨hAC, ht⟩ := BoundedSpecialisation.isAlgClosed_and_aeval_injective u t hind hRangeAux
  haveI := hAC
  haveI : CharZero C := (algebraMap C Ω).charZero
  haveI : Infinite C := Infinite.of_injective (Nat.cast : ℕ → C) Nat.cast_injective
  have hu : AlgebraicIndependent ℚ fun i => algebraMap C Ω (u i) := hind.comp Sum.inl Sum.inl_injective
  have hsize' : ∀ l, ∃ H : MvPolynomial (Option (τ ⊕ τ')) ℤ, H ≠ 0 ∧ Bounded2 g H ∧
      aeval (fun o => o.elim (w l) (Sum.elim (fun i => algebraMap C Ω (u i)) t)) H = 0 := hsize
  choose H hHNe5 hHBound9 hHZero using hsize'
  let L : ι → MvPolynomial (τ ⊕ τ') ℤ := fun l => (optionEquivLeft ℤ _ (H l)).leadingCoeff
  have hLNe : ∀ l, L l ≠ 0 := fun l h => hHNe5 l ((optionEquivLeft ℤ _).injective
    ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  have hLProp : ∀ l, Bounded2 g (L l) := fun l => (BoundedSpecialisation.univariateCoefficientBound_optionEquivLeft (hHBound9 l)).2 _
  have hCoeffExists : ∀ l, ∃ β, (sumAlgEquiv ℤ τ τ' (L l)).coeff β ≠ 0 := fun l =>
    MvPolynomial.ne_zero_iff.1 (by rw [Ne, map_eq_zero_iff _ (sumAlgEquiv ℤ τ τ').injective]; exact hLNe l)
  choose β hβ using hCoeffExists
  let A : ι → MvPolynomial τ' ℤ := fun l => (sumAlgEquiv ℤ τ τ' (L l)).coeff (β l)
  refine ⟨∏ l, A l, Finset.prod_ne_zero_iff.2 fun l _ => hβ l, ?_, ?_⟩
  · have hb := BoundedSpecialisation.bounded_finset_prod Finset.univ A fun l _ =>
      BoundedSpecialisation.bounded_coeff_sum_alg_equiv6 (hLProp l) (β l)
    refine hb.1.trans (hLeG g _ ?_)
    rw [Finset.card_univ]
    have h1 : Fintype.card ι ≤ g := by omega
    calc Fintype.card ι * g ≤ g * g := Nat.mul_le_mul_right _ h1
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  intro g' c hgg' hcBound hac
  have hA : ∀ l, eval (fun i => (c i : ℤ)) (A l) ≠ 0 := by
    intro l
    rw [map_prod] at hac
    exact Finset.prod_ne_zero_iff.1 hac l (Finset.mem_univ _)
  have hLc : ∀ l, aeval (Sum.elim u fun i => (c i : C)) (L l) ≠ 0 := by
    intro l
    have e1 := ArithmeticCore.V.Vojta.Size2.SpanBounds.aeval_sumAlgEquiv_map (K := C) u (fun i => (c i : ℤ)) (L l)
    have e2 : (algebraMap ℤ C ∘ fun i => (c i : ℤ)) = fun i => (c i : C) := by funext i; simp
    rw [e2] at e1
    rw [← e1]
    refine BoundedSpecialisation.aeval_int_ne_zero_of_algebraic_independent hu fun h0 => hA l ?_
    have := congrArg (fun p : MvPolynomial τ ℤ => p.coeff (β l)) h0
    simpa [coeff_map, coe_aeval_eq_eval, A] using this
  let κ : MvPolynomial (τ ⊕ τ') ℤ →+* MvPolynomial τ' C :=
    ((aeval (Sum.elim (fun i => MvPolynomial.C (u i)) X) : MvPolynomial (τ ⊕ τ') ℤ →ₐ[ℤ] MvPolynomial τ' C) :
      MvPolynomial (τ ⊕ τ') ℤ →+* MvPolynomial τ' C)
  have hComp : ((aeval t : MvPolynomial τ' C →ₐ[C] Ω) : MvPolynomial τ' C →+* Ω).comp κ =
      ((aeval (Sum.elim (fun i => algebraMap C Ω (u i)) t) : MvPolynomial (τ ⊕ τ') ℤ →ₐ[ℤ] Ω) :
        MvPolynomial (τ ⊕ τ') ℤ →+* Ω) := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
    cases i <;> simp [κ]
  have hEvalKappa : ∀ p, eval (fun i => (c i : C)) (κ p) = aeval (Sum.elim u fun i => (c i : C)) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [κ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul]
      rw [hp]
      congr 1
      cases i <;> simp [κ]
  let P : ι → Polynomial (MvPolynomial τ' C) := fun l => (optionEquivLeft ℤ _ (H l)).map κ
  have hP : ∀ l, (P l).eval₂ ((aeval t : MvPolynomial τ' C →ₐ[C] Ω) : MvPolynomial τ' C →+* Ω) (w l) = 0 := by
    intro l
    rw [Polynomial.eval₂_map, hComp, BoundedSpecialisation.eval2_optionEquivLeft_aeval]
    exact hHZero l
  have hEvalNe : ∀ l, eval (fun i => (c i : C)) (κ (L l)) ≠ 0 := fun l => by rw [hEvalKappa]; exact hLc l
  have hlead : ∀ l, eval (fun i => (c i : C)) (P l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero κ fun h => hEvalNe l (by
      show eval _ (κ (optionEquivLeft ℤ _ (H l)).leadingCoeff) = 0
      rw [h, map_zero])]
    exact hEvalNe l
  obtain ⟨w', hw'⟩ := BoundedSpecialisation.exists_specialisation_of_roots t w ht P hP (fun i => (c i : C)) hlead
  refine ⟨w', fun l => ?_, hw'⟩
  have hAevalZero : aeval (fun o => o.elim (w' l) (Sum.elim u fun i => (c i : C))) (H l) = 0 := by
    let q : MvPolynomial (τ' ⊕ ι) C := aeval (fun o : Option (τ ⊕ τ') =>
      o.elim (X (Sum.inr l)) (Sum.elim (fun i => MvPolynomial.C (u i)) fun j => X (Sum.inl j))) (H l)
    have h1 : aeval (Sum.elim t w) q = 0 := by
      rw [BoundedSpecialisation.aeval_aeval2]
      convert hHZero l using 3
      funext o
      rcases o with _ | _ | _ <;> simp
    have h2 := hw' q h1
    rw [BoundedSpecialisation.aeval_aeval2] at h2
    convert h2 using 3
    funext o
    rcases o with _ | _ | _ <;> simp
  have hAevalComp : ∀ x : C, aeval (fun o : Option τ => o.elim x u) (aeval (fun o : Option (τ ⊕ τ') =>
      o.elim (X none) (Sum.elim (fun i => X (some i)) fun j => MvPolynomial.C (c j : ℤ))) (H l)) =
      aeval (fun o => o.elim x (Sum.elim u fun i => (c i : C))) (H l) := by
    intro x
    rw [BoundedSpecialisation.aeval_aeval2]
    congr 2
    funext o
    rcases o with _ | _ | _ <;> simp
  refine ⟨aeval (fun o : Option (τ ⊕ τ') =>
      o.elim (X none) (Sum.elim (fun i => X (some i)) fun j => MvPolynomial.C (c j : ℤ))) (H l), ?_, ?_, ?_⟩
  · intro h0
    let polyC : Polynomial C := (optionEquivLeft ℤ _ (H l)).map
      ((aeval (Sum.elim u fun i => (c i : C)) : MvPolynomial (τ ⊕ τ') ℤ →ₐ[ℤ] C) : MvPolynomial (τ ⊕ τ') ℤ →+* C)
    have hNe : polyC ≠ 0 := by
      intro h
      apply hLc l
      have := congrArg (fun p : Polynomial C => p.coeff (optionEquivLeft ℤ _ (H l)).natDegree) h
      simpa [polyC, Polynomial.coeff_map, L, Polynomial.leadingCoeff] using this
    apply hNe
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_zero, Polynomial.eval_map, BoundedSpecialisation.eval2_optionEquivLeft_aeval, ← hAevalComp, h0, map_zero]
  · refine BoundedSpecialisation.bounded_mono91 ?_ (BoundedSpecialisation.bounded_aeval (g' := g' + 1) (hHBound9 l) _ ?_)
    · refine hLeG g' _ ?_
      calc g + g * (g' + 1) ≤ g' + g' * (g' + 1) := by nlinarith
        _ ≤ (g' + 2) ^ 2 := by nlinarith
        _ ≤ (g' + 2) ^ (g' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · rintro (_ | _ | j)
      · exact BoundedSpecialisation.bounded_mono91 (by omega) (BoundedSpecialisation.bounded_X _)
      · exact BoundedSpecialisation.bounded_mono91 (by omega) (BoundedSpecialisation.bounded_X _)
      · refine BoundedSpecialisation.bounded_C _ ?_
        have := Nat.lt_two_pow_self (n := g' + 1)
        have := hcBound j
        simp only [Int.natAbs_natCast]
        omega
  · rw [hAevalComp]
    exact hAevalZero

end ArithmeticResults.LogCotangent2
