/- Reading edition
Develops transcendence bases, graded spaces of iterated derivatives, and divisorial
valuations along backward orbits, including bounds for transferring graded spaces between
orbit levels.
-/

import P.AdditionalResults.O.OrbitDerivationFieldData
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section
variable {S : Scheme2 Qbar} {Ω : Type} [Field Ω] [Algebra Qbar Ω]

theorem aeval_homogeneous_component {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω)
    (P : MvPolynomial ι k) (n : ℕ) :
    (aeval (fun i => Polynomial.C (w i) * Polynomial.X) P).coeff n = aeval w (homogeneousComponent n P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [aeval_monomial, aeval_monomial]
  have hp : (d.prod fun i e => (Polynomial.C (w i) * Polynomial.X) ^ e) =
      Polynomial.C (d.prod fun i e => w i ^ e) * Polynomial.X ^ d.degree := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hp, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d.degree = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem trdeg_adjoin_transcendental {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Ω)
    (hx : Transcendental K x) : Algebra.trdeg K K⟮x⟯ = 1 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h1 := trdeg_add_eq K (Algebra.adjoin K {x}) (A := K⟮x⟯)
  rw [(trdeg_eq_zero_iff (R := Algebra.adjoin K {x}) (A := K⟮x⟯)).mpr inferInstance, add_zero] at h1
  rw [← h1]
  have e : Polynomial K ≃ₐ[K] Algebra.adjoin K {x} :=
    (AlgEquiv.ofInjective (Polynomial.aeval x) (transcendental_iff_injective.mp hx)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K x).symm)
  rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem homogeneous_kernel_coord_transcendence {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (defectIdeal k w))
    (j : ι) (hj : w j ≠ 0) : Transcendental (IntermediateField.adjoin k (embed2 w)) (w j) := by
  classical
  rw [IntermediateField.transcendental_adjoin_iff]
  have hAevalMem : ∀ P : MvPolynomial ι k, aeval w P ∈ Algebra.adjoin k (Set.range w) := by
    intro P; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range w) := (aeval w).codRestrict _ hAevalMem
  have hfSurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    exact ⟨P, rfl⟩
  let ψ : MvPolynomial ι k →ₐ[k] Polynomial Ω := aeval (fun i => Polynomial.C (w i) * Polynomial.X)
  have hψ : ∀ P, ψ P = aeval (fun i => Polynomial.C (w i) * Polynomial.X) P := fun _ => rfl
  have hKerLe7 : RingHom.ker f.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : aeval w P = 0 := congrArg Subtype.val hP
    show ψ P = 0
    ext n
    rw [hψ, aeval_homogeneous_component, Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (hw P (RingHom.mem_ker.mpr h0) n)
  let g : Algebra.adjoin k (Set.range w) →+* Polynomial Ω := (f.toRingHom.liftOfSurjective hfSurj) ⟨ψ.toRingHom, hKerLe7⟩
  have hg : ∀ P, g (f P) = ψ P := fun P => f.toRingHom.liftOfSurjective_comp_apply hfSurj ⟨ψ.toRingHom, hKerLe7⟩ P
  have homogeneousEvaluation : ∀ P : MvPolynomial ι k, Polynomial.eval 1 (ψ P) = aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul]; simp [ψ]
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := hfSurj x
    rw [hg] at hx
    apply Subtype.ext
    show aeval w P = 0
    rw [← homogeneousEvaluation, hx, Polynomial.eval_zero]
  let G : Algebra.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))).comp g
  have hGInj : Function.Injective G := (IsFractionRing.injective (Polynomial Ω) _).comp hginj
  let σ : IntermediateField.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    IsFractionRing.lift (A := Algebra.adjoin k (Set.range w)) hGInj
  have hσ : ∀ a, σ (algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) a) = G a :=
    fun a => IsFractionRing.lift_algebraMap hGInj a
  let constFractionMap : Ω →+* FractionRing (Polynomial Ω) := (algebraMap (Polynomial Ω) _).comp Polynomial.C
  have hAevalProp : ∀ P (h : aeval w P ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨aeval w P, h⟩ = algebraMap (Polynomial Ω) _ (ψ P) := by
    intro P h
    have : (⟨aeval w P, h⟩ : IntermediateField.adjoin k (Set.range w)) =
        algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) (f P) := rfl
    rw [this, hσ]
    show algebraMap _ _ (g (f P)) = _
    rw [hg]
  have hL : ∀ x ∈ Algebra.adjoin k (embed2 w), x ∈ IntermediateField.adjoin k (Set.range w) := by
    intro x hx
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k (Set.range w)).toSubalgebra) ?_) hx
    rintro _ ⟨a, b, rfl⟩
    show _ ∈ IntermediateField.adjoin k (Set.range w)
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  have hGenProp : ∀ i (h : w i ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨w i, h⟩ = algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) (Polynomial.C (w i) * Polynomial.X) := by
    intro i h
    have h' : aeval w (MvPolynomial.X i : MvPolynomial ι k) ∈ IntermediateField.adjoin k (Set.range w) := by rw [aeval_X]; exact h
    have := hAevalProp (MvPolynomial.X i : MvPolynomial ι k) h'
    simp only [aeval_X, hψ] at this
    exact this
  have hX : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) Polynomial.X ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)))]
    exact fun h => Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial Ω) _ h)
  have hSigmaAgree : ∀ r (hr : r ∈ Algebra.adjoin k (embed2 w)), σ ⟨r, hL r hr⟩ = constFractionMap r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      have ha : w a ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
      have hb : w b ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨b, rfl⟩
      have : (⟨w a / w b, hL _ (Algebra.subset_adjoin ⟨a, b, rfl⟩)⟩ : IntermediateField.adjoin k (Set.range w)) =
          ⟨w a, ha⟩ / ⟨w b, hb⟩ := rfl
      rw [this, map_div₀, hGenProp, hGenProp]
      by_cases h0 : w b = 0
      · simp [h0, constFractionMap]
      · rw [map_mul, map_mul, mul_div_mul_right _ _ hX, map_div₀]
        rfl
    | algebraMap c =>
      have h' : aeval w (MvPolynomial.C c) ∈ IntermediateField.adjoin k (Set.range w) := by
        rw [aeval_C]; exact hL _ (Subalgebra.algebraMap_mem _ c)
      have := hAevalProp (MvPolynomial.C c) h'
      simp only [aeval_C, hψ, Polynomial.algebraMap_apply] at this
      exact this
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hL _ (add_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ + ⟨y, hL y hy⟩ := rfl
      rw [this, map_add, ihx, ihy, map_add]
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hL _ (mul_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ * ⟨y, hL y hy⟩ := rfl
      rw [this, map_mul, ihx, ihy, map_mul]
  rintro ⟨p, hp0, hp⟩
  let restrictHom : Algebra.adjoin k (embed2 w) →+* IntermediateField.adjoin k (Set.range w) :=
    { toFun := fun r => ⟨r.1, hL r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hwMemAdjoin : w j ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  have h1 : p.eval₂ restrictHom ⟨w j, hwMemAdjoin⟩ = 0 := by
    apply Subtype.ext
    have e1 := Polynomial.hom_eval₂ p restrictHom (algebraMap (IntermediateField.adjoin k (Set.range w)) Ω) ⟨w j, hwMemAdjoin⟩
    rw [Polynomial.aeval_def] at hp
    exact e1.trans hp
  have h2 : p.eval₂ (σ.comp restrictHom) (σ ⟨w j, hwMemAdjoin⟩) = 0 := by rw [← Polynomial.hom_eval₂, h1, map_zero]
  have h3 : σ.comp restrictHom = constFractionMap.comp (algebraMap (Algebra.adjoin k (embed2 w)) Ω) := RingHom.ext (fun r => hSigmaAgree r.1 r.2)
  rw [h3, hGenProp j hwMemAdjoin] at h2
  have h4 : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))
      (p.eval₂ (Polynomial.C.comp (algebraMap (Algebra.adjoin k (embed2 w)) Ω)) (Polynomial.C (w j) * Polynomial.X)) = 0 := by
    rw [Polynomial.hom_eval₂]; exact h2
  have h5 : (p.map (algebraMap (Algebra.adjoin k (embed2 w)) Ω)).comp (Polynomial.C (w j) * Polynomial.X) = 0 := by
    have := IsFractionRing.injective (Polynomial Ω) (FractionRing (Polynomial Ω)) (h4.trans (map_zero _).symm)
    rw [Polynomial.comp, Polynomial.eval₂_map]; exact this
  have hMapZero : p.map (algebraMap (Algebra.adjoin k (embed2 w)) Ω) = 0 := by
    have := congrArg (fun q => q.comp (Polynomial.C (w j)⁻¹ * Polynomial.X)) h5
    simp only [Polynomial.comp_assoc, Polynomial.zero_comp] at this
    have hDataZ : (Polynomial.C (w j) * Polynomial.X).comp (Polynomial.C (w j)⁻¹ * Polynomial.X) = Polynomial.X := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hj, Polynomial.C_1, one_mul]
    rwa [hDataZ, Polynomial.comp_X] at this
  exact hp0 (Polynomial.map_injective _ Subtype.val_injective (hMapZero.trans (Polynomial.map_zero _).symm))

theorem trdeg_projective_coord_field {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (defectIdeal k w))
    (j : ι) (hj : w j ≠ 0) : Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) =
      Algebra.trdeg k (IntermediateField.adjoin k (embed2 w)) + 1 := by
  classical
  set K := IntermediateField.adjoin k (embed2 w) with hK
  set L := IntermediateField.adjoin k (Set.range w) with hL
  have hKL : K ≤ L := by
    rw [hK, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, b, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  let L' : IntermediateField K Ω := IntermediateField.adjoin K {w j}
  have h1 : ∀ y, y ∈ L' → y ∈ L := by
    have : L' ≤ IntermediateField.extendScalars hKL := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, IntermediateField.mem_extendScalars]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
    intro y hy
    exact (IntermediateField.mem_extendScalars hKL).mp (this hy)
  have h2 : ∀ y, y ∈ L → y ∈ L' := by
    have : L ≤ L'.restrictScalars k := by
      rw [hL, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← div_mul_cancel₀ (w i) hj]
      have hr : w i / w j ∈ K := IntermediateField.subset_adjoin k _ ⟨i, j, rfl⟩
      exact mul_mem (IntermediateField.algebraMap_mem L' (⟨w i / w j, hr⟩ : K))
        (IntermediateField.mem_adjoin_simple_self K (w j))
    intro y hy
    exact (IntermediateField.mem_restrictScalars k).mp (this hy)
  let e : L' ≃ₐ[k] L :=
    { toFun := fun y => ⟨y.1, h1 _ y.2⟩
      invFun := fun y => ⟨y.1, h2 _ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : FaithfulSMul K L' := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  rw [← e.trdeg_eq, ← trdeg_add_eq k K (A := L'), trdeg_adjoin_transcendental (w j) (homogeneous_kernel_coord_transcendence w hw j hj)]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraic_over_adjoin_of_generators2 {k Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (s : β → Ω)
    (hw : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range w)) Ω)
    (hc : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (w i)) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w)) Ω :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range w)) _
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω := by
    refine ⟨fun x => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range w) ?_ (h1.isAlgebraic x)⟩
    rintro y ⟨⟨i, rfl⟩, -⟩
    exact (hc i).isAlgebraic
  exact ⟨h2, Algebra.IsAlgebraic.extendScalars (R := Algebra.adjoin k (Set.range s))
    (FaithfulSMul.algebraMap_injective _ _)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_dual_derivations7 {k Ω β : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [DecidableEq β]
    (s : β → Ω) (hs : AlgebraicIndependent k s)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω] :
    ∃ D : β → Derivation k Ω Ω, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) (IntermediateField.adjoin k (Set.range s)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have h3 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.comp _ (IntermediateField.adjoin k (Set.range s)) _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) Ω
  let d : β → Derivation k (Algebra.adjoin k (Set.range s)) Ω := fun a =>
    { toFun := fun x => aeval s (pderiv a (hs.repr x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change aeval s (pderiv a (hs.repr (x * y))) =
          x • aeval s (pderiv a (hs.repr y)) + y • aeval s (pderiv a (hs.repr x))
        rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          hs.aeval_repr, hs.aeval_repr, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul] }
  refine ⟨fun a => ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap).compDer
    (KaehlerDifferential.D k Ω), fun a b => ?_⟩
  have hm : s b ∈ Algebra.adjoin k (Set.range s) := Algebra.subset_adjoin (Set.mem_range_self b)
  have hb : s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω ⟨s b, hm⟩ := rfl
  have hr : hs.repr ⟨s b, hm⟩ = X b := by
    apply hs.aevalEquiv.symm_apply_eq.mpr
    apply Subtype.ext
    change s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω (hs.aevalEquiv (X b))
    rw [hs.algebraMap_aevalEquiv, aeval_X]
  change ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap) (KaehlerDifferential.D k Ω (s b)) = _
  rw [hb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change aeval s (pderiv a (hs.repr _)) = _
  rw [hr, pderiv_X, Pi.single_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem exists_integral_coordinates_dual_derivations (w : S.ι → Ω) (hw : Hom (defectIdeal Qbar w)) [Algebra.IsAlgebraic (S.kerFixedField w) Ω] (t : ℕ) (ht : 0 < t)
    (h : translateWitt Qbar (embed2 w) = t) : ∃ (s : Fin (t + 1) → Ω) (D : Fin (t + 1) → Derivation Qbar Ω Ω),
      (∀ a, s a ∈ Submodule.span Qbar (Set.range w)) ∧ (∀ i, IsIntegral (Algebra.adjoin Qbar (Set.range s)) (w i)) ∧
      ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have hAlgebraic : Algebra.IsAlgebraic (IntermediateField.adjoin Qbar (Set.range w)) Ω := ‹Algebra.IsAlgebraic (S.kerFixedField w) Ω›
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Algebra.IsAlgebraic Qbar (IntermediateField.adjoin Qbar (embed2 w)) := by
      apply IntermediateField.isAlgebraic_adjoin
      rintro x ⟨a, b, rfl⟩
      rw [hcon a, zero_div]
      exact isIntegral_zero
    have h0 : translateWitt Qbar (embed2 w) = 0 := trdeg_eq_zero
    rw [h0] at h
    exact absurd (by exact_mod_cast h : (0 : ℕ) = t) ht.ne
  have hTransDegEq : Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range w)) = ((t + 1 : ℕ) : Cardinal) := by
    rw [trdeg_projective_coord_field w hw j hj]
    change translateWitt Qbar (embed2 w) + 1 = _
    rw [h]
    push_cast
    rfl
  have hTrdeg6 : Algebra.trdeg Qbar Ω = ((t + 1 : ℕ) : Cardinal) := by
    have : FaithfulSMul Qbar (IntermediateField.adjoin Qbar (Set.range w)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap Qbar (IntermediateField.adjoin Qbar (Set.range w))).injective
    have : FaithfulSMul (IntermediateField.adjoin Qbar (Set.range w)) Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (IntermediateField.adjoin Qbar (Set.range w)) Ω).injective
    have h0 : Algebra.trdeg (IntermediateField.adjoin Qbar (Set.range w)) Ω = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq Qbar (IntermediateField.adjoin Qbar (Set.range w)) (A := Ω), h0, add_zero, hTransDegEq]
  obtain ⟨c, -, hc⟩ := exists_linear_normalization (k := Qbar) (K := Qbar) (Ω := Ω) w (t + 1) hTransDegEq
    (1 : MvPolynomial (Fin (t + 1) × S.ι) Ω) one_ne_zero
  set linComb : Fin (t + 1) → Ω := fun a => ∑ i, c (a, i) • w i with hSqrtPos
  obtain ⟨halg, hSpan2⟩ := algebraic_over_adjoin_of_generators2 w linComb hAlgebraic hc
  have hT : IsTranscendenceBasis Qbar linComb :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar linComb (by rw [Cardinal.mk_fin, hTrdeg6])
  obtain ⟨D, hD⟩ := exists_dual_derivations7 linComb hT.1
  refine ⟨linComb, D, fun a => ?_, hc, hD⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


namespace OrbitDerivationData
variable (T : OrbitDerivationData S Ω) {u n m : ℕ}
theorem derivation_aeval_of_dual {k A σ : Type} [Field k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : Derivation k A A) (a : σ) (h : ∀ b, D (x b) = if a = b then 1 else 0)
    (P : MvPolynomial σ k) : D (aeval x P) = aeval x (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, pderiv_X]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab, mul_comm, Pi.single_apply, Ne.symm hab]

theorem totalDegree_pderiv_le15 {k σ : Type} [CommSemiring k] (P : MvPolynomial σ k) (a : σ) (n : ℕ)
    (h : P.totalDegree ≤ n + 1) : (pderiv a P).totalDegree ≤ n := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single a 1 ∈ P.support := by
    rw [mem_support_iff]; intro h0; apply hm; rw [h0, zero_mul]
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h2
  omega

theorem algebraicIndependent_of_dual {k A σ : Type} [Field k] [CharZero k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : σ → Derivation k A A) (h : ∀ a b, D a (x b) = if a = b then 1 else 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  have base : ∀ P : MvPolynomial σ k, P = C (P.coeff 0) → aeval x P = 0 → P = 0 := by
    intro P hc hP
    rw [hc, aeval_C] at hP
    rw [hc, (map_eq_zero_iff _ (algebraMap k A).injective).mp hP, C_0]
  suffices H : ∀ n : ℕ, ∀ P : MvPolynomial σ k, P.totalDegree ≤ n → aeval x P = 0 → P = 0 from
    fun P hP => H _ P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro P hd hP
    exact base P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)) hP
  | succ n ih =>
    intro P hd hP
    have hpd : ∀ a, pderiv a P = 0 := fun a =>
      ih _ (totalDegree_pderiv_le15 P a n hd) (by rw [← derivation_aeval_of_dual x (D a) a (h a), hP, map_zero])
    refine base P ?_ hP
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm (Finsupp.ext hcon).symm
      have h3 : P.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) *
          ((((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : k) + 1) = 0 := by
        rw [← coeff_pderiv, hpd i]; simp
      have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      rw [hm'] at h3
      exact (mul_eq_zero.mp h3).resolve_right (Nat.cast_add_one_ne_zero _)

theorem initial_coord_mem_orbit_algebra (T : OrbitDerivationData S Ω) (u : ℕ) (i : S.ι) :
    T.w 0 i ∈ Algebra.adjoin Qbar (Set.range (T.w u)) := by
  induction u generalizing i with
  | zero => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | succ u ih =>
    refine Algebra.adjoin_le ?_ (ih i)
    rintro _ ⟨j, rfl⟩
    rw [← T.app u]
    show aeval (T.w (u + 1)) (S.F j) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem algebraic_over_basis_algebra (T : OrbitDerivationData S Ω) (u : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range (T.s u))) Ω := by
  have hw : ∀ j, IsAlgebraic (Algebra.adjoin Qbar (Set.range (T.s u))) (T.w u j) :=
    fun j => (T.integral4 u j).isAlgebraic
  have h0 : ∀ i, IsAlgebraic (Algebra.adjoin Qbar (Set.range (T.s u))) (T.w 0 i) := by
    intro i
    have h1 : IsAlgebraic (Algebra.adjoin Qbar (Set.range (T.w u))) (T.w 0 i) :=
      isAlgebraic_algebraMap (⟨_, T.initial_coord_mem_orbit_algebra u i⟩ : Algebra.adjoin Qbar (Set.range (T.w u)))
    exact h1.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact hw j)
  have halg := T.alg
  constructor
  intro a
  have ha : IsAlgebraic (S.kerFixedField (T.w 0)) a := halg.isAlgebraic a
  have ha' : IsAlgebraic (Algebra.adjoin Qbar (Set.range (T.w 0))) a :=
    IntermediateField.isAlgebraic_adjoin_iff.mp ha
  exact ha'.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact h0 j)

theorem x_transcendence_basis_of_generators (u : ℕ) : IsTranscendenceBasis Qbar (T.s u) := by
  have := T.algebraic_over_basis_algebra u
  exact (algebraicIndependent_of_dual (T.s u) (T.D u) (T.dual u)).isTranscendenceBasis_iff_isAlgebraic.mpr this
theorem aeval_smul_of_homogeneous12 {ι : Type} (P : MvPolynomial ι Qbar) (n : ℕ) (hP : P.IsHomogeneous n)
    (c : Ω) (x : ι → Ω) : aeval (fun i => c * x i) P = c ^ n * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = n := by
    have := hP (mem_support_iff.mp hm)
    rwa [Finsupp.degree_eq_weight_one]
  simp only [aeval_monomial, Finsupp.prod]
  have hd' : ∑ i ∈ m.support, m i = n := by rw [← hd]; rfl
  rw [← hd', ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

theorem homogeneous_component_sum_mul_pow {ι : Type} (G : MvPolynomial ι Qbar) (N : ℕ) (j : ι) :
    (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (homogeneousComponent_isHomogeneous (n := e) (φ := G)).mul (isHomogeneous_X_pow j (N - e))
  have hOneLeE4 : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  rwa [Nat.add_sub_cancel' hOneLeE4] at h

theorem aeval_div_eq_homogenized_eval {ι : Type} (y : ι → Ω) (j : ι) (hj : y j ≠ 0) (G : MvPolynomial ι Qbar)
    (N : ℕ) (hN : G.totalDegree ≤ N) :
    aeval y (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) G := by
  have hy : y = fun i => y j * (y i / y j) := funext fun i => by rw [mul_div_cancel₀ _ hj]
  have key : ∀ e ∈ Finset.range (N + 1), aeval y (homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
    intro e he
    have hOneLeE4 : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [map_mul, map_pow, aeval_X]
    have h1 : aeval y (homogeneousComponent e G) =
        y j ^ e * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
      rw [← aeval_smul_of_homogeneous12 _ e (homogeneousComponent_isHomogeneous e G), ← hy]
    rw [h1, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hOneLeE4]
  rw [map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum]
  congr 2
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hN))
    (fun e _ he => homogeneousComponent_eq_zero _ _ (by simpa using he)), sum_homogeneousComponent]

theorem homogeneous_relation_components_zero {ι : Type} (y : ι → Ω) (hH : Hom (defectIdeal Qbar y)) (j : ι) (hj : y j ≠ 0)
    (G : ℕ → MvPolynomial ι Qbar) (n : ℕ)
    (h : ∑ k ∈ Finset.range n, aeval (fun i => y i / y j) (G k) * y j ^ k = 0) :
    ∀ k < n, aeval (fun i => y i / y j) (G k) = 0 := by
  set N := (Finset.range n).sup fun k => (G k).totalDegree with hNSpec
  have hN : ∀ k ∈ Finset.range n, (G k).totalDegree ≤ N := fun k hk =>
    Finset.le_sup (f := fun k => (G k).totalDegree) hk
  set H : ℕ → MvPolynomial ι Qbar := fun k =>
    ∑ e ∈ Finset.range (N + 1), homogeneousComponent e (G k) * X j ^ (N - e) with hHReal
  have hQ : (∑ k ∈ Finset.range n, X j ^ k * H k) ∈ defectIdeal Qbar y := by
    unfold defectIdeal
    rw [RingHom.mem_ker, map_sum]
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [map_mul, map_pow, aeval_X, hHReal, aeval_div_eq_homogenized_eval y j hj (G k) N (hN k hk)])]
    rw [← mul_zero (y j ^ N), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  intro k hk
  have hkMem : k ∈ Finset.range n := Finset.mem_range.mpr hk
  have hc : homogeneousComponent (N + k) (∑ k ∈ Finset.range n, X j ^ k * H k) = X j ^ k * H k := by
    have hhom : ∀ b, (X j ^ b * H b).IsHomogeneous (b + N) := fun b =>
      (isHomogeneous_X_pow j b).mul (homogeneous_component_sum_mul_pow (G b) N j)
    rw [map_sum, Finset.sum_eq_single k]
    · rw [homogeneousComponent_of_mem (hhom k)]
      simp [Nat.add_comm]
    · intro b _ hbNe
      rw [homogeneousComponent_of_mem (hhom b)]
      simp only [ite_eq_right_iff]
      omega
    · intro hk'; exact absurd hkMem hk'
  have h2 := hH _ hQ (N + k)
  rw [hc] at h2
  unfold defectIdeal at h2
  rw [RingHom.mem_ker, map_mul, map_pow, aeval_X, hHReal, aeval_div_eq_homogenized_eval y j hj (G k) N (hN k hkMem)] at h2
  simpa [hj] using h2

theorem coord_transcendental_over_ratios {ι : Type} (y : ι → Ω) (hH : Hom (defectIdeal Qbar y)) (j : ι) (hj : y j ≠ 0) :
    Transcendental (adjoin Qbar (embed2 y)) (y j) := by
  have hE : adjoin Qbar (embed2 y) = adjoin Qbar (Set.range fun i => y i / y j) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨a, b, rfl⟩
      rw [← div_div_div_cancel_right₀ hj]
      exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨b, rfl⟩)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin _ _ ⟨i, j, rfl⟩
  rw [hE, transcendental_adjoin_iff, Algebra.adjoin_range_eq_range_aeval]
  rintro ⟨p, hp0, hp⟩
  apply hp0
  have hc : ∀ k, ∃ G, aeval (fun i => y i / y j) G = (p.coeff k : Ω) := fun k => (p.coeff k).2
  choose G hG using hc
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), aeval (fun i => y i / y j) (G k) * y j ^ k = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, Algebra.smul_def]
    rfl
  ext k
  by_cases hk : k < p.natDegree + 1
  · have := homogeneous_relation_components_zero y hH j hj G _ hsum k hk
    rw [hG] at this
    simpa using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem image_ratios_subset_ratio_field (y : S.ι → Ω) : embed2 (S.map_mem2 y) ⊆ adjoin Qbar (embed2 y) := by
  rintro _ ⟨a, b, rfl⟩
  by_cases h : ∀ i, y i = 0
  · have h0 : ∀ c, S.map_mem2 y c = 0 := by
      intro c
      have hy : y = fun i => (0 : Ω) * y i := funext fun i => by simp [h i]
      have hd : S.d ≠ 0 := by have := S.two_le; omega
      show aeval y (S.F c) = 0
      rw [hy, aeval_smul_of_homogeneous12 _ _ (S.mapFilt c), zero_pow hd, zero_mul]
    rw [h0 a, h0 b, zero_div]
    exact zero_mem _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have e : ∀ c, S.map_mem2 y c = y j ^ S.d * aeval (fun i => y i / y j) (S.F c) := by
      intro c
      rw [← aeval_smul_of_homogeneous12 _ _ (S.mapFilt c),
        show (fun i => y j * (y i / y j)) = y from funext fun i => mul_div_cancel₀ _ hj]
      rfl
    have m : ∀ c, aeval (fun i => y i / y j) (S.F c) ∈ adjoin Qbar (embed2 y) := by
      intro c
      have h1 : aeval (fun i => y i / y j) (S.F c) ∈ Algebra.adjoin Qbar (Set.range fun i => y i / y j) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨_, rfl⟩
      have h2 : Algebra.adjoin Qbar (Set.range fun i => y i / y j) ≤ (adjoin Qbar (embed2 y)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin _ _ ⟨i, j, rfl⟩
      exact h2 h1
    rw [e a, e b, mul_div_mul_left _ _ (pow_ne_zero _ hj)]
    exact div_mem (m a) (m b)

theorem initial_ratio_field_le (u : ℕ) : adjoin Qbar (embed2 (T.w 0)) ≤ adjoin Qbar (embed2 (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ u ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rw [← T.app u]
    exact image_ratios_subset_ratio_field _

theorem isAlgebraic_of_intermediateField_le {K L : IntermediateField Qbar Ω} (h : K ≤ L) {x : Ω} (hx : IsAlgebraic K x) :
    IsAlgebraic L x :=
  IsAlgebraic.tower_top_of_subalgebra_le (A := K.toSubalgebra) (B := L.toSubalgebra) h hx

theorem trdeg_ratio_field (u : ℕ) : Algebra.trdeg Qbar (T.Φ u) = T.t := by
  have hTrdeg6 : Algebra.trdeg Qbar Ω = T.t + 1 := by
    rw [← (T.x_transcendence_basis_of_generators u).cardinalMk_eq_trdeg]
    simp
  obtain ⟨j, hj⟩ : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    have hr : Set.range (T.w u) ⊆ ((⊥ : Submodule Qbar Ω) : Set Ω) := by
      rintro _ ⟨i, rfl⟩
      simp [h i]
    have h0 : T.s u 0 = 0 := by
      have := Submodule.span_le.mpr hr (T.sMemSpan u 0)
      simpa using this
    exact (T.x_transcendence_basis_of_generators u).1.ne_zero 0 h0
  have hE : adjoin Qbar (embed2 (T.w u)) ≤ T.Φ u :=
    adjoin_le_iff.mpr fun x hx => subset_adjoin _ _ (Or.inl hx)
  have hTransDegEq : Transcendental (T.Φ u) (T.w u j) := by
    intro halg
    have hPhiLe : T.Φ u ≤ (algebraicClosure (adjoin Qbar (embed2 (T.w u))) Ω).restrictScalars Qbar := by
      refine adjoin_le_iff.mpr ?_
      rintro x (hx | hx)
      · exact mem_algebraicClosure_iff.mpr
          (isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ hx⟩ : adjoin Qbar (embed2 (T.w u))))
      · exact mem_algebraicClosure_iff.mpr (isAlgebraic_of_intermediateField_le (T.initial_ratio_field_le u) (T.algebraic2 x hx))
    have h1 : IsAlgebraic (algebraicClosure (adjoin Qbar (embed2 (T.w u))) Ω) (T.w u j) :=
      isAlgebraic_of_intermediateField_le hPhiLe halg
    exact coord_transcendental_over_ratios (T.w u) (T.hom u) j hj (h1.restrictScalars _)
  have : FaithfulSMul Qbar (T.Φ u) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Qbar (T.Φ u)).injective
  have : FaithfulSMul (T.Φ u) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (T.Φ u) Ω).injective
  have hAdd2 := _root_.trdeg_add_eq Qbar (T.Φ u) (A := Ω)
  have : Algebra.Transcendental (T.Φ u) Ω := ⟨⟨_, hTransDegEq⟩⟩
  have h1 : 1 ≤ Algebra.trdeg (T.Φ u) Ω := Cardinal.one_le_iff_pos.mpr (_root_.trdeg_pos (T.Φ u) Ω)
  have lower : (T.t : Cardinal) ≤ Algebra.trdeg Qbar (T.Φ u) := by
    have hle := (T.initial_ratio_field_le u).trans hE
    have := _root_.trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    rw [← T.trdeg]
    exact this
  have ha : Algebra.trdeg Qbar (T.Φ u) + 1 ≤ T.t + 1 := by
    rw [← hTrdeg6, ← hAdd2]
    gcongr
  have hlt : Algebra.trdeg Qbar (T.Φ u) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans ha) (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at ha lower ⊢
  norm_cast at ha lower ⊢
  omega
theorem first_coord_ne_zero_of_dual (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have := T.dual u 0 0
  rw [h, map_zero] at this
  simp at this

theorem span_div_coord_mem_ratio_field (u : ℕ) (i : S.ι) (x : Ω) (hx : x ∈ Submodule.span Qbar (Set.range (T.w u))) :
    x / T.w u i ∈ T.Φ u := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact subset_adjoin Qbar _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [add_div]; exact add_mem hy hz
  | smul c y _ hy => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) hy

theorem ratio_field_sup_first_eq_full (u : ℕ) : T.Φ u ⊔ Qbar⟮T.s u 0⟯ = T.fullField u := by
  apply le_antisymm
  · exact sup_le (T.baseField_le_fullField u) (adjoin_simple_le_iff.2 (T.coord_mem_fullField u 0))
  · apply adjoin_le_iff.2
    rintro x (⟨i, rfl⟩ | hz)
    · by_cases hw : T.w u i = 0
      · rw [hw]; exact zero_mem _
      · have h1 := T.span_div_coord_mem_ratio_field u i (T.s u 0) (T.sMemSpan u 0)
        have h2 : T.w u i = (T.s u 0 / T.w u i)⁻¹ * T.s u 0 := by
          field_simp [T.first_coord_ne_zero_of_dual u]
        rw [h2]
        exact mul_mem ((le_sup_left : T.Φ u ≤ _) (inv_mem h1))
          ((le_sup_right : Qbar⟮T.s u 0⟯ ≤ _) (mem_adjoin_simple_self Qbar _))
    · exact (le_sup_left : T.Φ u ≤ _) (subset_adjoin Qbar _ (Or.inr hz))

theorem algebraic_of_first_coord_algebraic (u : ℕ) (h : IsAlgebraic (T.Φ u) (T.s u 0)) : Algebra.IsAlgebraic (T.Φ u) Ω := by
  let K : IntermediateField (T.Φ u) Ω := (T.Φ u)⟮T.s u 0⟯
  have hK : K.restrictScalars Qbar = T.fullField u := by
    rw [← T.ratio_field_sup_first_eq_full u]
    exact IntermediateField.restrictScalars_adjoin_eq_sup Qbar (T.Φ u) {T.s u 0}
  have hle : ∀ b ∈ Algebra.adjoin Qbar (Set.range (T.s u)), b ∈ K := by
    intro b hb
    have : Algebra.adjoin Qbar (Set.range (T.s u)) ≤ (T.fullField u).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact T.coord_mem_fullField u a
    have hb' := this hb
    rw [← hK] at hb'
    exact hb'
  let B := Algebra.adjoin Qbar (Set.range (T.s u))
  let f : B →+* K :=
    { toFun := fun b => ⟨b.1, hle b.1 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra B K := f.toAlgebra
  have : IsScalarTower B K Ω := .of_algebraMap_eq fun _ => rfl
  have hB : Algebra.IsAlgebraic B Ω := (T.x_transcendence_basis_of_generators u).isAlgebraic
  have : Algebra.IsAlgebraic K Ω :=
    ⟨fun x => (hB.isAlgebraic x).extendScalars (fun a b hab => Subtype.ext (show (a : Ω) = b from congrArg (fun k : K => (k : Ω)) hab))⟩
  have : Algebra.IsAlgebraic (T.Φ u) K := isAlgebraic_adjoin_simple h.isIntegral
  exact Algebra.IsAlgebraic.trans (T.Φ u) K Ω

theorem first_coord_transcendental_and_sup (u : ℕ) : Transcendental (T.Φ u) (T.s u 0) ∧ T.Φ u ⊔ Qbar⟮T.s u 0⟯ = T.fullField u := by
  refine ⟨fun h => ?_, T.ratio_field_sup_first_eq_full u⟩
  have := T.algebraic_of_first_coord_algebraic u h
  have : FaithfulSMul Qbar (T.Φ u) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (T.Φ u) Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq Qbar (T.Φ u) (A := Ω)
  rw [trdeg_eq_zero (R := T.Φ u) (A := Ω), add_zero, T.trdeg_ratio_field u, ← (T.x_transcendence_basis_of_generators u).cardinalMk_eq_trdeg,
    Cardinal.mk_fin] at h1
  exact absurd (Nat.cast_injective h1) (by omega)
theorem initial_coord_field_le (u : ℕ) : adjoin Qbar (Set.range (T.w 0)) ≤ adjoin Qbar (Set.range (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rw [← T.app k]
    show (aeval (T.w (k + 1))) (S.F i) ∈ adjoin Qbar (Set.range (T.w (k + 1)))
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem lift_coord_field_eq_basis_field (u : ℕ) : lift (adjoin Qbar (Set.range (T.coordElem2 u))) = adjoin Qbar (Set.range (T.s u)) := by
  rw [lift_adjoin, ← Set.range_comp]
  rfl



theorem restrictScalars_adjoin_eq_full (u : ℕ) : restrictScalars Qbar (adjoin (lift (adjoin Qbar (Set.range (T.coordElem2 u))))
    (Set.range (T.w u) ∪ (T.Z : Set Ω))) = T.fullField u := by
  rw [restrictScalars_adjoin]
  refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset (lift_le _) (subset_adjoin _ _))) ?_
  exact adjoin.mono _ _ _ Set.subset_union_right

theorem finiteDimensional_over_lifted_coords (u : ℕ) : FiniteDimensional (lift (adjoin Qbar (Set.range (T.coordElem2 u))))
    (adjoin (lift (adjoin Qbar (Set.range (T.coordElem2 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω))) := by
  set K := lift (adjoin Qbar (Set.range (T.coordElem2 u))) with hK
  have hKs : K = adjoin Qbar (Set.range (T.s u)) := T.lift_coord_field_eq_basis_field u
  have hw : ∀ i, IsIntegral K (T.w u i) := by
    intro i
    have hle : Algebra.adjoin Qbar (Set.range (T.s u)) ≤ K.toSubalgebra := by
      rw [hKs]; exact algebra_adjoin_le_adjoin _ _
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) (T.integral4 u i)
  have hFinDim : FiniteDimensional K (adjoin K (Set.range (T.w u))) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact hw i
  apply finiteDimensional_adjoin
  rintro x (⟨i, rfl⟩ | hx)
  · exact hw i
  · set E₀ := adjoin K (Set.range (T.w u))
    have hM : (adjoin Qbar (embed2 (T.w 0))).toSubalgebra ≤ (restrictScalars Qbar E₀).toSubalgebra := by
      show adjoin Qbar (embed2 (T.w 0)) ≤ restrictScalars Qbar E₀
      have h1 : adjoin Qbar (Set.range (T.w u)) ≤ restrictScalars Qbar E₀ := by
        rw [restrictScalars_adjoin]; exact adjoin.mono _ _ _ Set.subset_union_right
      have h2 := (T.initial_coord_field_le u).trans h1
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨i, j, rfl⟩
      exact div_mem (h2 (subset_adjoin _ _ ⟨i, rfl⟩)) (h2 (subset_adjoin _ _ ⟨j, rfl⟩))
    have ha : IsAlgebraic E₀ x := (T.algebraic2 x hx).tower_top_of_subalgebra_le hM
    exact isIntegral_trans (R := K) (A := E₀) x (isAlgebraic_iff_isIntegral.mp ha)

theorem full_finiteDimensional_over_coords (u : ℕ) : FiniteDimensional (adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u) := by
  have hmem : ∀ x, x ∈ adjoin (lift (adjoin Qbar (Set.range (T.coordElem2 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ↔
      x ∈ T.fullField u := fun x => by
    have h := SetLike.ext_iff.mp (T.restrictScalars_adjoin_eq_full u) x
    rwa [mem_restrictScalars] at h
  have := T.finiteDimensional_over_lifted_coords u
  let e : adjoin (lift (adjoin Qbar (Set.range (T.coordElem2 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ≃+* T.fullField u :=
    { toFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩, invFun := fun x => ⟨x.1, (hmem x.1).2 x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl,
      map_add' := fun _ _ => rfl }
  exact Module.Finite.of_equiv_equiv (liftAlgEquiv (adjoin Qbar (Set.range (T.coordElem2 u)))).symm.toRingEquiv e
    (RingHom.ext fun _ => rfl)
theorem derivation_zero_of_zero_on_basis (u : ℕ) (E : Derivation Qbar Ω Ω) (hE : ∀ c, E (T.s u c) = 0) (x : Ω) : E x = 0 := by
  classical
  have h0 : ∀ y ∈ Algebra.adjoin Qbar (Set.range (T.s u)), E y = 0 := by
    intro y hy
    have := E.eqOn_adjoin (D2 := 0) (s := Set.range (T.s u)) (by rintro _ ⟨c, rfl⟩; simpa using hE c) hy
    simpa using this
  let E' : Derivation (Algebra.adjoin Qbar (Set.range (T.s u))) Ω Ω :=
    { toFun := E, map_add' := E.map_add,
      map_smul' := fun k y => by
        show E ((k : Ω) * y) = (k : Ω) * E y
        rw [E.leibniz, h0 _ k.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := E.map_one_eq_zero,
      leibniz' := E.leibniz }
  have hEEq : ∀ y, E' y = E y := fun _ => rfl
  have := (T.x_transcendence_basis_of_generators u).isAlgebraic
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Qbar (Set.range (T.s u))) x
  have hex : ∃ n, ∃ q : Polynomial (Algebra.adjoin Qbar (Set.range (T.s u))),
      q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = n := ⟨_, p, hp0, hpx, rfl⟩
  obtain ⟨q, hNeBot9, hqAeval, hqSpec⟩ := Nat.find_spec hex
  have hMinimal : ∀ r : Polynomial (Algebra.adjoin Qbar (Set.range (T.s u))), r ≠ 0 → Polynomial.aeval x r = 0 →
      q.natDegree ≤ r.natDegree := fun r hr hrx => hqSpec ▸ Nat.find_min' hex ⟨r, hr, hrx, rfl⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
  have hIndexWeightEq : q.natDegree ≠ 0 := by
    intro h
    have hAevalZero := hqAeval
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C] at hAevalZero
    have hc : q.coeff 0 = 0 := Subtype.ext hAevalZero
    exact hNeBot9 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
  have hDerivNeZero : Polynomial.derivative q ≠ 0 := fun h =>
    hIndexWeightEq (Polynomial.derivative_eq_zero.1 h)
  have hlt : (Polynomial.derivative q).natDegree < q.natDegree := Polynomial.natDegree_derivative_lt hIndexWeightEq
  have hdx : Polynomial.aeval x (Polynomial.derivative q) ≠ 0 := fun h =>
    absurd (hMinimal _ hDerivNeZero h) (not_le.2 hlt)
  have key := E'.map_aeval q x
  rw [hqAeval, map_zero] at key
  rw [← hEEq]
  exact (smul_eq_zero.1 key.symm).resolve_left hdx

theorem dual_derivations_commute3 (u : ℕ) (a b : Fin (T.t + 1)) (z : Ω) : T.D u a (T.D u b z) = T.D u b (T.D u a z) := by
  have h := T.derivation_zero_of_zero_on_basis u ⁅T.D u a, T.D u b⁆ (fun c => by
    rw [Derivation.commutator_apply, T.dual u b c, T.dual u a c]
    split_ifs <;> simp) z
  rw [Derivation.commutator_apply, sub_eq_zero] at h
  exact h

theorem shiftDerivation_eq_of_perm2 (u : ℕ) {l l' : List (Fin (T.t + 1))} (h : l.Perm l') (g : Ω) : shiftDerivation (T.D u) l g = shiftDerivation (T.D u) l' g := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (T.D u x) ih
  | swap x y l => exact T.dual_derivations_commute3 u y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem derivation_preserves_algebraic_field (K L : IntermediateField Qbar Ω) (hKL : K ≤ L) (D : Derivation Qbar Ω Ω)
    (hD : ∀ y ∈ K, D y ∈ K) (f : Ω) (hf : f ∈ L) (ha : IsAlgebraic K f) : D f ∈ L := by
  have key : ∀ p : Polynomial K, Polynomial.aeval f p ∈ L ∧
      D (Polynomial.aeval f p) - Polynomial.aeval f (Polynomial.derivative p) * D f ∈ L := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by simpa using add_mem hp.1 hq.1, ?_⟩
      have := add_mem hp.2 hq.2
      convert this using 1
      simp only [map_add, Polynomial.derivative_add]
      ring
    | monomial n c =>
      have hc : (c : Ω) ∈ L := hKL c.2
      have hDcMem : D c ∈ L := hKL (hD c c.2)
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
      refine ⟨mul_mem hc (pow_mem hf n), ?_⟩
      have e : D (algebraMap K Ω c * f ^ n) - algebraMap K Ω (c * n) * f ^ (n - 1) * D f = f ^ n * D c := by
        rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
        ring
      rw [e]
      exact mul_mem (pow_mem hf n) hDcMem
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  have hsep : (minpoly K f).Separable := (minpoly.irreducible ha.isIntegral).separable
  have hq := hsep.aeval_derivative_ne_zero (minpoly.aeval K f)
  obtain ⟨-, h2⟩ := key (minpoly K f)
  obtain ⟨h3, -⟩ := key (Polynomial.derivative (minpoly K f))
  rw [minpoly.aeval, map_zero, zero_sub] at h2
  have h4 := neg_mem h2
  rw [neg_neg] at h4
  have h5 : D f = (Polynomial.aeval f (Polynomial.derivative (minpoly K f)))⁻¹ *
      (Polynomial.aeval f (Polynomial.derivative (minpoly K f)) * D f) := by
    field_simp
  rw [h5]
  exact mul_mem (inv_mem h3) h4

theorem derivation_zpow_of_ne_zero (D : Derivation Qbar Ω Ω) (z : Ω) (hz : z ≠ 0) (e : ℤ) :
    D (z ^ e) = (e : Ω) * z ^ e / z * D z := by
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  | negSucc n =>
    rw [zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Int.cast_negSucc, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp
    ring

theorem span_div_mem_of_coord_div_mem (T : OrbitDerivationData S Ω) (u : ℕ) (z : Ω) (hz : ∀ i, T.w u i / z ∈ T.Φ u) (y : Ω)
    (hy : y ∈ Submodule.span Qbar (Set.range (T.w u))) : y / z ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hz i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_div_assoc]
    exact (T.Φ u).smul_mem hx

theorem basis_ratio_field_le (T : OrbitDerivationData S Ω) (u : ℕ) :
    adjoin Qbar (Set.range fun b => T.s u b / T.s u 0) ≤ T.Φ u := by
  rw [adjoin_le_iff]
  rintro _ ⟨b, rfl⟩
  have h1 : ∀ i, T.s u 0 / T.w u i ∈ T.Φ u := fun i =>
    span_div_mem_of_coord_div_mem T u (T.w u i) (fun j => subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)) _ (T.sMemSpan u 0)
  have h2 : ∀ i, T.w u i / T.s u 0 ∈ T.Φ u := fun i => by
    rw [← inv_div]
    exact inv_mem (h1 i)
  exact span_div_mem_of_coord_div_mem T u (T.s u 0) h2 _ (T.sMemSpan u b)

theorem scaled_deriv_mem_basis_ratio_field (T : OrbitDerivationData S Ω) (u : ℕ) (a : Fin (T.t + 1)) (y : Ω)
    (hy : y ∈ adjoin Qbar (Set.range fun b => T.s u b / T.s u 0)) :
    (T.s u 0 • T.D u a) y ∈ adjoin Qbar (Set.range fun b => T.s u b / T.s u 0) := by
  have hs0 : T.s u 0 ≠ 0 := (T.first_coord_transcendental_and_sup u).1.ne_zero
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have e : (T.s u 0 • T.D u a) (T.s u b / T.s u 0) =
        (if a = b then 1 else 0) - T.s u b / T.s u 0 * (if a = 0 then 1 else 0) := by
      rw [Derivation.smul_apply, Derivation.leibniz_div, T.dual, T.dual]
      simp only [smul_eq_mul]
      field_simp
    rw [e]
    refine sub_mem ?_ (mul_mem (subset_adjoin _ _ ⟨b, rfl⟩) ?_)
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
  | algebraMap x =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem subalgebra_le_of_mem_intermediate (K : IntermediateField Qbar Ω) (A : Subalgebra K Ω) (L : IntermediateField Qbar Ω)
    (h : ∀ y ∈ A, y ∈ L) (x : Ω) (hx : Transcendental L x) : Transcendental A x := by
  let i : A →+* L :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact Transcendental.of_ringHom_of_comp_eq i (RingHom.id Ω) hx
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem subalgebra_le_restrictScalars (B : Subalgebra Qbar Ω) (K : IntermediateField Qbar Ω) (A : Subalgebra K Ω)
    (h : ∀ y ∈ B, y ∈ A) (x : Ω) (hx : IsAlgebraic B x) : IsAlgebraic A x := by
  let i : B →+* A :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact hx.ringHom_of_comp_eq i (RingHom.id Ω)
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem transcendental_pair_exchange (K : IntermediateField Qbar Ω) (x y : Ω) (hx : Transcendental K x)
    (hy : Transcendental (Algebra.adjoin K {x}) y) : Transcendental (Algebra.adjoin K {y}) x := by
  have hWitness : AlgebraicIndependent K (fun o : Option Unit => o.elim y (fun _ => x)) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hx, ?_⟩
    rw [Set.range_const]
    exact hy
  have hg : Function.Injective (fun o : Option Unit => o.elim (some ()) (fun _ => none)) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have hw : AlgebraicIndependent K (fun o : Option Unit => o.elim x (fun _ => y)) := by
    convert hWitness.comp _ hg using 1
    funext o
    cases o <;> rfl
  have h2 := (AlgebraicIndependent.option_iff.1 hw).2
  rw [Set.range_const] at h2
  exact h2

theorem ratio_algebraic_over_basis_ratios (T : OrbitDerivationData S Ω) (u : ℕ) (f : Ω) (hf : f ∈ T.Φ u) :
    IsAlgebraic (adjoin Qbar (Set.range fun b => T.s u b / T.s u 0)) f := by
  have hs0 : T.s u 0 ≠ 0 := (T.first_coord_transcendental_and_sup u).1.ne_zero
  have hStep := basis_ratio_field_le T u
  by_contra hTransDegEq
  have hsub : ∀ y ∈ Algebra.adjoin (adjoin Qbar (Set.range fun b => T.s u b / T.s u 0)) {f}, y ∈ T.Φ u := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hf
    | algebraMap r => exact hStep r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hStepAux := transcendental_pair_exchange _ f (T.s u 0) hTransDegEq
    (subalgebra_le_of_mem_intermediate _ _ (T.Φ u) hsub _ (T.first_coord_transcendental_and_sup u).1)
  have hAdjoinProp : ∀ y ∈ Algebra.adjoin Qbar (Set.range (T.s u)),
      y ∈ Algebra.adjoin (adjoin Qbar (Set.range fun b => T.s u b / T.s u 0)) {T.s u 0} := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      have e : T.s u b = algebraMap (adjoin Qbar (Set.range fun b => T.s u b / T.s u 0)) Ω
          ⟨T.s u b / T.s u 0, subset_adjoin _ _ ⟨b, rfl⟩⟩ * T.s u 0 := by
        simp [IntermediateField.algebraMap_apply, div_mul_cancel₀ _ hs0]
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply Qbar (adjoin Qbar (Set.range fun b => T.s u b / T.s u 0)) Ω]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have halg : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range (T.s u))) Ω := (T.x_transcendence_basis_of_generators u).isAlgebraic
  exact hStepAux (subalgebra_le_restrictScalars _ _ _ hAdjoinProp f (halg.isAlgebraic f))

theorem scaledMem_derivation {g : Ω} {e : ℤ} (h : T.scaledMem u g e) (a) : T.scaledMem u (T.D u a g) (e - 1) := by
  have hs0 : T.s u 0 ≠ 0 := (T.first_coord_transcendental_and_sup u).1.ne_zero
  have hf : g / T.s u 0 ^ e ∈ T.Φ u := h
  have hD' : (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) ∈ T.Φ u :=
    derivation_preserves_algebraic_field _ (T.Φ u) (basis_ratio_field_le T u) _ (scaled_deriv_mem_basis_ratio_field T u a) _ hf
      (ratio_algebraic_over_basis_ratios T u _ hf)
  show T.D u a g / T.s u 0 ^ (e - 1) ∈ T.Φ u
  have key : T.D u a g / T.s u 0 ^ (e - 1) = (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) +
      (e : Ω) * (if a = 0 then 1 else 0) * (g / T.s u 0 ^ e) := by
    rw [Derivation.smul_apply, Derivation.leibniz_div, derivation_zpow_of_ne_zero _ _ hs0, T.dual]
    simp only [smul_eq_mul]
    rw [zpow_sub_one₀ hs0]
    have hz : T.s u 0 ^ e ≠ 0 := zpow_ne_zero e hs0
    field_simp
    ring
  rw [key]
  refine add_mem hD' (mul_mem (mul_mem (intCast_mem _ e) ?_) hf)
  split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem homogeneous_eval_div_pow_mem (u : ℕ) (j : S.ι) (P : S.R) (m : ℕ) (hP : P.IsHomogeneous m) :
    aeval (T.w u) P / T.w u j ^ m ∈ T.Φ u := by
  have hr : ∀ i, T.w u i / T.w u j ∈ T.Φ u := fun i =>
    (subset_adjoin Qbar (embed2 (T.w u) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  rw [P.as_sum]
  rw [map_sum, Finset.sum_div]
  refine sum_mem fun α hα => ?_
  have hIndexWeightEq : α.degree = m := by
    have := hP (mem_support_iff.mp hα)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [aeval_monomial, mul_div_assoc]
  refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
  have hp : (α.prod fun i k => T.w u i ^ k) / T.w u j ^ m = α.prod fun i k => (T.w u i / T.w u j) ^ k := by
    have hDegSum : ∑ i ∈ α.support, α i = m := hIndexWeightEq
    rw [← hDegSum, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_pow]
  rw [hp]
  exact prod_mem fun i _ => pow_mem (hr i) _

theorem div_span_mem_of_div_generators {ι : Type} (K : IntermediateField Qbar Ω) (f : ι → Ω) (c y : Ω)
    (hy : y ∈ Submodule.span Qbar (Set.range f)) (hf : ∀ i, f i / c ∈ K) : y / c ∈ K := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_div_assoc]; exact K.smul_mem hx

theorem first_coord_ratio_succ_mem (u : ℕ) (hs : T.s (u + 1) 0 ≠ 0) :
    T.s u 0 / T.s (u + 1) 0 ^ S.d ∈ T.Φ (u + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, T.w (u + 1) j ≠ 0 := by
    by_contra h
    push Not at h
    apply hs
    have h0 := T.sMemSpan (u + 1) 0
    have : Set.range (T.w (u + 1)) ⊆ {0} := by
      rintro _ ⟨i, rfl⟩; exact h i
    have h1 := Submodule.span_mono (R := Qbar) this h0
    simpa using h1
  have h1 : T.s u 0 / T.w (u + 1) j ^ S.d ∈ T.Φ (u + 1) := by
    refine div_span_mem_of_div_generators _ (T.w u) _ _ (T.sMemSpan u 0) fun i => ?_
    have : T.w u i = aeval (T.w (u + 1)) (S.F i) := by
      rw [← T.app u]; rfl
    rw [this]
    exact homogeneous_eval_div_pow_mem T (u + 1) j _ _ (S.mapFilt i)
  have h2 : T.s (u + 1) 0 / T.w (u + 1) j ∈ T.Φ (u + 1) := by
    refine div_span_mem_of_div_generators _ (T.w (u + 1)) _ _ (T.sMemSpan (u + 1) 0) fun i => ?_
    exact (subset_adjoin Qbar (embed2 (T.w (u + 1)) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  have he : T.s u 0 / T.s (u + 1) 0 ^ S.d =
      (T.s u 0 / T.w (u + 1) j ^ S.d) / (T.s (u + 1) 0 / T.w (u + 1) j) ^ S.d := by
    rw [div_pow]
    field_simp
  rw [he]
  exact div_mem h1 (pow_mem h2 _)

theorem first_coord_ratio_iterate_mem (u : ℕ) (hs : ∀ v, T.s v 0 ≠ 0) (J : ℕ) :
    T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
  induction J with
  | zero => simp [div_self (hs u)]
  | succ J ih =>
    have he : T.s u 0 / T.s (u + (J + 1)) 0 ^ (S.d ^ (J + 1)) =
        (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) * (T.s (u + J) 0 / T.s (u + J + 1) 0 ^ S.d) ^ (S.d ^ J) := by
      have h1 := hs (u + J)
      have h2 := hs (u + J + 1)
      rw [← add_assoc, pow_succ, pow_mul', div_pow, ← pow_mul]
      field_simp
    rw [he]
    exact mul_mem (T.baseField_mono (by omega) ih) (pow_mem (first_coord_ratio_succ_mem T (u + J) (hs _)) _)

theorem scaledMem_iterate {g : Ω} {e : ℤ} (h : T.scaledMem u g e) (J : ℕ) : T.scaledMem (u + J) g (S.d ^ J * e) := by
  have hs : ∀ v, T.s v 0 ≠ 0 := fun v => ((T.x_transcendence_basis_of_generators v).1.transcendental 0).ne_zero
  have hx := first_coord_ratio_iterate_mem T u hs J
  have hg : g / T.s u 0 ^ e ∈ T.Φ (u + J) := T.baseField_mono (by omega) h
  have he : g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) =
      g / T.s u 0 ^ e * (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) ^ e := by
    have h1 := hs u
    have h2 := hs (u + J)
    rw [div_zpow, ← zpow_natCast (T.s (u + J) 0) (S.d ^ J), ← zpow_mul]
    push_cast
    field_simp
  show g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) ∈ T.Φ (u + J)
  rw [he]
  exact mul_mem hg (zpow_mem hx e)
theorem span_div_coord_mem_of_ratios (w : S.ι → Ω) (K : IntermediateField Qbar Ω) (hK : embed2 w ⊆ K) (j : S.ι)
    (s : Ω) (hs : s ∈ Submodule.span Qbar (Set.range w)) : s / w j ∈ K := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hK ⟨i, j, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem K c) hx

theorem exists_nonzero_coord_of_span (w : S.ι → Ω) (s : Ω) (hs : s ∈ Submodule.span Qbar (Set.range w))
    (h : s ≠ 0) : ∃ j, w j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  clear h
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hc i
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

theorem coord_div_span_mem_of_ratios (w : S.ι → Ω) (K : IntermediateField Qbar Ω) (hK : embed2 w ⊆ K) (s : Ω)
    (hs : s ∈ Submodule.span Qbar (Set.range w)) (m : ℕ) (P : S.R) (hP : P.IsHomogeneous m) :
    aeval w P / s ^ m ∈ K := by
  rw [aeval_def, eval₂_eq', Finset.sum_div]
  refine sum_mem fun d hd => ?_
  have hdm : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hd)
  by_cases hs0 : s = 0
  · subst hs0
    by_cases hm : m = 0
    · subst hm
      have hDPos14 : ∀ i, d i = 0 := fun i => by
        have := Finset.sum_eq_zero_iff.mp hdm i (Finset.mem_univ i)
        exact this
      have : ∏ i, w i ^ d i = 1 := Finset.prod_eq_one fun i _ => by rw [hDPos14 i, pow_zero]
      rw [this, pow_zero, mul_one, div_one]
      exact IntermediateField.algebraMap_mem K _
    · rw [zero_pow hm, _root_.div_zero]
      exact zero_mem K
  · obtain ⟨j, hj⟩ := exists_nonzero_coord_of_span w s hs hs0
    have hsj := span_div_coord_mem_of_ratios w K hK j s hs
    have h1 : ∏ i, (w i / w j) ^ d i = (∏ i, w i ^ d i) / w j ^ m := by
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum Finset.univ d (w j), hdm]
    have key : (algebraMap Qbar Ω (P.coeff d) * ∏ i, w i ^ d i) / s ^ m =
        algebraMap Qbar Ω (P.coeff d) * (∏ i, (w i / w j) ^ d i) / (s / w j) ^ m := by
      rw [h1, div_pow]
      field_simp
    rw [key]
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem K _) (prod_mem fun i _ => pow_mem (hK ⟨i, j, rfl⟩) _))
      (pow_mem hsj _)

theorem isIntegral_aeval_of_coords (A : Subalgebra Qbar Ω) (w : S.ι → Ω) (hw : ∀ i, IsIntegral A (w i)) (P : S.R) :
    IsIntegral A (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply Qbar A Ω a]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hw i)

theorem homogeneous_eval_scaled_and_integral {P : S.R} (h : P.IsHomogeneous m) : T.scaledMem u (aeval (T.w u) P) m ∧ T.Int u (aeval (T.w u) P) := by
  refine ⟨?_, isIntegral_aeval_of_coords _ (T.w u) (T.integral4 u) P⟩
  unfold scaledMem Φ
  rw [zpow_natCast]
  exact coord_div_span_mem_of_ratios (T.w u) _ (fun x hx => subset_adjoin _ _ (Or.inl hx)) (T.s u 0) (T.sMemSpan u 0) m P h
theorem isIntegral_of_compatible_map (A B : Type) [CommRing A] [CommRing B] [Algebra A Ω] [Algebra B Ω] (f : A →+* B)
    (hf : ∀ a, algebraMap B Ω (f a) = algebraMap A Ω a) {g : Ω} (hg : IsIntegral A g) : IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem mem_valuationSubring_of_integral3 (V : ValuationSubring Ω) {g : Ω} (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hg
  exact y.2

theorem adjoin_subset_valuationSubring (X : Set Ω) (V : ValuationSubring Ω) (hV : Over Qbar V) (hX : X ⊆ V) :
    ∀ x ∈ Algebra.adjoin Qbar X, x ∈ V := by
  intro x hx
  let W : Subalgebra Qbar Ω := { V.toSubring with algebraMap_mem' := hV }
  exact Algebra.adjoin_le (S := W) hX hx

theorem integral_iff_mem_all_valuation_rings (X : Set Ω) (g : Ω) : IsIntegral (Algebra.adjoin Qbar X) g ↔
    ∀ V : ValuationSubring Ω, Over Qbar V → X ⊆ V → g ∈ V := by
  constructor
  · intro hg V hV hX
    apply mem_valuationSubring_of_integral3 V
    let f : Algebra.adjoin Qbar X →+* V :=
      { toFun := fun a => ⟨a.1, adjoin_subset_valuationSubring X V hV hX a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact isIntegral_of_compatible_map _ _ f (fun _ => rfl) hg
  · intro h
    have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap Qbar Ω) ∪ X)) Ω).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      intro V
      exact h V.1 (fun c => V.2 (Or.inl ⟨c, rfl⟩)) (fun x hx => V.2 (Or.inr hx))
    have hI : IsIntegral (Subring.closure (Set.range (algebraMap Qbar Ω) ∪ X)) g := hmem
    have hsub : ∀ x ∈ Subring.closure (Set.range (algebraMap Qbar Ω) ∪ X), x ∈ Algebra.adjoin Qbar X := by
      intro x hx
      rw [← Algebra.adjoin_eq_ring_closure] at hx
      exact hx
    let f : Subring.closure (Set.range (algebraMap Qbar Ω) ∪ X) →+* Algebra.adjoin Qbar X :=
      { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact isIntegral_of_compatible_map _ _ f (fun _ => rfl) hI

theorem basis_subset_iff_coords_subset (u : ℕ) (V : ValuationSubring Ω) (hV : Over Qbar V) :
    Set.range (T.s u) ⊆ V ↔ Set.range (T.w u) ⊆ V := by
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact (integral_iff_mem_all_valuation_rings _ _).mp (T.integral4 u i) V hV h
  · rintro h _ ⟨a, rfl⟩
    exact adjoin_subset_valuationSubring _ V hV h _ (Algebra.span_le_adjoin Qbar _ (T.sMemSpan u a))

theorem coords_subset_iff_succ_subset (u : ℕ) (V : ValuationSubring Ω) (hV : Over Qbar V) :
    Set.range (T.w u) ⊆ V ↔ Set.range (T.w (u + 1)) ⊆ V := by
  constructor
  · intro h
    have happ : ∀ i, aeval (T.w (u + 1)) (S.F i) = T.w u i := fun i => congrFun (T.app u) i
    have hMem133 : ∀ i, T.w (u + 1) (.inl i) ∈ V := by
      have hp := S.pole Ω (T.w (u + 1)) V hV (T.on (u + 1))
      have h1 : maxValuation2 V (fun i => aeval (T.w (u + 1)) (S.F (.inl i))) ≤ 1 :=
        Finset.sup_le fun i _ => (V.valuation_le_one_iff _).mpr (by
          show aeval (T.w (u + 1)) (S.F (.inl i)) ∈ V
          rw [happ]; exact h ⟨_, rfl⟩)
      rw [max_eq_left h1] at hp
      have h2 : max 1 (maxValuation2 V fun i => T.w (u + 1) (.inl i)) ≤ 1 :=
        calc _ ≤ (max 1 (maxValuation2 V fun i => T.w (u + 1) (.inl i))) ^ S.d :=
              le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
          _ = 1 := hp.symm
      intro i
      exact (V.valuation_le_one_iff _).mp ((Finset.le_sup (f := fun i => V.valuation (T.w (u + 1) (.inl i)))
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans h2))
    rintro _ ⟨j, rfl⟩
    rcases j with i | j
    · exact hMem133 i
    · obtain ⟨χ, hχ, hI⟩ := S.integral j
      have h0 := T.on (u + 1) hI
      rw [defectIdeal, RingHom.mem_ker] at h0
      let φ : MvPolynomial (Fin S.n) Qbar →ₐ[Qbar] Algebra.adjoin Qbar (Set.range fun i => T.w (u + 1) (.inl i)) :=
        aeval fun i => ⟨T.w (u + 1) (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
      have hc : ((Algebra.adjoin Qbar (Set.range fun i => T.w (u + 1) (.inl i))).val.comp φ) =
          (aeval (T.w (u + 1))).comp (rename Sum.inl) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ]
      have hint : IsIntegral (Algebra.adjoin Qbar (Set.range fun i => T.w (u + 1) (.inl i))) (T.w (u + 1) (.inr j)) := by
        refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hc' : (algebraMap (Algebra.adjoin Qbar (Set.range fun i => T.w (u + 1) (.inl i))) Ω).comp φ.toRingHom =
            (aeval (T.w (u + 1))).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) Qbar →ₐ[Qbar] _).toRingHom := by
          have := congrArg AlgHom.toRingHom hc
          exact this
        rw [hc']
        have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) Qbar →ₐ[Qbar] _).toRingHom
          (aeval (T.w (u + 1))).toRingHom (X (.inr j))
        convert e.symm.trans h0 using 2
        all_goals simp
      exact (integral_iff_mem_all_valuation_rings _ _).mp hint V hV (by rintro _ ⟨i, rfl⟩; exact hMem133 i)
  · rintro h _ ⟨i, rfl⟩
    rw [← T.app u]
    apply adjoin_subset_valuationSubring _ V hV h
    show aeval (T.w (u + 1)) (S.F i) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem integral_iff_integral_succ (u : ℕ) (g : Ω) : T.Int u g ↔ T.Int (u + 1) g := by
  simp only [OrbitDerivationData.Int]
  rw [integral_iff_mem_all_valuation_rings, integral_iff_mem_all_valuation_rings]
  exact forall_congr' fun V => forall_congr' fun hV => by
    rw [basis_subset_iff_coords_subset T u V hV, basis_subset_iff_coords_subset T (u + 1) V hV, coords_subset_iff_succ_subset T u V hV]

theorem integral_zero_iff_integral (u : ℕ) (g : Ω) : T.Int 0 g ↔ T.Int u g := by
  induction u with
  | zero => rfl
  | succ u ih => exact ih.trans (integral_iff_integral_succ T u g)

theorem integral_iff_integral (u u' : ℕ) (g : Ω) : T.Int u g ↔ T.Int u' g :=
  (integral_zero_iff_integral T u g).symm.trans (integral_zero_iff_integral T u' g)
theorem adjoin_transcendental_fraction_repr {K L : Type} [Field K] [Field L] [Algebra K L] (f : L) (hf : Transcendental K f)
    {g : L} (hg : g ∈ K⟮f⟯) (M : Polynomial (Polynomial K)) (hM : M.Monic)
    (h : M.eval₂ (Polynomial.aeval f).toRingHom g = 0) : ∃ p : Polynomial K, Polynomial.aeval f p = g := by
  let e := RatFunc.algEquivOfTranscendental f hf
  let ι : RatFunc K →+* L := (K⟮f⟯).val.toRingHom.comp (e : RatFunc K →+* K⟮f⟯)
  have hι : ∀ p : Polynomial K, ι (algebraMap _ _ p) = Polynomial.aeval f p := by
    intro p
    simp [ι, e]
  have hIotaInj : Function.Injective ι := ι.injective
  obtain ⟨r, hr⟩ : ∃ r, ι r = g := ⟨e.symm ⟨g, hg⟩, by simp [ι]⟩
  have hcomp : ι.comp (algebraMap (Polynomial K) (RatFunc K)) = (Polynomial.aeval f).toRingHom :=
    RingHom.ext hι
  have hint : IsIntegral (Polynomial K) r := by
    refine ⟨M, hM, hIotaInj ?_⟩
    rw [Polynomial.hom_eval₂, hcomp, hr, map_zero]
    exact h
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨p, by rw [← hι, hp, hr]⟩

theorem polynomial_sub_induction {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] (P : Polynomial K → Prop)
    (h0 : P 0) (hsub : ∀ a b, P a → P b → P (a - b))
    (aeval_smul_of_isHomogeneous25 : ∀ (c : k) a, P a → P (Polynomial.C (algebraMap k K c) * a)) (q : Polynomial K)
    (hq : ∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) (e : ℕ) :
    P (Polynomial.monomial e (q.coeff e)) := by
  classical
  have hAdd2 : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => by
    have := hsub a (0 - b) ha (hsub 0 b h0 hb)
    simpa using this
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K), (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hAdd2 _ _ (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))
  have hReduce17 : ∀ q : Polynomial K, (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) → P q := by
    intro q hP
    simpa using hP 1
  have key : ∀ N (q : Polynomial K), q.natDegree ≤ N →
      (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) →
      ∀ e, P (Polynomial.monomial e (q.coeff e)) := by
    intro N
    induction N with
    | zero =>
      intro q hq hP e
      have hqProp5 : P q := hReduce17 q hP
      rcases Nat.eq_zero_or_pos e with rfl | he
      · have h2 : Polynomial.monomial 0 (q.coeff 0) = q := by
          rw [Polynomial.monomial_zero_left]
          exact (Polynomial.eq_C_of_natDegree_le_zero hq).symm
        rw [h2]; exact hqProp5
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
    | succ N ih =>
      intro q hq hP
      set q' := q.comp (Polynomial.C (algebraMap k K 2) * Polynomial.X) -
        Polynomial.C (algebraMap k K (2 ^ (N + 1))) * q with hq'
      have hCoeffScale : ∀ e, q'.coeff e = (algebraMap k K (2 ^ e - 2 ^ (N + 1))) * q.coeff e := by
        intro e
        simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
        rw [map_sub, map_pow, map_pow, map_ofNat]
        ring
      have hIndexWeightEq : q'.natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro e he
        rw [hCoeffScale]
        rcases Nat.lt_or_ge (N + 1) e with h | h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · have : e = N + 1 := by
            have : N < e := by exact_mod_cast he
            omega
          subst this; simp
      have hP' : ∀ c : k, P (q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X)) := by
        intro c
        have e1 : q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) =
            q.comp (Polynomial.C (algebraMap k K (2 * c)) * Polynomial.X) -
              Polynomial.C (algebraMap k K (2 ^ (N + 1))) *
                q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) := by
          ext n
          simp only [q', Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
          rw [map_mul, mul_pow]
          ring
        rw [e1]
        exact hsub _ _ (hP _) (aeval_smul_of_isHomogeneous25 _ _ (hP c))
      have hMonomialP : ∀ e, e ≤ N → P (Polynomial.monomial e (q.coeff e)) := by
        intro e he
        have hNonzero : (2 : k) ^ e - 2 ^ (N + 1) ≠ 0 := by
          intro h
          have h3 : ((2 ^ e : ℕ) : k) = ((2 ^ (N + 1) : ℕ) : k) := by
            push_cast; exact sub_eq_zero.mp h
          have h4 := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h3)
          omega
        have h1 := aeval_smul_of_isHomogeneous25 ((2 ^ e - 2 ^ (N + 1))⁻¹) _ (ih q' hIndexWeightEq hP' e)
        convert h1 using 1
        rw [Polynomial.C_mul_monomial, hCoeffScale, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hNonzero, map_one, one_mul]
      intro e
      rcases Nat.lt_or_ge (N + 1) e with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
      rcases Nat.lt_or_ge e (N + 1) with h' | h'
      · exact hMonomialP e (by omega)
      have he : e = N + 1 := by omega
      subst he
      have hs := Polynomial.as_sum_range' q (N + 2) (by omega)
      rw [Finset.sum_range_succ] at hs
      have h5 : Polynomial.monomial (N + 1) (q.coeff (N + 1)) =
          q - ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (q.coeff i) := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hs.symm
      rw [h5]
      exact hsub _ _ (hReduce17 q hP) (hsum _ _ fun i hi => hMonomialP i (by simp at hi; omega))
  exact key _ q le_rfl hq e

theorem span_div_orbit_coord_mem {y : Ω} (hy : y ∈ Submodule.span Qbar (Set.range (T.w u))) (i : S.ι) :
    y / T.w u i ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) hx

theorem basis_ratio_mem (a : Fin (T.t + 1)) : T.s u a / T.s u 0 ∈ T.Φ u := by
  by_cases h0 : T.s u 0 = 0
  · simp [h0]
  obtain ⟨i, hi⟩ : ∃ i, T.w u i ≠ 0 := by
    by_contra hNonzero
    push Not at hNonzero
    apply h0
    have hWAux := T.sMemSpan u 0
    have : Set.range (T.w u) ⊆ ({0} : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      exact hNonzero j
    have := Submodule.span_mono (R := Qbar) this hWAux
    simpa using this
  rw [← div_div_div_cancel_right₀ hi]
  exact div_mem (T.span_div_orbit_coord_mem (T.sMemSpan u a) i) (T.span_div_orbit_coord_mem (T.sMemSpan u 0) i)

theorem exists_integral_scaled_decomposition {g : Ω} (hg : g ∈ T.fullField u) (h : T.Int u g) : ∃ c : ℕ →₀ Ω, g = c.sum (fun _ x => x) ∧
    ∀ e, T.Int u (c e) ∧ T.scaledMem u (c e) e := by
  obtain ⟨hTransDegEq, hsup⟩ := T.first_coord_transcendental_and_sup u
  have hS0NeZero : T.s u 0 ≠ 0 := hTransDegEq.ne_zero
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨T.s u a / T.s u 0, T.basis_ratio_mem a⟩
  have hr : ∀ a, (r a : Ω) * T.s u 0 = T.s u a := fun a => div_mul_cancel₀ _ hS0NeZero
  let ψ : MvPolynomial (Fin (T.t + 1)) Qbar →ₐ[Qbar] Polynomial (T.Φ u) :=
    MvPolynomial.aeval (fun a => Polynomial.C (r a) * Polynomial.X)
  have hψ : ((Polynomial.aeval (T.s u 0)).restrictScalars Qbar).comp ψ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [ψ, hr]
  let B := Algebra.adjoin Qbar (Set.range (T.s u))
  let φ : MvPolynomial (Fin (T.t + 1)) Qbar →ₐ[Qbar] B :=
    MvPolynomial.aeval (fun a => ⟨T.s u a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
  have hφ : B.val.comp φ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [φ]
  have hPhiSurj : Function.Surjective φ := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (MvPolynomial.aeval (R := Qbar) (T.s u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact hb
    obtain ⟨P, hP⟩ := hb'
    refine ⟨P, Subtype.ext ?_⟩
    show (φ P : Ω) = b
    rw [← hP, ← hφ]
    rfl
  have hcomp : (Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom = (algebraMap (↥B) Ω).comp φ.toRingHom := by
    apply RingHom.ext
    intro P
    have h1 := congrArg (fun F => F P) hψ
    have h2 := congrArg (fun F => F P) hφ
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1 h2
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, ← h2]
    rfl
  obtain ⟨M0, hM0Spec, hMZeroSpec⟩ := h
  obtain ⟨liftPoly, hLiftMap4, -, hM1⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := φ.toRingHom)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => hPhiSurj _) hM0Spec
  have homogeneousEvaluation : ∀ q : Polynomial (T.Φ u), Polynomial.aeval (T.s u 0) q = g →
      Polynomial.aeval (T.s u 0) (liftPoly.eval₂ ψ.toRingHom q) = 0 := by
    intro q hq
    calc Polynomial.aeval (T.s u 0) (liftPoly.eval₂ ψ.toRingHom q)
        = (Polynomial.aeval (T.s u 0)).toRingHom (liftPoly.eval₂ ψ.toRingHom q) := rfl
      _ = liftPoly.eval₂ ((Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom)
          ((Polynomial.aeval (T.s u 0)).toRingHom q) := Polynomial.hom_eval₂ _ _ _ _
      _ = liftPoly.eval₂ ((algebraMap (↥B) Ω).comp φ.toRingHom) g := by
          rw [hcomp]
          congr 1
      _ = 0 := by
          rw [← Polynomial.eval₂_map, hLiftMap4]
          exact hMZeroSpec
  have hgMem : g ∈ (T.Φ u)⟮T.s u 0⟯ := by
    rw [← IntermediateField.mem_restrictScalars (K := Qbar), restrictScalars_adjoin_eq_sup, hsup]
    exact hg
  have hM2 : (liftPoly.map ψ.toRingHom).eval₂ (Polynomial.aeval (T.s u 0)).toRingHom g = 0 := by
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, hLiftMap4]
    exact hMZeroSpec
  obtain ⟨p, hp⟩ := adjoin_transcendental_fraction_repr (T.s u 0) hTransDegEq hgMem (liftPoly.map ψ.toRingHom) (hM1.map _) hM2
  have hinj : Function.Injective (Polynomial.aeval (R := T.Φ u) (T.s u 0)) :=
    (transcendental_iff_injective).mp hTransDegEq
  have hEvalZero : liftPoly.eval₂ ψ.toRingHom p = 0 := hinj (by rw [homogeneousEvaluation p hp, map_zero])
  let _ : Algebra (MvPolynomial (Fin (T.t + 1)) Qbar) (Polynomial (T.Φ u)) := ψ.toRingHom.toAlgebra
  have hConstIntegral : ∀ c : Qbar, IsIntegral (MvPolynomial (Fin (T.t + 1)) Qbar)
      (p.comp (Polynomial.C (algebraMap Qbar (T.Φ u) c) * Polynomial.X)) := by
    intro c
    let τ : Polynomial (T.Φ u) →+* Polynomial (T.Φ u) :=
      Polynomial.compRingHom (Polynomial.C (algebraMap Qbar (T.Φ u) c) * Polynomial.X)
    let ρ : MvPolynomial (Fin (T.t + 1)) Qbar →ₐ[Qbar] MvPolynomial (Fin (T.t + 1)) Qbar :=
      MvPolynomial.aeval (fun a => MvPolynomial.C c * MvPolynomial.X a)
    have hCompComm : τ.comp ψ.toRingHom = ψ.toRingHom.comp ρ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [τ, ρ, ψ]
      · intro a
        simp [τ, ρ, ψ]
        ring
    refine ⟨liftPoly.map ρ.toRingHom, hM1.map _, ?_⟩
    show Polynomial.eval₂ ψ.toRingHom (τ p) (liftPoly.map ρ.toRingHom) = 0
    rw [Polynomial.eval₂_map, ← hCompComm, ← Polynomial.hom_eval₂, hEvalZero, map_zero]
  have hMonomialIntegral : ∀ e, IsIntegral (MvPolynomial (Fin (T.t + 1)) Qbar) (Polynomial.monomial e (p.coeff e)) := by
    intro e
    refine polynomial_sub_induction (k := Qbar) (fun q => IsIntegral (MvPolynomial (Fin (T.t + 1)) Qbar) q)
      isIntegral_zero (fun a b ha hb => ha.sub hb) ?_ p hConstIntegral e
    intro c a ha
    have hC : Polynomial.C (algebraMap Qbar (T.Φ u) c) =
        algebraMap (MvPolynomial (Fin (T.t + 1)) Qbar) (Polynomial (T.Φ u)) (MvPolynomial.C c) := by
      show _ = ψ (MvPolynomial.C c)
      simp [ψ, Polynomial.algebraMap_apply]
    rw [hC]
    exact isIntegral_algebraMap.mul ha
  refine ⟨Finsupp.onFinset p.support (fun e => (p.coeff e : Ω) * T.s u 0 ^ e) ?_, ?_, ?_⟩
  · intro e he
    rw [Polynomial.mem_support_iff]
    intro h0
    apply he
    simp [h0]
  · rw [Finsupp.onFinset_sum _ (fun _ => rfl), ← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def]
    rfl
  · intro e
    simp only [Finsupp.onFinset_apply]
    constructor
    · obtain ⟨N, hN, hNe⟩ := hMonomialIntegral e
      have hTermZero : N.eval₂ ψ.toRingHom (Polynomial.monomial e (p.coeff e)) = 0 := hNe
      refine ⟨N.map φ.toRingHom, hN.map _, ?_⟩
      have key : (p.coeff e : Ω) * T.s u 0 ^ e =
          (Polynomial.aeval (T.s u 0)).toRingHom (Polynomial.monomial e (p.coeff e)) := by
        simp [Polynomial.aeval_monomial]
      rw [key, Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂, hTermZero, map_zero]
    · show (p.coeff e : Ω) * T.s u 0 ^ e / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
      rw [zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ hS0NeZero)]
      exact (p.coeff e).2
theorem first_coord_ne_zero_of_transcendence (u : ℕ) : T.s u 0 ≠ 0 := (T.first_coord_transcendental_and_sup u).1.ne_zero

theorem scaledMem_mem_fullField (u : ℕ) {g : Ω} {e : ℤ} (h : T.scaledMem u g e) : g ∈ T.fullField u := by
  have hs : T.s u 0 ^ e ≠ 0 := zpow_ne_zero _ (T.first_coord_ne_zero_of_transcendence u)
  have h1 : g / T.s u 0 ^ e ∈ T.fullField u := T.baseField_le_fullField u h
  have h2 : T.s u 0 ^ e ∈ T.fullField u := zpow_mem (T.coord_mem_fullField u 0) e
  have : g = g / T.s u 0 ^ e * T.s u 0 ^ e := (div_mul_cancel₀ g hs).symm
  rw [this]
  exact mul_mem h1 h2

theorem scaledMem_mul (u : ℕ) {g h : Ω} {e f : ℤ} (hg : T.scaledMem u g e) (hh : T.scaledMem u h f) : T.scaledMem u (g * h) (e + f) := by
  unfold scaledMem at *
  rw [zpow_add₀ (T.first_coord_ne_zero_of_transcendence u), mul_div_mul_comm]
  exact mul_mem hg hh

theorem scaledMem_add (u : ℕ) {g h : Ω} {e : ℤ} (hg : T.scaledMem u g e) (hh : T.scaledMem u h e) : T.scaledMem u (g + h) e := by
  unfold scaledMem at *
  rw [add_div]
  exact add_mem hg hh

theorem scaledMem_basis (u : ℕ) (a : Fin (T.t + 1)) : T.scaledMem u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).mp (T.sMemSpan u a)
  have hP : (∑ i, c i • X i : S.R).IsHomogeneous 1 := by
    apply (mem_homogeneousSubmodule _ _).mp
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _))
  have h := (T.homogeneous_eval_scaled_and_integral (u := u) hP).1
  have he : aeval (T.w u) (∑ i, c i • X i : S.R) = T.s u a := by
    rw [← hc, map_sum]
    simp [map_smul, aeval_X]
  rw [he] at h
  exact_mod_cast h

theorem scaledMem_one (u : ℕ) : T.scaledMem u 1 0 := by
  unfold scaledMem
  simp only [zpow_zero, div_one]
  exact one_mem _

theorem scaledMem_basis_pow (u : ℕ) (a : Fin (T.t + 1)) (k : ℕ) : T.scaledMem u (T.s u a ^ k) (k : ℤ) := by
  induction k with
  | zero => simpa using T.scaledMem_one u
  | succ k ih =>
    rw [pow_succ]
    have := T.scaledMem_mul u ih (T.scaledMem_basis u a)
    exact_mod_cast this

theorem scaledMem_eval_monomial (u : ℕ) (α : Fin (T.t + 1) →₀ ℕ) : T.scaledMem u (aeval (T.s u) (monomial α (1 : Qbar))) (α.degree : ℤ) := by
  induction α using Finsupp.induction with
  | zero => simpa using T.scaledMem_one u
  | single_add a k β ha hk ih =>
    have e1 : (monomial (Finsupp.single a k + β) (1 : Qbar) : MvPolynomial (Fin (T.t + 1)) Qbar) =
        monomial (Finsupp.single a k) 1 * monomial β 1 := by rw [monomial_mul_monomial, one_mul]
    rw [e1, map_mul, ← X_pow_eq_monomial, map_pow, aeval_X, map_add, Finsupp.degree_single]
    have := T.scaledMem_mul u (T.scaledMem_basis_pow u a k) ih
    exact_mod_cast this

theorem scaled_sum_eq_zero_imp_each_zero (u : ℕ) (D : Finset ℤ) (x : ℤ → Ω) (hx : ∀ d ∈ D, T.scaledMem u (x d) d) (hs : ∑ d ∈ D, x d = 0) : ∀ d ∈ D, x d = 0 := by
  set s0 := T.s u 0 with hSymbolDef
  have hs0 : s0 ≠ 0 := T.first_coord_ne_zero_of_transcendence u
  set m0 : ℤ := -∑ d ∈ D, |d| with hm0
  have hle : ∀ d ∈ D, m0 ≤ d := by
    intro d hd
    have h1 : |d| ≤ ∑ d ∈ D, |d| := Finset.single_le_sum (f := fun d => |d|) (fun i _ => abs_nonneg i) hd
    have h2 := neg_abs_le d
    linarith
  let φ : ℤ → T.Φ u := fun d => if h : d ∈ D then ⟨x d / s0 ^ d, hx d h⟩ else 0
  have hφ : ∀ d ∈ D, ((φ d : T.Φ u) : Ω) = x d / s0 ^ d := by
    intro d hd
    simp [φ, hd]
  let p : Polynomial (T.Φ u) := ∑ d ∈ D, Polynomial.C (φ d) * Polynomial.X ^ (d - m0).toNat
  have hp : Polynomial.aeval s0 p = 0 := by
    have : Polynomial.aeval s0 p = (∑ d ∈ D, x d) * s0 ^ (-m0) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have h0 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
      have : s0 ^ (d - m0).toNat = s0 ^ (d - m0) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      rw [this, IntermediateField.algebraMap_apply, hφ d hd, sub_eq_add_neg, zpow_add₀ hs0]
      field_simp
    rw [this, hs, zero_mul]
  have hp0 : p = 0 := by
    by_contra hNonzero
    exact (T.first_coord_transcendental_and_sup u).1 ⟨p, hNonzero, hp⟩
  intro d hd
  have hc := congrArg (fun q => Polynomial.coeff q (d - m0).toNat) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d] at hc
  · simp only [ite_true] at hc
    have h1 := hφ d hd
    rw [hc] at h1
    simp only [ZeroMemClass.coe_zero] at h1
    have := (div_eq_zero_iff.mp h1.symm)
    rcases this with h | h
    · exact h
    · exact absurd h (zpow_ne_zero _ hs0)
  · intro b hb hbNe2
    rw [if_neg]
    intro heq
    apply hbNe2
    have h1 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
    have h2 : (0 : ℤ) ≤ b - m0 := by linarith [hle b hb]
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    linarith
  · intro h; exact absurd hd h


theorem map_coord_algebra_eq_basis_algebra (u : ℕ) :
    (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).map (T.fullField u).val = Algebra.adjoin Qbar (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem isIntegral_coord_iff (u : ℕ) (x : T.fullField u) :
    IsIntegral (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) x ↔ T.Int u (x : Ω) := by
  have hmem : ∀ r : Algebra.adjoin Qbar (Set.range (T.coordElem2 u)),
      ((r : T.fullField u) : Ω) ∈ Algebra.adjoin Qbar (Set.range (T.s u)) := by
    intro r
    rw [← T.map_coord_algebra_eq_basis_algebra u]
    exact ⟨r, r.2, rfl⟩
  let f : Algebra.adjoin Qbar (Set.range (T.coordElem2 u)) →+* Algebra.adjoin Qbar (Set.range (T.s u)) :=
    { toFun := fun r => ⟨((r : T.fullField u) : Ω), hmem r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Algebra.adjoin Qbar (Set.range (T.s u)) => (z : Ω)) h
    · intro r
      have hr : (r : Ω) ∈ (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).map (T.fullField u).val := by
        rw [T.map_coord_algebra_eq_basis_algebra u]
        exact r.2
      obtain ⟨a, ha, h⟩ := hr
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  have hcomp : (algebraMap (Algebra.adjoin Qbar (Set.range (T.s u))) Ω).comp f =
      ((T.fullField u).val : T.fullField u →+* Ω).comp (algebraMap (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u)) := by
    ext r
    rfl
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq f ((T.fullField u).val : T.fullField u →+* Ω) hcomp h
  · rintro ⟨p, hp, hx⟩
    let e := RingEquiv.ofBijective f hf
    refine ⟨p.map (e.symm : Algebra.adjoin Qbar (Set.range (T.s u)) →+* Algebra.adjoin Qbar (Set.range (T.coordElem2 u))),
      hp.map _, ?_⟩
    have hCompEq : f.comp (e.symm : Algebra.adjoin Qbar (Set.range (T.s u)) →+* Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) =
        RingHom.id _ := by
      ext r
      exact congrArg Subtype.val (e.apply_symm_apply r)
    have key : ((T.fullField u).val : T.fullField u →+* Ω)
        ((p.map (e.symm : Algebra.adjoin Qbar (Set.range (T.s u)) →+* Algebra.adjoin Qbar (Set.range (T.coordElem2 u)))).eval₂
          (algebraMap (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u)) x) = 0 := by
      rw [Polynomial.hom_eval₂, ← hcomp, Polynomial.eval₂_map, RingHom.comp_assoc, hCompEq, RingHom.comp_id]
      exact hx
    exact ((T.fullField u).val : T.fullField u →+* Ω).injective (by rw [key, map_zero])

open Classical in
theorem exists_finite_scaled_generators (u : ℕ) : ∃ Z : Finset (Ω × ℕ), (∀ p ∈ Z, T.scaledMem u p.1 p.2) ∧ ∀ g ∈ T.fullField u, T.Int u g →
    g ∈ Submodule.span (Algebra.adjoin Qbar (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω) := by
  have := T.full_finiteDimensional_over_coords u
  obtain ⟨coordData, hCoordSpec⟩ := exists_finset_integral_generators (k := Qbar) (T.coordElem2 u)
  have hc : ∀ z : T.fullField u, ∃ c : ℕ →₀ Ω, T.Int u (z : Ω) →
      ((z : Ω) = c.sum (fun _ x => x) ∧ ∀ e, T.Int u (c e) ∧ T.scaledMem u (c e) e) := by
    intro z
    by_cases h : T.Int u (z : Ω)
    · obtain ⟨c, hc1, hRepr10⟩ := T.exists_integral_scaled_decomposition z.2 h
      exact ⟨c, fun _ => ⟨hc1, hRepr10⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hint : ∀ z ∈ coordData, T.Int u (z : Ω) := fun z hz =>
    (T.isIntegral_coord_iff u z).1 ((hCoordSpec z).2 (Submodule.subset_span hz))
  refine ⟨coordData.biUnion (fun z => (c z).support.image (fun e => (c z e, e))), ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨z, hz, e, -, rfl⟩ := hp
    exact ((hc z (hint z hz)).2 e).2
  · have key : ∀ x : T.fullField u, x ∈ Submodule.span (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (coordData : Set (T.fullField u)) →
        (x : Ω) ∈ Submodule.span (Algebra.adjoin Qbar (Set.range (T.s u)))
          (((coordData.biUnion (fun z => (c z).support.image (fun e => (c z e, e)))).image Prod.fst : Finset Ω) : Set Ω) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rw [(hc x (hint x hx)).1, Finsupp.sum]
        refine Submodule.sum_mem _ (fun e he => Submodule.subset_span ?_)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨(c x e, e), ⟨x, hx, e, he, rfl⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hr : ((r : T.fullField u) : Ω) ∈ Algebra.adjoin Qbar (Set.range (T.s u)) := by
          rw [← T.map_coord_algebra_eq_basis_algebra u]
          exact ⟨r, r.2, rfl⟩
        have : ((r • x : T.fullField u) : Ω) =
            (⟨((r : T.fullField u) : Ω), hr⟩ : Algebra.adjoin Qbar (Set.range (T.s u))) • ((x : T.fullField u) : Ω) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hx
    intro g hg hgi
    exact key ⟨g, hg⟩ ((hCoordSpec _).1 ((T.isIntegral_coord_iff u ⟨g, hg⟩).2 hgi))

theorem scaledMem_neg (u : ℕ) {g : Ω} {e : ℤ} (hg : T.scaledMem u g e) : T.scaledMem u (-g) e := by
  unfold scaledMem at *
  rw [neg_div]
  exact neg_mem hg

open Classical in
theorem scaled_span_degree_component (u : ℕ) (Z : Finset (Ω × ℕ)) (hDataZ : ∀ p ∈ Z, T.scaledMem u p.1 p.2) {g : Ω} {e : ℤ} (hg : T.scaledMem u g e)
    (h : g ∈ Submodule.span (Algebra.adjoin Qbar (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω)) :
    g ∈ Submodule.span Qbar {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : Qbar)) * p.1} := by
  let V : ℤ → Submodule Qbar Ω := fun d => Submodule.span Qbar {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ,
    (α.degree : ℤ) + p.2 = d ∧ x = aeval (T.s u) (monomial α (1 : Qbar)) * p.1}
  show g ∈ V e
  have hV : ∀ d, ∀ x ∈ V d, T.scaledMem u x d := by
    intro d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      rw [← hα]
      exact T.scaledMem_mul u (T.scaledMem_eval_monomial u α) (hDataZ p hp)
    | zero =>
      show (0 : Ω) / _ ∈ T.Φ u
      rw [zero_div]
      exact zero_mem _
    | add x y _ _ hx hy => exact T.scaledMem_add u hx hy
    | smul c x _ hx =>
      unfold scaledMem at hx ⊢
      rw [smul_div_assoc]
      exact IntermediateField.smul_mem _ hx
  have hS : ∀ a d, ∀ x ∈ V d, T.s u a * x ∈ V (d + 1) := by
    intro a d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨p, hp, α + Finsupp.single a 1, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]
        push_cast
        omega
      · rw [monomial_add_single, map_mul, map_pow, aeval_X, pow_one]
        ring
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  let W : Submodule Qbar Ω := ⨆ d, V d
  have hMulMem : ∀ a, ∀ x ∈ W, T.s u a * x ∈ W := by
    intro a x hx
    exact Submodule.iSup_induction V (motive := fun x => T.s u a * x ∈ W) hx
      (fun d x hx => Submodule.mem_iSup_of_mem (d + 1) (hS a d x hx)) (by simp)
      (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy)
  have hAdjoinMul : ∀ r ∈ Algebra.adjoin Qbar (Set.range (T.s u)), ∀ x ∈ W, r * x ∈ W := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact hMulMem a
    | algebraMap c =>
      intro x hx
      rw [← Algebra.smul_def]
      exact W.smul_mem c hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [add_mul]
      exact add_mem (hy x hx) (hz x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [mul_assoc]
      exact hy _ (hz x hx)
  have hSpan : ∀ x ∈ Submodule.span (Algebra.adjoin Qbar (Set.range (T.s u)))
      ((Z.image Prod.fst : Finset Ω) : Set Ω), x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      apply Submodule.mem_iSup_of_mem (p.2 : ℤ)
      apply Submodule.subset_span
      exact ⟨p, hp, 0, by simp, by simp⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact hAdjoinMul r r.2 x hx
  have hDecompSum : ∀ x ∈ W, ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧ x = f.sum (fun _ y => y) := by
    intro x hx
    refine Submodule.iSup_induction V (motive := fun x => ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧
      x = f.sum (fun _ y => y)) hx ?_ ?_ ?_
    · intro d x hx
      refine ⟨Finsupp.single d x, fun d' => ?_, by simp [Finsupp.sum_single_index]⟩
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact hx
      · exact zero_mem _
    · exact ⟨0, fun _ => by simp, by simp⟩
    · rintro x y ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
      refine ⟨f + f', fun d => by simpa using add_mem (hf d) (hf' d), ?_⟩
      rw [Finsupp.sum_add_index'] <;> simp
  obtain ⟨f, hf, hfg⟩ := hDecompSum g (hSpan g h)
  have key := T.scaled_sum_eq_zero_imp_each_zero u (insert e f.support) (fun d => f d - if d = e then g else 0) ?_ ?_ e
    (Finset.mem_insert_self _ _)
  · have hfe : f e = g := by simpa [sub_eq_zero] using key
    rw [← hfe]
    exact hf e
  · intro d _
    split_ifs with hd
    · subst hd
      rw [sub_eq_add_neg]
      exact T.scaledMem_add u (hV _ _ (hf _)) (T.scaledMem_neg u hg)
    · rw [sub_zero]
      exact hV _ _ (hf d)
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert e f.support) e (fun _ => g)]
    simp only [Finset.mem_insert_self, ite_true, sub_eq_zero]
    rw [hfg, Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_insert _ _)
      (fun d _ hd => Finsupp.notMem_support_iff.mp hd)).symm

theorem exists_shiftDerivation_linearMap (u : ℕ) (l : List (Fin (T.t + 1))) : ∃ f : Ω →ₗ[Qbar] Ω, ∀ g, f g = shiftDerivation (T.D u) l g := by
  refine ⟨{ toFun := fun g => shiftDerivation (T.D u) l g, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    induction l with
    | nil => simp [shiftDerivation]
    | cons i l ih => simp only [shiftDerivation, List.foldr_cons] at ih ⊢; rw [ih, map_add]
  · intro c x
    induction l with
    | nil => simp [shiftDerivation]
    | cons i l ih => simp only [shiftDerivation, List.foldr_cons, RingHom.id_apply] at ih ⊢; rw [ih, Derivation.map_smul]

theorem shiftDerivation_zero (u : ℕ) (l : List (Fin (T.t + 1))) : shiftDerivation (T.D u) l 0 = 0 := by
  obtain ⟨f, hf⟩ := T.exists_shiftDerivation_linearMap u l
  rw [← hf, map_zero]

theorem submodule_pow_mono_of_one_le2 (M : Submodule Qbar Ω) (hM : 1 ≤ M) {a b : ℕ} (h : a ≤ b) : M ^ a ≤ M ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc M ^ a = M ^ a * 1 := (mul_one _).symm
    _ ≤ M ^ a * M ^ c := mul_le_mul_right (Left.one_le_pow_of_le hM c) _

theorem exists_finite_scaled_integral_space (u : ℕ) (e : ℤ) : ∃ V : Submodule Qbar Ω, FiniteDimensional Qbar V ∧ (e < 0 → V = ⊥) ∧
    ∀ g, T.Int u g → T.scaledMem u g e → g ∈ V := by
  classical
  obtain ⟨Z, hDataZ, hSpan⟩ := T.exists_finite_scaled_generators u
  refine ⟨Submodule.span Qbar {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : Qbar)) * p.1}, ?_, ?_, ?_⟩
  · apply FiniteDimensional.span_of_finite
    let F : Finset (Ω × (Fin (T.t + 1) →₀ ℕ)) := Z.biUnion fun p =>
      ((Finset.univ : Finset (Fin (T.t + 1))).finsuppAntidiag (e - p.2).toNat).image fun α => (p.1, α)
    refine (F.finite_toSet.image fun q => aeval (T.s u) (monomial q.2 (1 : Qbar)) * q.1).subset ?_
    rintro x ⟨p, hp, α, hα, rfl⟩
    refine ⟨(p.1, α), ?_, rfl⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    refine ⟨p, hp, α, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have : α.degree = (e - p.2).toNat := by omega
    rw [← this, Finsupp.degree_eq_sum]
  · intro he
    rw [Submodule.span_eq_bot]
    rintro x ⟨p, -, α, hα, -⟩
    omega
  · intro g hi hh
    exact T.scaled_span_degree_component u Z hDataZ hh (hSpan g (T.scaledMem_mem_fullField u hh) hi)

theorem exists_finite_degree_zero_algebra (u : ℕ) : ∃ Q : Subalgebra Qbar Ω, FiniteDimensional Qbar (Subalgebra.toSubmodule Q) ∧
    ∀ g, T.Int u g → T.scaledMem u g 0 → g ∈ Q := by
  obtain ⟨V, hV, -, hVAux7⟩ := T.exists_finite_scaled_integral_space u 0
  let Q : Subalgebra Qbar Ω := (T.Φ u).toSubalgebra ⊓
    (integralClosure (Algebra.adjoin Qbar (Set.range (T.s u))) Ω).restrictScalars Qbar
  have hQ : ∀ g, g ∈ Q ↔ T.Int u g ∧ T.scaledMem u g 0 := by
    intro g
    simp only [Q, Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, scaledMem, Int,
      zpow_zero, div_one, IntermediateField.mem_toSubalgebra]
    exact and_comm
  refine ⟨Q, ?_, fun g h1 h2 => (hQ g).2 ⟨h1, h2⟩⟩
  exact Submodule.finiteDimensional_of_le (S₂ := V) fun g hg => hVAux7 g ((hQ g).1 hg).1 ((hQ g).1 hg).2

theorem derivative_products_mem_finite_span (u n : ℕ) (Q : Subalgebra Qbar Ω) (hQ : ∀ g, T.Int u g → T.scaledMem u g 0 → g ∈ Q)
    (W : Submodule Qbar Ω) (hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.scaledMem u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → shiftDerivation (T.D u) l g ∈ W)
    (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (hL : ∀ p ∈ L, T.Int u p.2.1 ∧ T.scaledMem u p.2.1 p.2.2)
    (h0 : ∀ p ∈ L, shiftDerivation (T.D u) p.1 p.2.1 ≠ 0) (hb : ∀ p ∈ L, p.1.length ≤ n ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 2 * n) :
    (L.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod ∈
      Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (L.map fun p => p.1.length + p.2.2.toNat).sum := by
  induction L with
  | nil => simpa using Submodule.mul_mem_mul (Subalgebra.one_mem Q) (Submodule.one_le.mp le_sup_left)
  | cons p L ih =>
    have ih' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (fun q hq => h0 q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set k := (L.map fun p => p.1.length + p.2.2.toNat).sum
    have hp := hL p List.mem_cons_self
    have hp0 := h0 p List.mem_cons_self
    have hpb := hb p List.mem_cons_self
    by_cases hc : p.1.length = 0 ∧ p.2.2 = 0
    · have hl : p.1 = [] := List.length_eq_zero_iff.mp hc.1
      have hmem : shiftDerivation (T.D u) p.1 p.2.1 ∈ Q := by
        rw [hl]
        exact hQ _ hp.1 (hc.2 ▸ hp.2)
      have : p.1.length + p.2.2.toNat + k = k := by rw [hc.1, hc.2]; simp
      rw [this]
      have h2 := Submodule.mul_mem_mul (show shiftDerivation (T.D u) p.1 p.2.1 ∈ Subalgebra.toSubmodule Q from hmem) ih'
      rw [← mul_assoc] at h2
      have hMulLe : Subalgebra.toSubmodule Q * Subalgebra.toSubmodule Q ≤ Subalgebra.toSubmodule Q := by
        simpa using Subalgebra.mul_toSubmodule_le Q Q
      exact mul_le_mul_left hMulLe _ h2
    · have hmem : shiftDerivation (T.D u) p.1 p.2.1 ∈ 1 ⊔ W :=
        Submodule.mem_sup_right (hW _ _ _ hp.1 hp.2 hpb.2.1 hpb.1 hpb.2.2)
      have h2 := Submodule.mul_mem_mul hmem ih'
      rw [mul_left_comm, ← pow_succ'] at h2
      have hk : k + 1 ≤ p.1.length + p.2.2.toNat + k := by omega
      exact mul_le_mul_right (submodule_pow_mono_of_one_le2 _ le_sup_left hk) _ h2

theorem sum_lengths_add_degrees_bound (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) =
      (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + 2 * (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [h1, Int.toNat_of_nonneg h2]
    ring

theorem degree_le_sum_degrees (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    ∀ p ∈ L, p.2.2 ≤ (L.map fun p => p.2.2).sum ∧ p.1.length ≤ (L.map fun p => p.1.length).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    intro p hp
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hs : 0 ≤ (L.map fun p => p.2.2).sum :=
      List.sum_nonneg (by simpa using fun c a b hc => h (a, b, c) (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by linarith, by omega⟩
    · have := h1 p hp
      have := h q List.mem_cons_self
      exact ⟨by linarith, by omega⟩

theorem sum_degrees_eq_adjusted_add_lengths (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) :
    (L.map fun p => p.2.2).sum = (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    ring

theorem finiteDimensional_graded_space (u n : ℕ) : FiniteDimensional Qbar (T.A u n) := by
  classical
  choose F hF using fun l => T.exists_shiftDerivation_linearMap u l
  obtain ⟨Q, hQf, hQ⟩ := T.exists_finite_degree_zero_algebra u
  choose V hStructure hVNeg hVAux7 using fun e : ℤ => T.exists_finite_scaled_integral_space u e
  let listSet : Finset (List (Fin (T.t + 1))) := (Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin (T.t + 1))).image List.ofFn
  let W : Submodule Qbar Ω := (Finset.Icc (0 : ℤ) (2 * n) ×ˢ listSet).sup fun q => (V q.1).map (F q.2)
  have hWFG : W.FG := by
    apply Submodule.fg_finset_sup
    intro q _
    exact (Module.Finite.iff_fg.mp (hStructure q.1)).map _
  have hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.scaledMem u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → shiftDerivation (T.D u) l g ∈ W := by
    intro l g e hi hh he hl hLen
    have hq : (e, l) ∈ Finset.Icc (0 : ℤ) (2 * n) ×ˢ listSet := by
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨he, hLen⟩, Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩⟩⟩
    refine Finset.le_sup (f := fun q => (V q.1).map (F q.2)) hq ?_
    rw [← hF]
    exact Submodule.mem_map_of_mem (hVAux7 e g hi hh)
  let M : Submodule Qbar Ω := Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (3 * n)
  have hM : M.FG := (Module.Finite.iff_fg.mp hQf).mul
    (((show (1 : Submodule Qbar Ω).FG from ⟨{1}, by rw [Submodule.one_eq_span]; simp⟩).sup hWFG).pow _)
  have : FiniteDimensional Qbar M := Module.Finite.iff_fg.mpr hM
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rw [A, Submodule.span_le]
  rintro x ⟨L, hL, hlen, hsum, rfl⟩
  by_cases hz : ∃ p ∈ L, shiftDerivation (T.D u) p.1 p.2.1 = 0
  · obtain ⟨p, hp, h0⟩ := hz
    rw [SetLike.mem_coe, List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩)]
    exact zero_mem _
  simp only [not_exists, not_and] at hz
  have hpos : ∀ p ∈ L, 0 ≤ p.2.2 := by
    intro p hp
    by_contra hneg
    have hm := hVAux7 _ _ (hL p hp).1 (hL p hp).2
    rw [hVNeg p.2.2 (by omega), Submodule.mem_bot] at hm
    apply hz p hp
    rw [hm]
    exact T.shiftDerivation_zero u _
  have hS := T.sum_lengths_add_degrees_bound L hpos
  have hE := T.degree_le_sum_degrees L hpos
  have hTAux := T.sum_degrees_eq_adjusted_add_lengths L
  have hlen' : (((L.map fun p => p.1.length).sum : ℕ) : ℤ) ≤ n := by exact_mod_cast hlen
  have hmem := T.derivative_products_mem_finite_span u n Q hQ W hW L hL hz (fun p hp => by
    have hEp := hE p hp
    have hpp := hpos p hp
    refine ⟨le_trans hEp.2 hlen, hpp, ?_⟩
    linarith [hEp.1])
  refine mul_le_mul_right (submodule_pow_mono_of_one_le2 _ le_sup_left ?_) _ hmem
  have : (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) ≤ 3 * n := by
    rw [hS, hsum]
    linarith
  omega
theorem first_basis_ne_zero2 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have h1 := T.dual u 0 0
  rw [h, map_zero] at h1
  simp at h1

theorem exists_scaledMem_submodule (u : ℕ) (m : ℤ) : ∃ p : Submodule Qbar Ω, ∀ g, g ∈ p ↔ T.scaledMem u g m :=
  ⟨(T.Φ u).toSubalgebra.toSubmodule.comap (LinearMap.mulRight Qbar (T.s u 0 ^ m)⁻¹), fun g => by
    simp [OrbitDerivationData.scaledMem, div_eq_mul_inv]⟩

theorem scaledMem_shiftDerivation (u : ℕ) (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ) (h : T.scaledMem u g e) :
    T.scaledMem u (shiftDerivation (T.D u) l g) (e - l.length) := by
  induction l with
  | nil => simpa [shiftDerivation] using h
  | cons a l ih =>
    show T.scaledMem u (T.D u a (shiftDerivation (T.D u) l g)) (e - ((a :: l).length : ℤ))
    have h2 := T.scaledMem_derivation ih a
    rw [List.length_cons, Nat.cast_succ, ← sub_sub]
    exact h2

theorem scaled_product_add_degrees (u : ℕ) (a b : Ω) (e f : ℤ) (ha : T.scaledMem u a e) (hb : T.scaledMem u b f) :
    T.scaledMem u (a * b) (e + f) := by
  unfold OrbitDerivationData.scaledMem at *
  rw [zpow_add₀ (T.first_basis_ne_zero2 u), ← div_mul_div_comm]
  exact mul_mem ha hb

theorem scaledMem_derivative_product (u : ℕ) (L : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L, T.scaledMem u p.2.1 p.2.2) :
    T.scaledMem u (L.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum := by
  induction L with
  | nil => simp [OrbitDerivationData.scaledMem, one_mem]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact T.scaled_product_add_degrees u _ _ _ _ (T.scaledMem_shiftDerivation u p.1 p.2.1 p.2.2 (hL p (by simp)))
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

theorem mul_le_add_degree (u n m : ℕ) : T.A u n * T.A u m ≤ T.A u (n + m) := by
  unfold OrbitDerivationData.A
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ⟨L, hL, hl, hs, rfl⟩, b, ⟨M, hM, hm, hs', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨L ++ M, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    exacts [hL p hp, hM p hp]
  · simp only [List.map_append, List.sum_append]
    omega
  · simp only [List.map_append, List.sum_append]
    omega
  · simp [List.map_append, List.prod_append]
theorem scaledMem_of_mem_graded_space {g : Ω} (h : g ∈ T.A u n) : T.scaledMem u g n := by
  obtain ⟨p, hp⟩ := T.exists_scaledMem_submodule u n
  rw [← hp]
  unfold OrbitDerivationData.A at h
  refine Submodule.span_le.mpr ?_ h
  rintro x ⟨L, hL, -, hsum, rfl⟩
  rw [SetLike.mem_coe, hp, ← hsum]
  exact T.scaledMem_derivative_product u L fun q hq => (hL q hq).2
theorem mem_of_integral_of_scaled_mem {g : Ω} (h : T.Int u g) (h' : T.scaledMem u g n) : g ∈ T.A u n := by
  unfold OrbitDerivationData.A
  refine Submodule.subset_span ⟨[(([] : List (Fin (T.t + 1))), g, (n : ℤ))], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨h, h'⟩
  · simp
  · simp
  · simp [shiftDerivation]
theorem nat_scaled_sum_zero_imp_each_zero (F : Finset ℕ) (d : ℕ → Ω) (hd : ∀ e ∈ F, T.scaledMem u (d e) e)
    (hs : ∑ e ∈ F, d e = 0) : ∀ e ∈ F, d e = 0 := by
  classical
  intro e he
  have h0 : T.s u 0 ≠ 0 := by
    intro h0
    apply (T.first_coord_transcendental_and_sup u).1
    rw [h0]
    exact isAlgebraic_zero
  let φ : ℕ → T.Φ u := fun e => if h : e ∈ F then ⟨d e / T.s u 0 ^ (e : ℤ), hd e h⟩ else 0
  let p : Polynomial (T.Φ u) := ∑ e ∈ F, Polynomial.monomial e (φ e)
  have hp : Polynomial.aeval (T.s u 0) p = 0 := by
    simp only [p, map_sum, Polynomial.aeval_monomial]
    rw [← hs]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [φ, hb, ↓reduceDIte, zpow_natCast]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hp0 : p = 0 := by
    by_contra hNonzero
    exact (T.first_coord_transcendental_and_sup u).1 ⟨p, hNonzero, hp⟩
  have hc : p.coeff e = φ e := by
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he]
  have h2 : ((φ e : T.Φ u) : Ω) = 0 := by
    rw [← hc, hp0, Polynomial.coeff_zero]
    rfl
  simp only [φ, he, ↓reduceDIte] at h2
  calc d e = d e / T.s u 0 ^ (e : ℤ) * T.s u 0 ^ (e : ℤ) := (div_mul_cancel₀ _ (zpow_ne_zero _ h0)).symm
    _ = 0 := by rw [h2, zero_mul]

theorem ratio_as_integral_scaled_fraction {g : Ω} (h : g ∈ T.Φ u) : ∃ (n : ℕ) (a b : Ω), T.Int u a ∧ T.scaledMem u a n ∧ T.Int u b ∧ T.scaledMem u b n ∧
    b ≠ 0 ∧ g = a / b := by
  classical
  have hB := T.x_transcendence_basis_of_generators u
  have := hB.isAlgebraic
  obtain ⟨y, hy0, hyi⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Qbar (Set.range (T.s u))) g).exists_integral_multiple
  have hyMemField : (y : Ω) ∈ T.fullField u := by
    have hle : Algebra.adjoin Qbar (Set.range (T.s u)) ≤ (T.fullField u).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      exact T.coord_mem_fullField u a
    exact hle y.2
  have hgMemField : g ∈ T.fullField u := T.baseField_le_fullField u h
  have hyI : T.Int u (y : Ω) := isIntegral_algebraMap (x := y)
  have hProductIntegral : T.Int u ((y : Ω) * g) := by
    have := hyi
    rwa [Subalgebra.smul_def] at this
  obtain ⟨c1, hc1, hc1Spec⟩ := T.exists_integral_scaled_decomposition hyMemField hyI
  obtain ⟨c2, hRepr10, hc2Spec⟩ := T.exists_integral_scaled_decomposition (mul_mem hyMemField hgMemField) hProductIntegral
  let F := c1.support ∪ c2.support
  have e1 : (y : Ω) = ∑ e ∈ F, c1 e := by
    rw [hc1, Finsupp.sum_of_support_subset c1 Finset.subset_union_left _ (fun _ _ => rfl)]
  have e2 : (y : Ω) * g = ∑ e ∈ F, c2 e := by
    rw [hRepr10, Finsupp.sum_of_support_subset c2 Finset.subset_union_right _ (fun _ _ => rfl)]
  have hsum : ∑ e ∈ F, (c2 e - c1 e * g) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← e1, ← e2, sub_self]
  have hz := T.nat_scaled_sum_zero_imp_each_zero F (fun e => c2 e - c1 e * g) (fun e _ => by
    show (c2 e - c1 e * g) / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
    rw [sub_div, mul_div_right_comm]
    exact sub_mem (hc2Spec e).2 (mul_mem (hc1Spec e).2 h)) hsum
  have hy' : (y : Ω) ≠ 0 := fun h' => hy0 (Subtype.ext h')
  have hc1NeZero : c1 ≠ 0 := by
    rintro rfl
    apply hy'
    rw [hc1]
    simp
  obtain ⟨e, he⟩ := Finsupp.ne_iff.mp hc1NeZero
  have hOneLeE4 : c1 e ≠ 0 := by simpa using he
  have heF : e ∈ F := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hOneLeE4)
  have hce : c2 e = c1 e * g := sub_eq_zero.mp (hz e heF)
  refine ⟨e, c2 e, c1 e, (hc2Spec e).1, (hc2Spec e).2, (hc1Spec e).1, (hc1Spec e).2, hOneLeE4, ?_⟩
  rw [hce, mul_div_cancel_left₀ _ hOneLeE4]
theorem derivation_zero_on_adjoin3 (X : Set Ω) (D : Derivation Qbar Ω Ω) (hD : ∀ x ∈ X, D x = 0) :
    ∀ x ∈ adjoin Qbar X, D x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem derivation_adjoin_mem_field (X : Set Ω) (F : IntermediateField Qbar Ω) (hSubset54 : X ⊆ F) (D : Derivation Qbar Ω Ω)
    (hD : ∀ x ∈ X, D x ∈ F) : ∀ x ∈ adjoin Qbar X, D x ∈ F := by
  have hle : adjoin Qbar X ≤ F := adjoin_le_iff.mpr hSubset54
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (hle hx)) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (hle hx) ihy) (mul_mem (hle hy) ihx)

theorem derivation_aeval_coeff_mem (K F : IntermediateField Qbar Ω) (D : Derivation Qbar Ω Ω)
    (hK : ∀ x ∈ K, D x ∈ F) (x : Ω) (hx : x ∈ F) (p : Polynomial K) :
    D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := add_mem hp hq
    simp only [map_add, Polynomial.derivative_add]
    convert h using 1
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) ∈ F := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    convert mul_mem (pow_mem hx n) ha using 1
    ring

theorem derivation_aeval_of_zero_on_field (K : IntermediateField Qbar Ω) (D : Derivation Qbar Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) (p : Polynomial K) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) = 0 := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, ha]
    ring

theorem polynomial_aeval_mem_field (K F : IntermediateField Qbar Ω) (hLe38 : K ≤ F) (x : Ω) (hx : x ∈ F)
    (p : Polynomial K) : Polynomial.aeval x p ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hLe38 (by simp)) (pow_mem hx n)

theorem minpoly_derivative_eval_ne_zero (K : IntermediateField Qbar Ω) (hA : Algebra.IsAlgebraic K Ω) (x : Ω) :
    Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have := hA
  have : Algebra.IsSeparable K Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)

theorem derivation_zero_of_algebraic2 (K : IntermediateField Qbar Ω) (hA : Algebra.IsAlgebraic K Ω) (D : Derivation Qbar Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) : D x = 0 := by
  have h := derivation_aeval_of_zero_on_field K D hK x (minpoly K x)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (minpoly_derivative_eval_ne_zero K hA x)

theorem derivation_mem_of_algebraic2 (K F : IntermediateField Qbar Ω) (hLe38 : K ≤ F) (hA : Algebra.IsAlgebraic K Ω)
    (D : Derivation Qbar Ω Ω) (hK : ∀ x ∈ K, D x ∈ F) : ∀ x ∈ F, D x ∈ F := by
  intro x hx
  have h := derivation_aeval_coeff_mem K F D hK x hx (minpoly K x)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at h
  have hq := polynomial_aeval_mem_field K F hLe38 x hx (Polynomial.derivative (minpoly K x))
  have hNonzero := minpoly_derivative_eval_ne_zero K hA x
  have e : D x = (Polynomial.aeval x (Polynomial.derivative (minpoly K x)))⁻¹ *
      (Polynomial.aeval x (Polynomial.derivative (minpoly K x)) * D x) := by
    rw [← mul_assoc, inv_mul_cancel₀ hNonzero, one_mul]
  rw [e]
  exact mul_mem (inv_mem hq) h

theorem sum_derivations_apply6 (ι : Type) (s : Finset ι) (f : ι → Derivation Qbar Ω Ω) (y : Ω) :
    (∑ c ∈ s, f c) y = ∑ c ∈ s, f c y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem dual_derivation_change_of_basis (u v : ℕ) (a : Fin (T.t + 1)) (x : Ω) :
    T.D u a x = ∑ c, T.D u a (T.s v c) * T.D v c x := by
  let E : Derivation Qbar Ω Ω := T.D u a - ∑ c, (T.D u a (T.s v c)) • T.D v c
  have hE : ∀ y, E y = T.D u a y - ∑ c, T.D u a (T.s v c) * T.D v c y := by
    intro y
    simp only [E, Derivation.sub_apply, sum_derivations_apply6, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ y ∈ Set.range (T.s v), E y = 0 := by
    rintro _ ⟨c', rfl⟩
    rw [hE]
    simp [T.dual]
  have h1 := derivation_zero_on_adjoin3 (Set.range (T.s v)) E h0
  have h2 := derivation_zero_of_algebraic2 _ (T.x_transcendence_basis_of_generators v).isAlgebraic_field E h1 x
  rw [hE, sub_eq_zero] at h2
  exact h2

theorem dual_derivation_mem_fullField (v : ℕ) (c : Fin (T.t + 1)) (x : Ω) (hx : x ∈ T.fullField v) : T.D v c x ∈ T.fullField v := by
  have hsub : Set.range (T.s v) ⊆ (T.fullField v : Set Ω) := by
    rintro _ ⟨c', rfl⟩
    exact T.coord_mem_fullField v c'
  have hLe38 : adjoin Qbar (Set.range (T.s v)) ≤ T.fullField v := adjoin_le_iff.mpr hsub
  refine derivation_mem_of_algebraic2 _ _ hLe38 (T.x_transcendence_basis_of_generators v).isAlgebraic_field (T.D v c) ?_ x hx
  refine derivation_adjoin_mem_field _ _ hsub (T.D v c) ?_
  rintro _ ⟨c', rfl⟩
  rw [T.dual]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem derivative_span_mem_congr (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hm : m = m') (hk : k = k')
    (hx : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  subst hm; subst hk; exact hx

theorem derivative_span_mono_length (v : ℕ) (m : ℤ) (k k' : ℕ) (h : k ≤ k') : Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} ≤ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.span_mono
  rintro x ⟨L, h1, h2, h3, h4⟩
  exact ⟨L, h1, h2.trans h, h3, h4⟩

theorem derivative_product_append (v : ℕ) (L1 L2 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) (hL' : ∀ p ∈ L2, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) :
    (L1.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod * (L2.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod ∈
      Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + (L2.map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (L2.map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hL p h
    · exact hL' p h
  · simp only [List.map_append, List.sum_append, le_refl]
  · simp only [List.map_append, List.sum_append]
  · simp only [List.map_append, List.prod_append]

theorem mul_mem_derivative_span (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x y : Ω) (hx : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod})
    (hy : y ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) : x * y ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + k') ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + m') ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
      obtain ⟨L', hLPrime, h2', hLAux, rfl⟩ := hy'
      have h4 := derivative_product_append T v L L' h1 hLPrime
      have h5 := derivative_span_mem_congr T v _ (m + m') _ _ _ (by rw [h3, hLAux]) rfl h4
      exact derivative_span_mono_length T v (m + m') _ (k + k') (Nat.add_le_add h2 h2') h5
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

theorem one_mem_derivative_span (v : ℕ) : (1 : Ω) ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  exact ⟨[], by simp, by simp, by simp, by simp⟩

theorem shiftDerivation_mem_derivative_span (v : ℕ) (l : List (Fin (T.t + 1))) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.scaledMem v f e) :
    shiftDerivation (T.D v) l f ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l.length ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e - (l.length : ℤ)) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨[(l, f, e)], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hI, hH⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, le_refl]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem deriv_product_mem_derivative_span (v : ℕ) (c : Fin (T.t + 1)) (L1 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) :
    T.D v c (L1.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod ∈
      Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Derivation.leibniz]
    apply add_mem
    · have h1 := shiftDerivation_mem_derivative_span T v p.1 p.2.1 p.2.2 hp.1 hp.2
      have := mul_mem_derivative_span T v (p.2.2 - (p.1.length : ℤ)) ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1)
        p.1.length ((L1.map fun p => p.1.length).sum + 1) _ _ h1 ih'
      rw [smul_eq_mul]
      refine derivative_span_mem_congr T v _ _ _ _ _ ?_ ?_ this
      · ring
      · omega
    · have hg : T.D v c (shiftDerivation (T.D v) p.1 p.2.1) * (L1.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod ∈
          Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
        apply Submodule.subset_span
        refine ⟨(c :: p.1, p.2.1, p.2.2) :: L1, ?_, le_rfl, rfl, rfl⟩
        intro q hq
        rcases List.mem_cons.mp hq with h | h
        · subst h; exact hp
        · exact hL q (by simp [h])
      rw [smul_eq_mul, mul_comm]
      refine derivative_span_mem_congr T v _ _ _ _ _ ?_ ?_ hg
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; ring
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem deriv_mem_derivative_span (v : ℕ) (c : Fin (T.t + 1)) (m : ℤ) (k : ℕ) (x : Ω) (hx : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) :
    T.D v c x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m - 1) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
    have := deriv_product_mem_derivative_span T v c L h1
    exact derivative_span_mono_length T v (m - 1) _ _ (by omega) (derivative_span_mem_congr T v _ (m - 1) _ _ _ (by rw [h3]) rfl this)
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r x _ h => rw [Derivation.map_smul]; exact Submodule.smul_mem _ r h

theorem pow_mem_derivative_span (v : ℕ) (m : ℤ) (k : ℕ) (x : Ω) (n : ℕ) (hx : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) :
    x ^ n ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (n * k) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n * m) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact derivative_span_mem_congr T v 0 _ 0 _ 1 (by simp) (by simp) (one_mem_derivative_span T v)
  | succ n ih =>
    rw [pow_succ]
    refine derivative_span_mem_congr T v _ _ _ _ _ ?_ ?_ (mul_mem_derivative_span T v (n * m) m (n * k) k _ _ ih hx)
    · push_cast; ring
    · ring

theorem prod_mem_derivative_span (v : ℕ) (ι : Type) (s : Finset ι) (f : ι → Ω) (δ : ι → ℤ) (len : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (δ i) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) :
    (∏ i ∈ s, f i) ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (∑ i ∈ s, len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (∑ i ∈ s, δ i) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact derivative_span_mem_congr T v 0 _ 0 _ 1 (by simp) (by simp) (one_mem_derivative_span T v)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact mul_mem_derivative_span T v (δ i) (∑ i ∈ s, δ i) (len i) (∑ i ∈ s, len i) _ _ (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem det_mem_derivative_span (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) : N.det ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  have hp := prod_mem_derivative_span T v (Fin (T.t + 1)) Finset.univ (fun i => N (σ i) i) (fun _ => δ) (fun _ => 1)
    (fun i _ => h (σ i) i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  rw [Units.smul_def]
  exact zsmul_mem hp _

theorem adjugate_mem_derivative_span (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) (a c : Fin (T.t + 1)) :
    N.adjugate a c ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  set i0 := σ.symm c with hInvNonneg4
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have h1 : (N.updateRow c (Pi.single a 1)) (σ i0) i0 ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
    have hs : σ i0 = c := by simp [hInvNonneg4]
    rw [hs, Matrix.updateRow_self]
    by_cases ha : i0 = a
    · subst ha; simpa using one_mem_derivative_span T v
    · rw [Pi.single_eq_of_ne ha]; exact zero_mem _
  have hp := prod_mem_derivative_span T v (Fin (T.t + 1)) (Finset.univ.erase i0)
    (fun i => (N.updateRow c (Pi.single a 1)) (σ i) i) (fun _ => δ) (fun _ => 1) (fun i hi => by
      have hNonzero : σ i ≠ c := by
        intro hc; apply (Finset.mem_erase.1 hi).1; rw [hInvNonneg4, ← hc]; simp
      simp only [Matrix.updateRow_ne hNonzero]; exact h (σ i) i)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  have := mul_mem_derivative_span T v 0 _ 0 _ _ _ h1 hp
  simpa using this

theorem derivative_span_change_bounds (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hx : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) (hm : m = m')
    (hk : k = k') : x ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  subst hm hk; exact hx

theorem scaled_deriv_change_mem_span (u v : ℕ) (hcNe7 : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, hcNe7 * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : hcNe7 ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) (a : Fin (T.t + 1)) (k : ℕ) (y : Ω) (m : ℤ) (l : ℕ)
    (hy : hcNe7 ^ (2 * k) * y ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) :
    hcNe7 ^ (2 * k + 2) * T.D u a y ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  have key : hcNe7 ^ (2 * k + 2) * T.D u a y = hcNe7 * (hcNe7 * T.D u a (hcNe7 ^ (2 * k) * y)) -
      ((2 * k : ℕ) : Ω) * ((hcNe7 ^ (2 * k) * y) * (hcNe7 * T.D u a hcNe7)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rcases k with _ | k
    · simp; ring
    · simp only [smul_eq_mul, nsmul_eq_mul]
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
  rw [key, hrel a, hrel a]
  apply sub_mem
  · refine T.derivative_span_change_bounds v (((T.t + 1 : ℕ) * δ) + ((T.t : ℕ) * δ + (m - 1))) _ ((T.t + 1) + (T.t + (l + 1))) _ _ ?_ ?_ ?_
    · apply T.mul_mem_derivative_span v _ _ _ _ _ _ hj0
      apply Submodule.sum_mem
      intro c _
      exact T.mul_mem_derivative_span v _ _ _ _ _ _ (hA a c) (T.deriv_mem_derivative_span v c _ _ _ hy)
    · push_cast; ring
    · ring
  · have h1 : hcNe7 ^ (2 * k) * y * ∑ c, A a c * T.D v c hcNe7 ∈
        Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (T.t + (T.t + 1 + 1))) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + ((T.t : ℕ) * δ + ((T.t + 1 : ℕ) * δ - 1))) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
      apply T.mul_mem_derivative_span v _ _ _ _ _ _ hy
      apply Submodule.sum_mem
      intro c _
      exact T.mul_mem_derivative_span v _ _ _ _ _ _ (hA a c) (T.deriv_mem_derivative_span v c _ _ _ hj0)
    have h2 := nsmul_mem h1 (2 * k)
    rw [nsmul_eq_mul] at h2
    refine T.derivative_span_change_bounds v _ _ _ _ _ h2 ?_ ?_
    · push_cast; ring
    · ring

theorem scaled_iterated_deriv_change_mem_span (u v : ℕ) (hcNe7 : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, hcNe7 * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : hcNe7 ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.scaledMem v f e) (l : List (Fin (T.t + 1))) :
    hcNe7 ^ (2 * l.length) * shiftDerivation (T.D u) l f ∈
      Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l.length * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e + (l.length : ℤ) * (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  induction l with
  | nil =>
    have h := T.shiftDerivation_mem_derivative_span v [] f e hI hH
    have e1 : hcNe7 ^ (2 * ([] : List (Fin (T.t + 1))).length) * shiftDerivation (T.D u) [] f = shiftDerivation (T.D v) [] f := by
      simp [shiftDerivation]
    rw [e1]
    refine T.derivative_span_change_bounds v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons a l ih =>
    have h := T.scaled_deriv_change_mem_span u v hcNe7 A δ hrel hj0 hA a l.length _ _ _ ih
    have e1 : hcNe7 ^ (2 * (a :: l).length) * shiftDerivation (T.D u) (a :: l) f =
        hcNe7 ^ (2 * l.length + 2) * T.D u a (shiftDerivation (T.D u) l f) := by
      rw [List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring]; rfl
    rw [e1]
    refine T.derivative_span_change_bounds v _ _ _ _ _ h ?_ ?_
    · rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons]; ring

theorem scaled_product_change_mem_span (u v : ℕ) (hcNe7 : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, hcNe7 * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : hcNe7 ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}) (Dg : ℤ) (hI : ∀ f, T.Int u f → T.Int v f)
    (hH : ∀ f e, T.scaledMem u f e → T.scaledMem v f (Dg * e)) (listSet : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ listSet, T.Int u p.2.1 ∧ T.scaledMem u p.2.1 p.2.2) :
    hcNe7 ^ (2 * (listSet.map fun p => p.1.length).sum) * (listSet.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod ∈
      Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((listSet.map fun p => p.1.length).sum * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (Dg * (listSet.map fun p => p.2.2 - (p.1.length : ℤ)).sum + ((listSet.map fun p => p.1.length).sum : ℤ) * (Dg + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1))) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
  induction listSet with
  | nil =>
    have h := T.one_mem_derivative_span v
    have e1 : hcNe7 ^ (2 * (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => p.1.length).sum) *
        (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod = 1 := by simp
    rw [e1]
    refine T.derivative_span_change_bounds v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons p listSet ih =>
    have h1 := T.scaled_iterated_deriv_change_mem_span u v hcNe7 A δ hrel hj0 hA p.2.1 (Dg * p.2.2) (hI _ (hL p (by simp)).1)
      (hH _ _ (hL p (by simp)).2) p.1
    have h2 := ih (fun q hq => hL q (by simp [hq]))
    have h3 := T.mul_mem_derivative_span v _ _ _ _ _ _ h1 h2
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [show hcNe7 ^ (2 * (p.1.length + (listSet.map fun p => p.1.length).sum)) *
        (shiftDerivation (T.D u) p.1 p.2.1 * (listSet.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod) =
        (hcNe7 ^ (2 * p.1.length) * shiftDerivation (T.D u) p.1 p.2.1) *
        (hcNe7 ^ (2 * (listSet.map fun p => p.1.length).sum) * (listSet.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod) by
      rw [mul_add, pow_add]; ring]
    refine T.derivative_span_change_bounds v _ _ _ _ _ h3 ?_ ?_
    · push_cast; ring
    · ring

theorem basis_integral_and_scaled (u : ℕ) (a : Fin (T.t + 1)) : T.Int u (T.s u a) ∧ T.scaledMem u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 (T.sMemSpan u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (c i) i)
  have h := T.homogeneous_eval_scaled_and_integral (u := u) hP
  have e1 : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [Algebra.smul_def]
  rw [e1] at h
  exact ⟨h.2, by exact_mod_cast h.1⟩

theorem exists_uniform_graded_shift_bound (b : ℕ) : ∃ C, ∀ u, ∃ j ∈ T.fullField (u + b), j ≠ 0 ∧ ∀ n, ∀ g ∈ T.A u n, j ^ n * g ∈ T.A (u + b) (C * n) := by
  refine ⟨((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2), fun u => ?_⟩
  set v := u + b with hWitness
  let N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun c a => T.D v c (T.s u a)
  let M : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun a c => T.D u a (T.s v c)
  have hMN : M * N = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N]
    rw [← T.dual_derivation_change_of_basis u v a (T.s u a')]
    exact T.dual u a a'
  have hDetNeZero : N.det ≠ 0 := by
    have h := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  have hadj : N.adjugate = N.det • M := by
    have h1 : N * M = 1 := mul_eq_one_comm.mp hMN
    calc N.adjugate = N.adjugate * (N * M) := by rw [h1, Matrix.mul_one]
      _ = (N.adjugate * N) * M := by rw [Matrix.mul_assoc]
      _ = N.det • M := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hrel : ∀ a x, N.det * T.D u a x = ∑ c, N.adjugate a c * T.D v c x := by
    intro a x
    rw [T.dual_derivation_change_of_basis u v a x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
    simp only [M]; ring
  set δ : ℤ := (S.d : ℤ) ^ b - 1 with hδ
  have hRelScale : ∀ f e, T.scaledMem u f e → T.scaledMem v f ((S.d : ℤ) ^ b * e) := by
    intro f e hf
    have h := T.scaledMem_iterate hf b
    push_cast at h
    exact h
  have hN : ∀ c a, N c a ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
    intro c a
    obtain ⟨hI, hH⟩ := T.basis_integral_and_scaled u a
    have h := T.shiftDerivation_mem_derivative_span v [c] (T.s u a) _ ((T.integral_iff_integral u v _).1 hI) (hRelScale _ _ hH)
    refine T.derivative_span_change_bounds v _ _ _ _ _ h ?_ ?_
    · simp [hδ]
    · simp
  have hj0 := T.det_mem_derivative_span v N δ hN
  have hA := T.adjugate_mem_derivative_span v N δ hN
  have hs0 : T.s v 0 ≠ 0 := (T.x_transcendence_basis_of_generators v).1.ne_zero 0
  have hsB : T.s v 0 ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 1 ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod} := by
    have h := T.shiftDerivation_mem_derivative_span v [] (T.s v 0) 1 (T.basis_integral_and_scaled v 0).1 (T.basis_integral_and_scaled v 0).2
    exact T.derivative_span_change_bounds v _ _ _ _ _ h (by simp) (by simp)
  refine ⟨N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1)), ?_, ?_, ?_⟩
  · have hE : ∀ c a, N c a ∈ T.fullField v := fun c a =>
      T.dual_derivation_mem_fullField v c _ (T.fullField_mono (Nat.le_add_right u b) (T.coord_mem_fullField u a))
    have hD : N.det ∈ T.fullField v := by
      rw [Matrix.det_apply]
      refine sum_mem (fun σ _ => ?_)
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem (fun i _ => hE _ _)) _
    exact mul_mem (pow_mem hD _) (pow_mem (T.coord_mem_fullField v 0) _)
  · exact mul_ne_zero (pow_ne_zero _ hDetNeZero) (pow_ne_zero _ hs0)
  · intro n g hg
    show _ ∈ Submodule.span Qbar {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.scaledMem v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n : ℕ) : ℤ) ∧ x = (L.map fun p => shiftDerivation (T.D v) p.1 p.2.1).prod}
    change g ∈ Submodule.span Qbar _ at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, hlen, hIndexWeightEq, rfl⟩ := hx
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlen
      have h1 := T.scaled_product_change_mem_span u v N.det N.adjugate δ hrel hj0 hA ((S.d : ℤ) ^ b)
        (fun f hf => (T.integral_iff_integral u v f).1 hf) hRelScale L hL
      have h2 := T.pow_mem_derivative_span v _ _ N.det (2 * r) hj0
      have h3 := T.pow_mem_derivative_span v _ _ (T.s v 0) (4 * (T.t + 1) * n) hsB
      have h4 := T.mul_mem_derivative_span v _ _ _ _ _ _ (T.mul_mem_derivative_span v _ _ _ _ _ _ h2 h3) h1
      have e1 : (N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1))) ^ n * (L.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod =
          N.det ^ (2 * r) * T.s v 0 ^ (4 * (T.t + 1) * n) *
          (N.det ^ (2 * (L.map fun p => p.1.length).sum) * (L.map fun p => shiftDerivation (T.D u) p.1 p.2.1).prod) := by
        rw [hr]; ring
      rw [e1]
      have hle : 2 * (T.t + 1) * n ≤ ((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n := by
        apply Nat.mul_le_mul_right
        generalize (2 * T.t + 3) * S.d ^ b = X
        omega
      refine T.derivative_span_mono_length v _ (2 * (T.t + 1) * n) _ hle (T.derivative_span_change_bounds v _ _ _ _ _ h4 ?_ ?_)
      · clear h1 h2 h3 h4 hj0 hA hN hsB hrel hRelScale hL e1
        have hKc : (List.map (fun p => ((p.1.length : ℕ) : ℤ)) L).sum = (((List.map (fun p => p.1.length) L).sum : ℕ) : ℤ) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [hIndexWeightEq, hKc]
        generalize (List.map (fun p => p.1.length) L).sum = K at hr ⊢
        subst hr; rw [hδ]; push_cast; ring
      · rw [hr]; ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
theorem coord_adjoin_map_eq_basis_adjoin (u : ℕ) : (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).map (T.fullField u).val =
    Algebra.adjoin Qbar (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl

theorem integral_of_coord_integral (u : ℕ) (x : T.fullField u) (hx : IsIntegral (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) x) :
    T.Int u x := by
  let e := ((Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).equivMapOfInjective (T.fullField u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.coord_adjoin_map_eq_basis_adjoin u))
  exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin Qbar (Set.range (T.coordElem2 u)) →+* Algebra.adjoin Qbar (Set.range (T.s u)))
    (T.fullField u).val.toRingHom (by ext a; rfl) hx

theorem coord_integral_of_integral (u : ℕ) (x : T.fullField u) (hx : T.Int u x) :
    IsIntegral (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) x := by
  let e := ((Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).equivMapOfInjective (T.fullField u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.coord_adjoin_map_eq_basis_adjoin u))
  obtain ⟨p, hMapMonic4, hp⟩ := hx
  refine ⟨p.map (e.symm : Algebra.adjoin Qbar (Set.range (T.s u)) →+* Algebra.adjoin Qbar (Set.range (T.coordElem2 u))),
    hMapMonic4.map _, ?_⟩
  apply Subtype.val_injective
  rw [Polynomial.eval₂_map, ZeroMemClass.coe_zero]
  have key := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u)).comp
    (e.symm : Algebra.adjoin Qbar (Set.range (T.s u)) →+* Algebra.adjoin Qbar (Set.range (T.coordElem2 u))))
    (T.fullField u).val.toRingHom x
  have hc : (T.fullField u).val.toRingHom.comp ((algebraMap (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u)).comp
      (e.symm : Algebra.adjoin Qbar (Set.range (T.s u)) →+* Algebra.adjoin Qbar (Set.range (T.coordElem2 u)))) =
      algebraMap (Algebra.adjoin Qbar (Set.range (T.s u))) Ω := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply b)
  rw [hc] at key
  exact key.trans hp

theorem place_bound_of_integral_coords (u : ℕ) (v : IndexSet Qbar (T.fullField u)) (hWitness : ∀ i, v.OrderGE (T.coordElem2 u i) 0) (x : T.fullField u)
    (hx : IsIntegral (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) x) : v.val x ≤ 1 := by
  have hm : ∀ a : Algebra.adjoin Qbar (Set.range (T.coordElem2 u)),
      algebraMap (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u) a ∈ v.val.integer := by
    intro a
    have ha : (a : T.fullField u) ∈ (MvPolynomial.aeval (R := Qbar) (T.coordElem2 u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    change v.val (a : T.fullField u) ≤ 1
    rw [← hP]
    exact v.ordGe_zero_iff.1 (IndexSet.OrderGE.aeval hWitness P)
  have h := IsIntegral.map_of_comp_eq ((algebraMap (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u)).codRestrict _ hm)
    (RingHom.id (T.fullField u)) (by ext a; rfl) hx
  exact (Valuation.integer.integers v.val).mem_of_integral h

theorem first_coord_nonzero (u : ℕ) : T.s u 0 ≠ 0 := fun h => (T.first_coord_transcendental_and_sup u).1 (by rw [h]; exact isAlgebraic_zero)

theorem scaledMem_mul_of_degrees (u : ℕ) (x y : Ω) (a b : ℤ) (hx : T.scaledMem u x a) (hy : T.scaledMem u y b) :
    T.scaledMem u (x * y) (a + b) := by
  unfold scaledMem at *
  have : x * y / T.s u 0 ^ (a + b) = (x / T.s u 0 ^ a) * (y / T.s u 0 ^ b) := by
    rw [zpow_add₀ (T.first_coord_nonzero u)]; ring
  rw [this]; exact mul_mem hx hy

theorem scaledMem_sub (u : ℕ) (x y : Ω) (a : ℤ) (hx : T.scaledMem u x a) (hy : T.scaledMem u y a) :
    T.scaledMem u (x - y) a := by
  unfold scaledMem at *
  rw [sub_div]; exact sub_mem hx hy

theorem scaledMem_zero (u : ℕ) (a : ℤ) : T.scaledMem u 0 a := by
  unfold scaledMem; rw [zero_div]; exact zero_mem _

theorem mem_fullField_of_scaled (u : ℕ) (x : Ω) (a : ℤ) (hx : T.scaledMem u x a) : x ∈ T.fullField u := by
  have : x = x / T.s u 0 ^ a * T.s u 0 ^ a := by
    rw [div_mul_cancel₀ _ (zpow_ne_zero _ (T.first_coord_nonzero u))]
  rw [this]
  exact mul_mem (T.baseField_le_fullField u hx) (zpow_mem (T.coord_mem_fullField u 0) _)

theorem scaled_component_zero_of_sum_zero (u : ℕ) (F : Finset ℤ) (φ : ℤ → Ω) (hφ : ∀ m ∈ F, T.scaledMem u (φ m) m)
    (h0 : ∑ m ∈ F, φ m = 0) (m₀ : ℤ) (hm₀ : m₀ ∈ F) : φ m₀ = 0 := by
  classical
  have hX : T.s u 0 ≠ 0 := T.first_coord_nonzero u
  have hN : ∀ m ∈ F, 0 ≤ m + (F.sup (fun m : ℤ => m.natAbs) : ℕ) := by
    intro m hm
    have : m.natAbs ≤ F.sup (fun m : ℤ => m.natAbs) := Finset.le_sup (f := fun m : ℤ => m.natAbs) hm
    omega
  let b : ℤ → T.Φ u := fun m => if h : φ m / T.s u 0 ^ m ∈ T.Φ u then ⟨_, h⟩ else 0
  have hb : ∀ m ∈ F, ((b m : T.Φ u) : Ω) = φ m / T.s u 0 ^ m := by
    intro m hm
    have h : φ m / T.s u 0 ^ m ∈ T.Φ u := hφ m hm
    simp [b, h]
  let P : Polynomial (T.Φ u) :=
    ∑ m ∈ F, Polynomial.monomial (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat (b m)
  have hP : Polynomial.aeval (T.s u 0) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have : ∀ m ∈ F, algebraMap (T.Φ u) Ω (b m) * T.s u 0 ^ (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat =
        T.s u 0 ^ ((F.sup (fun m : ℤ => m.natAbs) : ℕ) : ℤ) * φ m := by
      intro m hm
      rw [IntermediateField.algebraMap_apply, hb m hm, ← zpow_natCast, Int.toNat_of_nonneg (hN m hm),
        zpow_add₀ hX]
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
  have hP0 : P = 0 := by
    by_contra hNonzero
    exact (T.first_coord_transcendental_and_sup u).1 ⟨P, hNonzero, hP⟩
  have hc := congrArg (fun Q => Polynomial.coeff Q (m₀ + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    have h1 := hb m₀ hm₀
    rw [hc, ZeroMemClass.coe_zero] at h1
    exact (div_eq_zero_iff.1 h1.symm).resolve_right (zpow_ne_zero _ hX)
  · intro m hm hNonzero
    refine ite_eq_right_iff.2 (fun heq => absurd ?_ hNonzero)
    have := hN m hm
    have := hN m₀ hm₀
    omega
  · intro h; exact absurd hm₀ h

theorem exists_scaled_place_representation {v} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) {g : T.fullField u} {e : ℤ} (hg : T.scaledMem u g e) (h : v.OrderGE g 0) : ∃ (s : T.fullField u) (e' : ℕ),
    v.val s = 1 ∧ T.Int u s ∧ T.scaledMem u s e' ∧ T.Int u (s * g) := by
  classical
  have := T.full_finiteDimensional_over_coords u
  obtain ⟨s, hs1, hsi, hsSpec⟩ := exists_uniformizing_element (T.coordElem2 u) hWitness.1 h
  obtain ⟨c, hcs, hc⟩ := T.exists_integral_scaled_decomposition s.2 (T.integral_of_coord_integral u s hsi)
  obtain ⟨d, hds, hd⟩ := T.exists_integral_scaled_decomposition (s * g).2 (T.integral_of_coord_integral u (s * g) hsSpec)
  have hCoeff21 : ∀ n, c n ∈ T.fullField u := fun n => T.mem_fullField_of_scaled u _ _ (hc n).2
  have hcle : ∀ n, v.val ⟨c n, hCoeff21 n⟩ ≤ 1 := fun n =>
    T.place_bound_of_integral_coords u v hWitness.1.1 _ (T.coord_integral_of_integral u _ (hc n).1)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, v.val ⟨c e₀, hCoeff21 e₀⟩ = 1 := by
    by_contra hNonzero
    simp only [not_exists] at hNonzero
    have hlt : ∀ n, v.val ⟨c n, hCoeff21 n⟩ < 1 := fun n => lt_of_le_of_ne (hcle n) (hNonzero n)
    have hsum : s = ∑ n ∈ c.support, (⟨c n, hCoeff21 n⟩ : T.fullField u) := by
      apply Subtype.ext
      rw [hcs, Finsupp.sum]
      simp
    have := v.val.map_sum_lt (one_ne_zero) (fun n _ => hlt n) (s := c.support)
    rw [← hsum, hs1] at this
    exact lt_irrefl _ this
  refine ⟨⟨c e₀, hCoeff21 e₀⟩, e₀, he₀, (hc e₀).1, (hc e₀).2, ?_⟩
  change T.Int u (c e₀ * (g : Ω))
  have hcNeZero : c e₀ ≠ 0 := by
    intro h0
    have : (⟨c e₀, hCoeff21 e₀⟩ : T.fullField u) = 0 := Subtype.ext h0
    rw [this, map_zero] at he₀
    exact zero_ne_one he₀
  let shiftedCoeff : ℤ → Ω := fun m => if 0 ≤ m - e then c (m - e).toNat else 0
  let extCoeff : ℤ → Ω := fun m => if 0 ≤ m then d m.toNat else 0
  let F : Finset ℤ := c.support.image (fun n : ℕ => (n : ℤ) + e) ∪ d.support.image (fun n : ℕ => (n : ℤ))
  have h1 : ∑ n ∈ c.support, c n * (g : Ω) = ∑ m ∈ F, shiftedCoeff m * (g : Ω) := by
    rw [← Finset.sum_subset Finset.subset_union_left, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [shiftedCoeff]
    · intro m _ hm
      simp only [shiftedCoeff]
      split_ifs with hmError
      · have : c (m - e).toNat = 0 := by
          by_contra hc0
          apply hm
          exact Finset.mem_image.2 ⟨(m - e).toNat, Finsupp.mem_support_iff.2 hc0, by omega⟩
        rw [this, zero_mul]
      · rw [zero_mul]
  have h2 : ∑ n ∈ d.support, d n = ∑ m ∈ F, extCoeff m := by
    rw [← Finset.sum_subset Finset.subset_union_right, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [extCoeff]
    · intro m _ hm
      simp only [extCoeff]
      split_ifs with hmError
      · by_contra hDPos14
        apply hm
        exact Finset.mem_image.2 ⟨m.toNat, Finsupp.mem_support_iff.2 hDPos14, by omega⟩
      · rfl
  have hsg : ((s * g : T.fullField u) : Ω) = (s : Ω) * g := rfl
  have hSumZero : ∑ m ∈ F, (shiftedCoeff m * (g : Ω) - extCoeff m) = 0 := by
    rw [Finset.sum_sub_distrib, ← h1, ← h2, ← Finset.sum_mul]
    have e1 : ∑ n ∈ c.support, c n = (s : Ω) := by rw [hcs, Finsupp.sum]
    have e2 : ∑ n ∈ d.support, d n = (s : Ω) * g := by rw [← hsg, hds, Finsupp.sum]
    rw [e1, e2, sub_self]
  have hhom : ∀ m ∈ F, T.scaledMem u (shiftedCoeff m * (g : Ω) - extCoeff m) m := by
    intro m _
    apply T.scaledMem_sub
    · simp only [shiftedCoeff]
      split_ifs with hmError
      · have hc' : T.scaledMem u (c (m - e).toNat) (m - e) := by
          have := (hc (m - e).toNat).2
          rwa [Int.toNat_of_nonneg hmError] at this
        have := T.scaledMem_mul_of_degrees u _ _ _ _ hc' hg
        rwa [sub_add_cancel] at this
      · rw [zero_mul]; exact T.scaledMem_zero u m
    · simp only [extCoeff]
      split_ifs with hmError
      · have := (hd m.toNat).2
        rwa [Int.toNat_of_nonneg hmError] at this
      · exact T.scaledMem_zero u m
  have hmem : (e₀ : ℤ) + e ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨e₀, Finsupp.mem_support_iff.2 hcNeZero, rfl⟩)
  have key := T.scaled_component_zero_of_sum_zero u F (fun m => shiftedCoeff m * (g : Ω) - extCoeff m) hhom hSumZero _ hmem
  have hcz : shiftedCoeff ((e₀ : ℤ) + e) = c e₀ := by simp [shiftedCoeff]
  rw [hcz, sub_eq_zero] at key
  rw [key]
  simp only [extCoeff]
  split_ifs
  · exact (hd _).1
  · exact isIntegral_zero
theorem residue_coe_placeRing {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (x : placeRing v) :
    reduce2 v (x : K) = IsLocalRing.residue (placeRing v) x := by
  simp [reduce2]

theorem mem_placeRing_of_order_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x : K} (h : v.OrderGE x 0) :
    x ∈ placeRing v := by
  rw [IndexSet.ordGe_zero_iff] at h
  exact (Valuation.mem_valuationSubring_iff _ _).2 h

theorem residue_add_of_order_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x y : K}
    (hx : v.OrderGE x 0) (hy : v.OrderGE y 0) : reduce2 v (x + y) = reduce2 v x + reduce2 v y := by
  have := residue_coe_placeRing v (⟨x, mem_placeRing_of_order_nonneg v hx⟩ + ⟨y, mem_placeRing_of_order_nonneg v hy⟩)
  rw [map_add, ← residue_coe_placeRing, ← residue_coe_placeRing] at this
  simpa using this

theorem residue_mul_of_order_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x y : K}
    (hx : v.OrderGE x 0) (hy : v.OrderGE y 0) : reduce2 v (x * y) = reduce2 v x * reduce2 v y := by
  have := residue_coe_placeRing v (⟨x, mem_placeRing_of_order_nonneg v hx⟩ * ⟨y, mem_placeRing_of_order_nonneg v hy⟩)
  rw [map_mul, ← residue_coe_placeRing, ← residue_coe_placeRing] at this
  simpa using this

theorem residue_pow_of_order_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x : K}
    (hx : v.OrderGE x 0) (n : ℕ) : reduce2 v (x ^ n) = reduce2 v x ^ n := by
  have := residue_coe_placeRing v (⟨x, mem_placeRing_of_order_nonneg v hx⟩ ^ n)
  rw [map_pow, ← residue_coe_placeRing] at this
  simpa using this

theorem residue_sum_of_order_nonneg {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (s : Finset ι)
    (f : ι → K) (h : ∀ i ∈ s, v.OrderGE (f i) 0) : reduce2 v (∑ i ∈ s, f i) = ∑ i ∈ s, reduce2 v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residue_coe_placeRing v 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, residue_add_of_order_nonneg v (h i (by simp))
      (IndexSet.OrderGE.sum2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem residue_zero_iff_of_order_nonneg {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x : K}
    (hx : v.OrderGE x 0) : reduce2 v x = 0 ↔ v.OrderGE x 1 := by
  rw [← Subtype.coe_mk (p := fun y => y ∈ placeRing v) x (mem_placeRing_of_order_nonneg v hx), residue_coe_placeRing,
    IsLocalRing.residue_eq_zero_iff, IndexSet.ordGe_one_iff, ValuationSubring.valuation_lt_one_iff]
  have h := (Valuation.isEquiv_valuation_valuationSubring v.val).lt_iff_lt (x := x) (y := 1)
  simp only [map_one] at h
  exact h.symm


theorem place_reduce_eq_residue_of_mem2 {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {a : K}
    (h : a ∈ placeRing v) : reduce2 v a = IsLocalRing.residue (placeRing v) ⟨a, h⟩ := by
  simp [reduce2, h]

theorem residue_aeval_of_mem_placeRing {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (f : ι → K)
    (hf : ∀ i, f i ∈ placeRing v) (P : MvPolynomial ι k) :
    ∃ h : aeval f P ∈ placeRing v, reduce2 v (aeval f P) = aeval (fun i => reduce2 v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h0 : aeval f (C a) ∈ placeRing v := by rw [aeval_C]; exact algebra_map_mem_place_ring v a
    refine ⟨h0, ?_⟩
    rw [place_reduce_eq_residue_of_mem2 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h0 : aeval f (p + q) ∈ placeRing v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h0, ?_⟩
    rw [place_reduce_eq_residue_of_mem2 v h0, map_add (aeval fun i => reduce2 v (f i)), ← e1, ← e2,
      place_reduce_eq_residue_of_mem2 v h1, place_reduce_eq_residue_of_mem2 v h2, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _)
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h0 : aeval f (p * X i) ∈ placeRing v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hf i)
    refine ⟨h0, ?_⟩
    rw [place_reduce_eq_residue_of_mem2 v h0, map_mul (aeval fun i => reduce2 v (f i)), aeval_X, ← e1,
      place_reduce_eq_residue_of_mem2 v h1, place_reduce_eq_residue_of_mem2 v (hf i), ← map_mul]
    congr 1
    exact Subtype.ext (by simp)

theorem order_pos_of_residue_zero {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {a : K}
    (h : a ∈ placeRing v) (hr : reduce2 v a ≠ 0) : v.val a = 1 := by
  by_contra hNonzero
  have hlt : v.val a < 1 := lt_of_le_of_ne h hNonzero
  apply hr
  rw [place_reduce_eq_residue_of_mem2 v h, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, hw⟩
  have h2 : v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) ≤ 1 := ((w⁻¹ : (placeRing v)ˣ) : placeRing v).2
  have h3 : v.val ((w : placeRing v) : K) * v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) = 1 := by
    rw [← map_mul]
    have : ((w : placeRing v) : K) * (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) = 1 := by
      exact congrArg (fun x : placeRing v => (x : K)) (Units.mul_inv w)
    rw [this, map_one]
  rw [hw] at h3
  have : v.val a * v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) < 1 :=
    (mul_le_mul' le_rfl h2).trans_lt (by rwa [mul_one])
  exact absurd h3 (ne_of_lt this)

theorem residue_aeval_of_order_nonneg {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (f : ι → K)
    (hf : ∀ i, v.OrderGE (f i) 0) (hr : AlgebraicIndependent k (fun i => reduce2 v (f i))) {p : K} (hp : v.OrderGE p 1)
    (hp0 : p ≠ 0) : AlgebraicIndependent k (fun o : Option ι => o.elim p f) := by
  have hf' : ∀ i, f i ∈ placeRing v := fun i => v.ordGe_zero_iff.1 (hf i)
  have hp1 : v.val p < 1 := v.ordGe_one_iff.1 hp
  have hind : AlgebraicIndependent k f := by
    rw [algebraicIndependent_iff]
    intro P hP
    obtain ⟨h, e⟩ := residue_aeval_of_mem_placeRing v f hf' P
    apply (algebraicIndependent_iff.1 hr) P
    rw [← e, hP, place_reduce_eq_residue_of_mem2 v (zero_mem _)]
    exact map_zero _
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range f), a ∈ placeRing v ∧ (a ≠ 0 → v.val a = 1) := by
    intro a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    change aeval f P ∈ placeRing v ∧ (aeval f P ≠ 0 → v.val (aeval f P) = 1)
    obtain ⟨h, e⟩ := residue_aeval_of_mem_placeRing v f hf' P
    refine ⟨h, fun ha0 => order_pos_of_residue_zero v h ?_⟩
    rw [e]
    intro h0
    apply ha0
    rw [(algebraicIndependent_iff.1 hr) P h0, map_zero]
  refine AlgebraicIndependent.option_iff.2 ⟨hind, ?_⟩
  have homogeneousEvaluation : ∀ q : Polynomial (Algebra.adjoin k (Set.range f)), Polynomial.aeval p q ∈ placeRing v := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C]; exact (hA a a.2).1
    | add q r hq hr => rw [map_add]; exact add_mem hq hr
    | monomial n a _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_mem (hA a a.2).1 (pow_mem (le_of_lt hp1) _)
  rintro ⟨q, hNeBot9, hq⟩
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases hc : q.coeff 0 = 0
  · have hq' : q = Polynomial.X * q.divX := by
      have := Polynomial.X_mul_divX_add q
      rw [hc, map_zero, add_zero] at this
      exact this.symm
    have hDPos14 : q.divX ≠ 0 := by
      intro h; apply hNeBot9; rw [hq', h, mul_zero]
    have hIndexWeightEq : q.natDegree ≠ 0 := by
      intro h0
      apply hNeBot9
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have h1 : Polynomial.aeval p q.divX = 0 := by
      rw [hq', map_mul, Polynomial.aeval_X] at hq
      exact (mul_eq_zero.1 hq).resolve_left hp0
    exact ih _ (by rw [← hn, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) q.divX hDPos14 h1 rfl
  · have he : Polynomial.aeval p q = p * Polynomial.aeval p q.divX + algebraMap _ K (q.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add q]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hc1 : v.val (algebraMap (Algebra.adjoin k (Set.range f)) K (q.coeff 0)) = 1 :=
      (hA _ (q.coeff 0).2).2 (by
        intro h0; apply hc; exact Subtype.ext h0)
    have hlt : v.val (p * Polynomial.aeval p q.divX) < v.val (algebraMap _ K (q.coeff 0)) := by
      rw [hc1, map_mul]
      exact (mul_le_mul' le_rfl (homogeneousEvaluation _)).trans_lt (by rwa [mul_one])
    have := Valuation.map_add_eq_of_lt_right v.val hlt
    rw [← he, hq, map_zero, hc1] at this
    exact zero_ne_one this


theorem algebraic_dependence_of_card_bound {k A ι β : Type} [Field k] [Field A] [Algebra k A] [Finite ι] [Finite β] (G : ι → A) (ρ : A)
    (hρ : IsAlgebraic (Algebra.adjoin k (Set.range G)) ρ) (R : β → A)
    (hR : ∀ b, R b ∈ Algebra.adjoin k (insert ρ (Set.range G))) (hind : AlgebraicIndependent k R) :
    ∃ J : Set ι, AlgebraicIndependent k (fun j : J => G j) ∧ Nat.card β ≤ Nat.card J := by
  classical
  let M := AlgebraicIndependent.matroid k A
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range G) (by simp [M])
  have hBSubRange : B ⊆ Set.range G := hB.subset
  have hRClosure : ∀ b, R b ∈ M.closure B := by
    intro b
    rw [hB.closure_eq_closure, AlgebraicIndependent.matroid_closure_eq]
    have hle : Algebra.adjoin k (insert ρ (Set.range G)) ≤
        (Subalgebra.algebraicClosure (Algebra.adjoin k (Set.range G)) A).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact (Subalgebra.mem_algebraicClosure _ _).2 hρ
      · exact (Subalgebra.mem_algebraicClosure _ _).2
          (isAlgebraic_algebraMap (⟨G i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range G)))
    exact hle (hR b)
  have hI : M.Indep (Set.range R) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hind.to_subtype_range
  have hBasis : M.IsBasis B (M.closure B) := hB.indep.isBasis_closure
  have hcard := hI.cardinalMk_le_isBasis hBasis (by rintro _ ⟨b, rfl⟩; exact hRClosure b)
  have hBFinite : B.Finite := (Set.finite_range G).subset hBSubRange
  have hChooseSpec : ∀ b : B, G (hBSubRange b.2).choose = b := fun b => (hBSubRange b.2).choose_spec
  let sec : B → ι := fun b => (hBSubRange b.2).choose
  have hSecInjective : Function.Injective sec := by
    intro b1 b2 h
    apply Subtype.ext
    rw [← hChooseSpec b1, ← hChooseSpec b2]
    exact congrArg G h
  have hmem : ∀ j : Set.range sec, G j ∈ B := by
    rintro ⟨_, b, rfl⟩
    change G (hBSubRange b.2).choose ∈ B
    rw [hChooseSpec b]; exact b.2
  let φ : Set.range sec → B := fun j => ⟨G j, hmem j⟩
  have hφ : Function.Injective φ := by
    rintro ⟨_, b1, rfl⟩ ⟨_, b2, rfl⟩ h
    have h' : G (sec b1) = G (sec b2) := congrArg Subtype.val h
    change G (hBSubRange b1.2).choose = G (hBSubRange b2.2).choose at h'
    rw [hChooseSpec b1, hChooseSpec b2] at h'
    rw [Subtype.ext h']
  have hBi : AlgebraicIndependent k (fun x : B => (x : A)) :=
    (AlgebraicIndependent.matroid_indep_iff).1 hB.indep
  refine ⟨Set.range sec, hBi.comp φ hφ, ?_⟩
  have h1 : Nat.card β = Nat.card (Set.range R) := (Nat.card_range_of_injective hind.injective).symm
  have h2 : Nat.card (Set.range sec) = Nat.card B := Nat.card_range_of_injective hSecInjective
  have hBf : Finite B := hBFinite.to_subtype
  have h3 : Nat.card (Set.range R) ≤ Nat.card B :=
    Cardinal.toNat_le_toNat hcard (Cardinal.lt_aleph0_of_finite _)
  omega


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_algebra_eq_field {F E : Type} [Field F] [Field E] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (Algebra.adjoin F s) = Algebra.trdeg F (IntermediateField.adjoin F s) := by
  have : Nontrivial (Algebra.adjoin F s) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul F (Algebra.adjoin F s) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (Algebra.adjoin F s)).injective
  have h := trdeg_add_eq F (Algebra.adjoin F s) (A := IntermediateField.adjoin F s)
  have h0 : Algebra.trdeg (Algebra.adjoin F s) (IntermediateField.adjoin F s) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h
  exact h


theorem trdeg_fullField (T : OrbitDerivationData S Ω) (u : ℕ) : Algebra.trdeg Qbar (T.fullField u) = (T.t : Cardinal) + 1 := by
  have hb := T.x_transcendence_basis_of_generators u
  have h1 : AlgebraicIndependent Qbar (T.coordElem2 u) := by
    have : AlgebraicIndependent Qbar ((T.fullField u).val ∘ T.coordElem2 u) := hb.1
    exact this.of_comp
  have hTrdeg6 : Algebra.trdeg Qbar Ω = (T.t : Cardinal) + 1 := by
    rw [← hb.cardinalMk_eq_trdeg]; simp
  apply le_antisymm
  · rw [← hTrdeg6]; exact trdeg_le_of_injective (T.fullField u).val Subtype.val_injective
  · have := h1.cardinalMk_le_trdeg; simpa using this

theorem exists_independent_coord_residues {v : IndexSet Qbar (T.fullField u)} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) :
    ∃ J : Set (Fin (T.t + 1)), AlgebraicIndependent Qbar (fun b : J => reduce2 v (T.coordElem2 u b)) ∧ T.t ≤ Nat.card J := by
  classical
  set r : Fin (T.t + 1) → ControlData v := fun i => reduce2 v (T.coordElem2 u i) with hr
  have hH := hWitness.1.2
  rw [trdeg_fullField] at hH
  unfold translateWitt at hH
  have hE : Algebra.trdeg Qbar (Algebra.adjoin Qbar (Set.range r)) = T.t := by
    rw [trdeg_adjoin_algebra_eq_field]
    have hlt : Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range r)) < Cardinal.aleph0 := by
      have hle : Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range r)) ≤
        Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range r)) + 1 := le_self_add
      refine lt_of_le_of_lt hle ?_
      rw [hH]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm] at hH ⊢
    norm_cast at hH ⊢
    omega
  let adjoinAlg := Algebra.adjoin Qbar (Set.range r)
  have : Nontrivial adjoinAlg := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul Qbar adjoinAlg :=
    (faithfulSMul_iff_algebraMap_injective Qbar _).mpr (algebraMap Qbar adjoinAlg).injective
  let r' : Fin (T.t + 1) → adjoinAlg := fun i => ⟨r i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin Qbar (Set.range r') = ⊤ := by
    have h2 := Algebra.adjoin_adjoin_coe_preimage (R := Qbar) (s := Set.range r)
    convert h2 using 2
    ext x
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range r')) adjoinAlg := by
    rw [htop]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subalgebra Qbar adjoinAlg))⟩
  obtain ⟨t0, hT0Sub, hB⟩ := exists_isTranscendenceBasis_subset (R := Qbar) (Set.range r')
  have hcard : Cardinal.mk t0 = T.t := by rw [hB.cardinalMk_eq_trdeg, hE]
  have hpre : ∀ x : t0, ∃ i, r' i = x := fun x => hT0Sub x.2
  choose g hg using hpre
  have ginj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
  refine ⟨Set.range g, ?_, ?_⟩
  · have hA : AlgebraicIndependent Qbar (fun x : t0 => ((x : adjoinAlg) : ControlData v)) :=
      hB.1.map' (f := adjoinAlg.val) Subtype.val_injective
    have hC := hA.comp (Equiv.ofInjective g ginj).symm (Equiv.injective _)
    convert hC using 1
    funext ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := hb
    simp only [Function.comp]
    have hx : (Equiv.ofInjective g ginj).symm ⟨g x, ⟨x, rfl⟩⟩ = x := Equiv.ofInjective_symm_apply ginj x
    rw [hx, ← hg x]
  · rw [Nat.card_congr (Equiv.ofInjective g ginj).symm]
    show T.t ≤ Cardinal.toNat (Cardinal.mk t0)
    rw [hcard]
    simp

theorem residue_family_dependence {v : IndexSet Qbar (T.fullField u)} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) {ι : Type} [Finite ι] (f : ι → T.fullField u)
    (hf : ∀ i, (f i : Ω) ∈ T.Φ u) (hFormNe : ∀ i, v.OrderGE (f i) 0) (hr : AlgebraicIndependent Qbar (fun i => reduce2 v (f i))) :
    Nat.card ι + 1 ≤ T.t := by
  obtain ⟨_, a, haMem, ha⟩ := hWitness
  have ha0 : a ≠ 0 := by rintro rfl; exact ha v.order_zero4
  obtain ⟨p, hp, hp0, hpMemPhi⟩ : ∃ p : T.fullField u, v.OrderGE p 1 ∧ p ≠ 0 ∧ (p : Ω) ∈ T.Φ u := by
    by_cases h1 : v.OrderGE a 1
    · exact ⟨a, h1, ha0, haMem⟩
    · refine ⟨a⁻¹, ?_, inv_ne_zero ha0, ?_⟩
      · rw [v.ordGe_iff_le_ord (inv_ne_zero ha0), v.order_inv2]
        rw [v.ordGe_iff_le_ord ha0] at h1
        omega
      · rw [IntermediateField.coe_inv]
        exact inv_mem haMem
  have hg := residue_aeval_of_order_nonneg v f hFormNe hr hp hp0
  have hg' := hg.map' (f := (T.fullField u).val) Subtype.val_injective
  let g' : Option ι → T.Φ u := fun o => ⟨((o.elim p f : T.fullField u) : Ω), by
    cases o with
    | none => exact hpMemPhi
    | some i => exact hf i⟩
  have hIndep : AlgebraicIndependent Qbar g' := by
    apply AlgebraicIndependent.of_comp (T.Φ u).val
    convert hg' using 1
    funext o
    cases o <;> rfl
  have hc := hIndep.cardinalMk_le_trdeg
  rw [T.trdeg_ratio_field u, ← Nat.cast_card, Nat.cast_le] at hc
  haveI := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hc
  exact hc


theorem map_adjoin_coordElem (u : ℕ) : (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).map (T.fullField u).val =
    Algebra.adjoin Qbar (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem integral_of_isIntegral_coordElem {x : T.fullField u} (h : IsIntegral (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) x) : T.Int u x := by
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.map_adjoin_coordElem u))
  exact IsIntegral.map_of_comp_eq (φ := e.toRingEquiv.toRingHom) (ψ := (T.fullField u).val.toRingHom)
    (by ext y; rfl) h

theorem order_nonneg_of_divisorial_integral {v : IndexSet Qbar (T.fullField u)} (hWitness : isDivisorialOver (T.coordElem2 u) v) {g : T.fullField u} (h : T.Int u g) :
    v.OrderGE g 0 := by
  classical
  have hInRing : ∀ x ∈ Algebra.adjoin Qbar (Set.range (T.coordElem2 u)), v.OrderGE x 0 := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hWitness.1 a
    | algebraMap r => exact v.ordGe_zero_algebraMap r
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => simpa using hx.mul hy
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) (T.fullField u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.map_adjoin_coordElem u))
  letI : Algebra (placeRing v) Ω := ((T.fullField u).val.toRingHom.comp (algebraMap (placeRing v) (T.fullField u))).toAlgebra
  let φ : Algebra.adjoin Qbar (Set.range (T.s u)) →+* placeRing v :=
    ((Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).val.toRingHom.comp e.symm.toRingEquiv.toRingHom).codRestrict
      (placeRing v) (fun y => mem_placeRing_of_order_nonneg v (hInRing _ (e.symm y).2))
  have h1 : IsIntegral (placeRing v) (g : Ω) := by
    refine IsIntegral.map_of_comp_eq (φ := φ) (ψ := RingHom.id Ω) ?_ h
    ext y
    have := congrArg Subtype.val (e.apply_symm_apply y)
    exact this
  let f : T.fullField u →ₐ[placeRing v] Ω := { (T.fullField u).val.toRingHom with commutes' := fun r => rfl }
  have h2 : IsIntegral (placeRing v) g := (isIntegral_algHom_iff f Subtype.val_injective).1 h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [IndexSet.ordGe_zero_iff, ← Valuation.mem_valuationSubring_iff, ← hy]
  exact y.2

theorem basis_scaled_degree_one (a) : T.scaledMem u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 (T.sMemSpan u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  have := (T.homogeneous_eval_scaled_and_integral (u := u) hP).1
  have he : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [map_sum, Algebra.smul_def]
  rw [he] at this
  exact_mod_cast this

theorem exists_integral_scaled_order_one {v : IndexSet Qbar (T.fullField u)} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) :
    ∃ (s : T.fullField u) (e : ℕ), v.ord2 s = 1 ∧ T.Int u s ∧ T.scaledMem u s e := by
  classical
  haveI := T.full_finiteDimensional_over_coords u
  obtain ⟨J, hJSub, hJt⟩ := T.exists_independent_coord_residues hWitness
  have hJNonempty : Nonempty J := by
    have : 0 < Nat.card J := lt_of_lt_of_le T.hTPos26 hJt
    exact (Nat.card_pos_iff.1 this).1
  obtain ⟨⟨a, haJ⟩⟩ := hJNonempty
  set q := T.coordElem2 u a with hqDef2
  have hNeBot9 : v.OrderGE q 0 := hWitness.1.1 a
  have hqr : reduce2 v q ≠ 0 := hJSub.ne_zero ⟨a, haJ⟩
  have hqProp5 : v.val q = 1 := order_pos_of_residue_zero v (mem_placeRing_of_order_nonneg v hNeBot9) hqr
  have hqNeZero : q ≠ 0 := fun h => by rw [h, map_zero] at hqProp5; exact zero_ne_one hqProp5
  have hπ : v.OrderGE v.uniformizer 0 := v.ordGe_iff.2 (Or.inr (by simp))
  obtain ⟨s, hs1, -, hsSpec3⟩ := exists_uniformizing_element (T.coordElem2 u) hWitness.1 hπ
  set x : T.fullField u := s * v.uniformizer with hxDef
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs1; exact zero_ne_one hs1
  have hValOne : v.ord2 x = 1 := by
    rw [hxDef, IndexSet.order_mul6 _ hs0 v.uniformizer_ne_zero3, IndexSet.ord_uniformizer]; simp [IndexSet.ord2, hs1]
  have hx0 : x ≠ 0 := mul_ne_zero hs0 v.uniformizer_ne_zero3
  have hxi : T.Int u x := T.integral_of_isIntegral_coordElem hsSpec3
  obtain ⟨c, hcx, hc⟩ := T.exists_integral_scaled_decomposition x.2 hxi
  have hS0 : T.s u 0 ≠ 0 := (T.x_transcendence_basis_of_generators u).1.ne_zero 0
  have hScaledMem2 : ∀ e : ℕ, c e / T.s u 0 ^ e ∈ T.Φ u := fun e => by
    have := (hc e).2
    simpa [scaledMem, zpow_natCast] using this
  have hCoeffMem : ∀ e, c e ∈ T.fullField u := fun e => by
    have h1 : c e = (c e / T.s u 0 ^ e) * T.s u 0 ^ e := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hS0)]
    rw [h1]; exact mul_mem (T.baseField_le_fullField u (hScaledMem2 e)) (pow_mem (T.coord_mem_fullField u 0) _)
  let c' : ℕ → T.fullField u := fun e => ⟨c e, hCoeffMem e⟩
  have hNegOne2 : ∀ e, v.OrderGE (c' e) 0 := fun e => T.order_nonneg_of_divisorial_integral hWitness.1 (hc e).1
  by_contra hno
  have hNonzero : ∀ e, v.ord2 (c' e) ≠ 1 := fun e h => hno ⟨c' e, e, h, (hc e).1, (hc e).2⟩
  have hxSum : x = ∑ e ∈ c.support, c' e := by
    apply Subtype.ext
    rw [hcx, Finsupp.sum]
    change _ = (T.fullField u).val _
    rw [map_sum]; rfl
  set badSupport := c.support.filter (fun e => ¬ v.OrderGE (c' e) 1) with hValDef
  set goodSupport := c.support.filter (fun e => v.OrderGE (c' e) 1) with hSetDef4
  have h2 : v.OrderGE (∑ e ∈ goodSupport, c' e) 2 := IndexSet.OrderGE.sum2 fun e he => by
    have h1 := (Finset.mem_filter.1 he).2
    rcases v.ordGe_iff.1 h1 with h0 | h0
    · rw [h0]; exact v.order_ge_zero_left 2
    · exact v.ordGe_iff.2 (Or.inr (by have := hNonzero e; omega))
  have hsplit : ∑ e ∈ goodSupport, c' e + ∑ e ∈ badSupport, c' e = x := by
    rw [hxSum]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hx1 : v.OrderGE x 1 := v.ordGe_iff.2 (Or.inr hValOne.ge)
  have hy : v.OrderGE (∑ e ∈ badSupport, c' e) 1 := by
    have : ∑ e ∈ badSupport, c' e = x - ∑ e ∈ goodSupport, c' e := by rw [← hsplit]; ring
    rw [this]; exact hx1.sub2 (h2.mono (by norm_num))
  have hNonempty : badSupport.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty, add_zero] at hsplit
    have h3 := hsplit ▸ h2
    rw [v.ordGe_iff_le_ord hx0] at h3; omega
  obtain ⟨e0, he0⟩ := hNonempty
  have hQuotientMemPhi : (q : Ω) / T.s u 0 ∈ T.Φ u := by
    have := T.basis_scaled_degree_one (u := u) a
    show T.s u a / T.s u 0 ∈ T.Φ u
    simpa [scaledMem] using this
  let d : ℕ → T.fullField u := fun e => c' e / q ^ e
  have hdMem : ∀ e, ((d e : T.fullField u) : Ω) ∈ T.Φ u := fun e => by
    have hq' : (q : Ω) ≠ 0 := fun h => hqNeZero (Subtype.ext h)
    have h1 : ((d e : T.fullField u) : Ω) = (c e / T.s u 0 ^ e) / ((q : Ω) / T.s u 0) ^ e := by
      simp only [d, c', IntermediateField.coe_div, IntermediateField.coe_pow]
      rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hS0)]
    rw [h1]; exact div_mem (hScaledMem2 e) (pow_mem hQuotientMemPhi e)
  have hdDom : ∀ e, v.OrderGE (d e) 0 := fun e => by
    have := hNegOne2 e
    rw [IndexSet.ordGe_zero_iff] at this ⊢
    simpa [d, map_div₀, map_pow, hqProp5] using this
  have hcd : ∀ e, c' e = d e * q ^ e := fun e => by
    simp only [d]; rw [div_mul_cancel₀ _ (pow_ne_zero _ hqNeZero)]
  let scaledCoords : Fin (T.t + 1) → T.fullField u := fun b => T.coordElem2 u b / q
  have hCostMemPhi : ∀ b, ((scaledCoords b : T.fullField u) : Ω) ∈ T.Φ u := fun b => by
    have hq' : (q : Ω) ≠ 0 := fun h => hqNeZero (Subtype.ext h)
    have hb : (T.s u b) / T.s u 0 ∈ T.Φ u := by
      have := T.basis_scaled_degree_one (u := u) b
      simpa [scaledMem] using this
    have h1 : ((scaledCoords b : T.fullField u) : Ω) = (T.s u b / T.s u 0) / ((q : Ω) / T.s u 0) := by
      simp only [scaledCoords, IntermediateField.coe_div]
      field_simp
      rfl
    rw [h1]; exact div_mem hb hQuotientMemPhi
  have hCostDominates : ∀ b, v.OrderGE (scaledCoords b) 0 := fun b => by
    have := hWitness.1.1 b
    rw [IndexSet.ordGe_zero_iff] at this ⊢
    simpa [scaledCoords, map_div₀, hqProp5] using this
  have hCostMulEq : ∀ b, T.coordElem2 u b = scaledCoords b * q := fun b => by
    simp only [scaledCoords]; rw [div_mul_cancel₀ _ hqNeZero]
  let F : (↥c.support ⊕ Fin (T.t + 1)) → T.fullField u := Sum.elim (fun e => d e.1) scaledCoords
  let G : (↥c.support ⊕ Fin (T.t + 1)) → ControlData v := fun i => reduce2 v (F i)
  have hFMem : ∀ i, ((F i : T.fullField u) : Ω) ∈ T.Φ u := by
    rintro (e | b)
    · exact hdMem e.1
    · exact hCostMemPhi b
  have hFDom : ∀ i, v.OrderGE (F i) 0 := by
    rintro (e | b)
    · exact hdDom e.1
    · exact hCostDominates b
  let coeffSeq : ℕ → Algebra.adjoin Qbar (Set.range G) := fun e =>
    if h : e ∈ c.support then ⟨reduce2 v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, h⟩, rfl⟩⟩ else 0
  let P : Polynomial (Algebra.adjoin Qbar (Set.range G)) := ∑ e ∈ badSupport, Polynomial.monomial e (coeffSeq e)
  have he0Supp : e0 ∈ c.support := (Finset.mem_filter.1 he0).1
  have hP0 : P ≠ 0 := by
    intro hP
    have h1 : P.coeff e0 = coeffSeq e0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' badSupport e0 (fun e => coeffSeq e), if_pos he0]
    rw [hP, Polynomial.coeff_zero] at h1
    have h2 : reduce2 v (d e0) = 0 := by
      rw [show coeffSeq e0 = ⟨reduce2 v (d e0), Algebra.subset_adjoin ⟨Sum.inl ⟨e0, he0Supp⟩, rfl⟩⟩ from dif_pos he0Supp] at h1
      exact congrArg Subtype.val h1.symm
    rw [residue_zero_iff_of_order_nonneg v (hdDom e0)] at h2
    have h3 : v.OrderGE (c' e0) 1 := by
      rw [hcd e0]; simpa using h2.mul (hNeBot9.pow e0)
    exact (Finset.mem_filter.1 he0).2 h3
  have hAevalZero2 : Polynomial.aeval (reduce2 v q) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have h1 : ∀ e ∈ badSupport, (algebraMap (Algebra.adjoin Qbar (Set.range G)) (ControlData v) (coeffSeq e)) * reduce2 v q ^ e =
        reduce2 v (c' e) := fun e he => by
      have heMem : e ∈ c.support := (Finset.mem_filter.1 he).1
      rw [hcd e, residue_mul_of_order_nonneg v (hdDom e) (hNeBot9.pow e |>.mono (by simp)), residue_pow_of_order_nonneg v hNeBot9,
        show coeffSeq e = ⟨reduce2 v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, heMem⟩, rfl⟩⟩ from dif_pos heMem]
      rfl
    rw [Finset.sum_congr rfl h1, ← residue_sum_of_order_nonneg v badSupport _ (fun e _ => hNegOne2 e)]
    exact (residue_zero_iff_of_order_nonneg v (IndexSet.OrderGE.sum2 fun e _ => hNegOne2 e)).2 hy
  have hρ : IsAlgebraic (Algebra.adjoin Qbar (Set.range G)) (reduce2 v q) := ⟨P, hP0, hAevalZero2⟩
  have hR : ∀ b : J, reduce2 v (T.coordElem2 u b) ∈ Algebra.adjoin Qbar (insert (reduce2 v q) (Set.range G)) := fun b => by
    rw [hCostMulEq b, residue_mul_of_order_nonneg v (hCostDominates b) hNeBot9]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨Sum.inr b.1, rfl⟩))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  obtain ⟨J', hJ', hcard⟩ := algebraic_dependence_of_card_bound G (reduce2 v q) hρ (fun b : J => reduce2 v (T.coordElem2 u b)) hR hJSub
  have := T.residue_family_dependence hWitness (fun j : J' => F j) (fun j => hFMem j) (fun j => hFDom j) hJ'
  omega

theorem exists_scaled_uniformizer {v} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) : ∃ (s : T.fullField u) (e : ℕ), v.ord2 s = 1 ∧ T.Int u s ∧ T.scaledMem u s e := T.exists_integral_scaled_order_one hWitness
theorem residue_polynomial_eval {k K σ' : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (x : σ' → K)
    (hx : ∀ i, v.OrderGE (x i) 0) (P : MvPolynomial σ' k) :
    reduce2 v (aeval x P) = aeval (fun i => reduce2 v (x i)) P := by
  have hDecompEq4 : ∀ a (h : a ∈ placeRing v), reduce2 v a = IsLocalRing.residue _ ⟨a, h⟩ := fun a h => by simp only [reduce2, h, ↓reduceDIte]
  have hmem : ∀ Q : MvPolynomial σ' k, aeval x Q ∈ placeRing v := fun Q =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.ordGe_zero_iff.1 (IndexSet.OrderGE.aeval hx Q))
  have hxm : ∀ i, x i ∈ placeRing v := fun i => (Valuation.mem_valuationSubring_iff _ _).2 (v.ordGe_zero_iff.1 (hx i))
  have hAddHom : ∀ a b, a ∈ placeRing v → b ∈ placeRing v → reduce2 v (a + b) = reduce2 v a + reduce2 v b := by
    intro a b ha hb
    rw [hDecompEq4 _ (add_mem ha hb), hDecompEq4 a ha, hDecompEq4 b hb, ← map_add]
    rfl
  have hMulHom : ∀ a b, a ∈ placeRing v → b ∈ placeRing v → reduce2 v (a * b) = reduce2 v a * reduce2 v b := by
    intro a b ha hb
    rw [hDecompEq4 _ (mul_mem ha hb), hDecompEq4 a ha, hDecompEq4 b hb, ← map_mul]
    rfl
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, hDecompEq4 _ (algebra_map_mem_place_ring v c)]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hAddHom _ _ (hmem p) (hmem q), hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, hMulHom _ _ (hmem p) (hxm i), hp]

theorem residue_independence_lift {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (n : ℕ) (z : Fin n → K)
    (hz : ∀ i, v.OrderGE (z i) 0) (hr : AlgebraicIndependent k fun i => reduce2 v (z i)) (a : K) (ha : v.ord2 a ≠ 0) :
    AlgebraicIndependent k (Fin.cons a z : Fin (n + 1) → K) := by
  have hDecompEq4 : ∀ b (h : b ∈ placeRing v), reduce2 v b = IsLocalRing.residue _ ⟨b, h⟩ := fun b h => by simp only [reduce2, h, ↓reduceDIte]
  have hReduce17 : ∀ b, v.OrderGE b 0 → reduce2 v b ≠ 0 → v.val b = 1 := by
    intro b hb hbProp
    have hbPlaceRing : b ∈ placeRing v := (Valuation.mem_valuationSubring_iff _ _).2 (v.ordGe_zero_iff.1 hb)
    refine le_antisymm (v.ordGe_zero_iff.1 hb) (not_lt.1 fun hlt => hbProp ?_)
    rw [hDecompEq4 b hbPlaceRing, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    have hmul : (⟨b, hbPlaceRing⟩ : placeRing v) * ((w⁻¹ : (placeRing v)ˣ) : placeRing v) = 1 := by rw [← hw]; exact w.mul_inv
    have h1 := congrArg (fun y : placeRing v => v.val (y : K)) hmul
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h1
    have h2 : v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 (((w⁻¹ : (placeRing v)ˣ) : placeRing v)).2
    have h3 : v.val b * v.val (((w⁻¹ : (placeRing v)ˣ) : placeRing v) : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
    exact absurd h1 (ne_of_lt h3)
  have hzi : AlgebraicIndependent k z := by
    rw [algebraicIndependent_iff] at hr ⊢
    intro P hP
    apply hr P
    rw [← residue_polynomial_eval v z hz P, hP, hDecompEq4 0 (zero_mem _)]
    exact map_zero _
  have hunit : ∀ q : Algebra.adjoin k (Set.range z), q ≠ 0 → v.val (q : K) = 1 := by
    intro q hq
    obtain ⟨P, hP⟩ : ∃ P, aeval z P = (q : K) := by
      have : (q : K) ∈ (MvPolynomial.aeval (R := k) z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact q.2
      obtain ⟨P, hP⟩ := this
      exact ⟨P, hP⟩
    have hq' : (q : K) ≠ 0 := fun h => hq (Subtype.ext h)
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP; exact hq' hP.symm
    have hNegOne2 : v.OrderGE (q : K) 0 := hP ▸ IndexSet.OrderGE.aeval hz P
    refine hReduce17 _ hNegOne2 ?_
    rw [← hP, residue_polynomial_eval v z hz P]
    exact fun h0 => hP0 ((algebraicIndependent_iff.1 hr) P h0)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hTransDegEq : Transcendental (Algebra.adjoin k (Set.range z)) a := by
    rw [transcendental_iff]
    intro p hp
    by_contra hp0
    have hNonzero : p.support.Nonempty := Polynomial.support_nonempty.2 hp0
    set d := v.ord2 a with hd
    let j := if 0 < d then p.support.min' hNonzero else p.support.max' hNonzero
    have hj : j ∈ p.support := by
      simp only [j]; split_ifs
      · exact p.support.min'_mem hNonzero
      · exact p.support.max'_mem hNonzero
    have hTerm11 : ∀ i ∈ p.support, v.val (algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i) =
        WithZero.exp (-((i : ℤ) * d)) := by
      intro i hi
      have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      have hc1 : v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) = 1 := hunit _ hc
      have hCoeffNeZero : ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [map_mul, map_pow, v.val_eq_measure ha0, ← hd]
      change v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) * _ = _
      rw [hc1, one_mul, ← WithZero.exp_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    have hsum : Polynomial.aeval a p = ∑ i ∈ p.support, algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hValEq14 : v.val (Polynomial.aeval a p) = WithZero.exp (-((j : ℤ) * d)) := by
      classical
      rw [hsum, Valuation.map_sum_eq_of_lt _ hj, hTerm11 j hj]
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      rw [hTerm11 i hi.1, hTerm11 j hj, WithZero.exp_lt_exp]
      have hij : i ≠ j := hi.2
      by_cases hDPos14 : 0 < d
      · have hle : j ≤ i := by
          simp only [j, hDPos14, ↓reduceIte]; exact p.support.min'_le i hi.1
        have hlt : (j : ℤ) < i := by exact_mod_cast lt_of_le_of_ne hle (Ne.symm hij)
        nlinarith
      · have hdn : d < 0 := lt_of_le_of_ne (not_lt.1 hDPos14) ha
        have hle : i ≤ j := by
          simp only [j, hDPos14, ↓reduceIte]; exact p.support.le_max' i hi.1
        have hlt : (i : ℤ) < j := by exact_mod_cast lt_of_le_of_ne hle hij
        nlinarith
    rw [hp, map_zero] at hValEq14
    exact WithZero.exp_ne_zero hValEq14.symm
  have hIndepOption := (hzi.option_iff_transcendental a).2 hTransDegEq
  refine (algebraicIndependent_equiv' (finSuccEquiv n) ?_).2 hIndepOption
  funext i
  cases i using Fin.cases <;> simp

theorem residue_of_mem_placeRing {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x : K}
    (hx : x ∈ placeRing v) : reduce2 v x = IsLocalRing.residue (placeRing v) ⟨x, hx⟩ := by
  simp [reduce2, hx]

theorem residue_of_val_le_one {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x : K}
    (hx : v.val x ≤ 1) : reduce2 v x = 0 ↔ v.val x < 1 := by
  have hx' : x ∈ placeRing v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  rw [residue_of_mem_placeRing v hx', IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun h1 => h ?_
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, h1, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro h hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h2 : v.val (x * (w : K)) = 1 := by
      have := congrArg (fun z : placeRing v => v.val (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := w.2
    rw [map_mul] at h2
    have : v.val x * v.val (w : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hw1) h
    rw [h2] at this
    exact lt_irrefl _ this

theorem residue_mul_of_val_le_one {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) {x y : K}
    (hx : v.val x ≤ 1) (hy : v.val y ≤ 1) :
    reduce2 v (x + y) = reduce2 v x + reduce2 v y ∧ reduce2 v (x * y) = reduce2 v x * reduce2 v y := by
  have hx' : x ∈ placeRing v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  have hy' : y ∈ placeRing v := (Valuation.mem_valuationSubring_iff _ _).2 hy
  refine ⟨?_, ?_⟩
  · rw [residue_of_mem_placeRing v (add_mem hx' hy'), residue_of_mem_placeRing v hx', residue_of_mem_placeRing v hy', ← map_add]
    rfl
  · rw [residue_of_mem_placeRing v (mul_mem hx' hy'), residue_of_mem_placeRing v hx', residue_of_mem_placeRing v hy', ← map_mul]
    rfl

theorem residue_sum_of_val_le_one {k K : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (s : Finset ℕ)
    (g : ℕ → K) (hg : ∀ e ∈ s, v.val (g e) ≤ 1) : reduce2 v (∑ e ∈ s, g e) = ∑ e ∈ s, reduce2 v (g e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (residue_of_val_le_one v (x := 0) (by simp)).2 (by simp)
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he]
    have hs : v.val (∑ i ∈ s, g i) ≤ 1 := Valuation.map_sum_le _ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [(residue_mul_of_val_le_one v (hg e (Finset.mem_insert_self e s)) hs).1,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem residue_family_card_bound {k K ι' : Type} [Field k] [Field K] [Algebra k K] (v : IndexSet k K) (p : K → Prop) (n : ℕ)
    (hp : ∀ f : Fin (n + 1) → K, (∀ i, p (f i)) → ¬ AlgebraicIndependent k f) (a : K) (ha : p a) (hao : v.ord2 a ≠ 0)
    (r : ι' → K) (hr : ∀ i, v.OrderGE (r i) 0) (hTransDegEq : (n : Cardinal) ≤ translateWitt k (Set.range fun i => reduce2 v (r i)))
    (σ : K) (hσ : v.val σ = 1) (hy : ∀ i, p (r i / σ)) (E : Finset ℕ) (hE : E.Nonempty) (ψ : ℕ → K)
    (hψ : ∀ e ∈ E, p (ψ e) ∧ v.val (ψ e) = 1) (hs : v.val (∑ e ∈ E, ψ e * σ ^ e) < 1) : False := by
  classical
  have hyv : ∀ i, v.val (r i / σ) ≤ 1 := fun i => by
    rw [map_div₀, hσ, div_one]; exact v.ordGe_zero_iff.1 (hr i)
  have hNe46 : σ ≠ 0 := by
    intro h
    rw [h, map_zero] at hσ
    exact zero_ne_one hσ
  have hValPowOne : ∀ e : ℕ, v.val (σ ^ e) = 1 := fun e => by rw [map_pow, hσ, one_pow]
  have hPowMap : ∀ e : ℕ, reduce2 v (σ ^ e) = reduce2 v σ ^ e := by
    intro e
    induction e with
    | zero =>
      have h1 := (residue_mul_of_val_le_one v (x := 1) (y := 1) (by simp) (by simp)).2
      simp only [mul_one, pow_zero] at h1 ⊢
      have h0 : reduce2 v (1 : K) ≠ 0 := by
        rw [Ne, residue_of_val_le_one v (by simp)]; simp
      exact (mul_eq_left₀ h0).mp h1.symm
    | succ e ih => rw [pow_succ, (residue_mul_of_val_le_one v (hValPowOne e).le hσ.le).2, ih, pow_succ]
  set G : Set (ControlData v) := Set.range (fun i => reduce2 v (r i / σ)) ∪ (fun e => reduce2 v (ψ e)) '' (E : Set ℕ) with hG
  set ρ := reduce2 v σ with hRhoDef
  have hDecompMem : ∀ e ∈ E, reduce2 v (ψ e) ∈ Algebra.adjoin k G := fun e he =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨e, he, rfl⟩)
  have hρ : IsAlgebraic (Algebra.adjoin k G) ρ := by
    obtain ⟨e0, he0⟩ := hE
    let c : ℕ → Algebra.adjoin k G := fun e => if h : e ∈ E then ⟨reduce2 v (ψ e), hDecompMem e h⟩ else 0
    refine ⟨∑ e ∈ E, Polynomial.C (c e) * Polynomial.X ^ e, ?_, ?_⟩
    · intro hQ
      have h1 := congrArg (fun q => Polynomial.coeff q e0) hQ
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
      simp only [Finset.sum_ite_eq, he0, ↓reduceIte] at h1
      have h2 : reduce2 v (ψ e0) = 0 := by
        have := congrArg Subtype.val h1
        simpa [c, he0] using this
      rw [residue_of_val_le_one v (hψ e0 he0).2.le, (hψ e0 he0).2] at h2
      exact lt_irrefl _ h2
    · have hsum : reduce2 v (∑ e ∈ E, ψ e * σ ^ e) = 0 :=
        (residue_of_val_le_one v hs.le).2 hs
      rw [residue_sum_of_val_le_one v E _ (fun e he => by rw [map_mul, (hψ e he).2, hValPowOne, one_mul])] at hsum
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        (residue_mul_of_val_le_one v (hψ e he).2.le (hValPowOne e).le).2, hPowMap]
      simp [c, he, ρ]
  set imageSet : Set (ControlData v) := Set.range fun i => reduce2 v (r i) with hAdjoinDef
  have hAlgebraicOver : ∀ x ∈ imageSet, IsAlgebraic (Algebra.adjoin k G) x := by
    rintro _ ⟨i, rfl⟩
    have hri : reduce2 v (r i) = reduce2 v (r i / σ) * ρ := by
      rw [hRhoDef, ← (residue_mul_of_val_le_one v (hyv i) hσ.le).2, div_mul_cancel₀ _ hNe46]
    have hMem133 : reduce2 v (r i) ∈ Algebra.adjoin k (insert ρ G) := by
      rw [hri]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩)))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    have h1 : IsAlgebraic (Algebra.adjoin k (insert ρ G)) (reduce2 v (r i)) :=
      isAlgebraic_algebraMap (⟨_, hMem133⟩ : Algebra.adjoin k (insert ρ G))
    refine h1.adjoin_of_forall_isAlgebraic ?_
    rintro x ⟨hx, hxNotMem⟩
    rcases hx with rfl | hx
    · exact hρ
    · exact absurd hx hxNotMem
  have hfR : FaithfulSMul k (ControlData v) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (ControlData v)).injective
  have hFaithful : FaithfulSMul k (IntermediateField.adjoin k imageSet) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (IntermediateField.adjoin k imageSet)).injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (IntermediateField.adjoin k imageSet)
  have hCardLe : Cardinal.mk (Fin n) ≤ Cardinal.mk b := by
    rw [hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact hTransDegEq
  obtain ⟨emb⟩ := hCardLe
  let z : Fin n → ControlData v := fun i => ((emb i : b) : IntermediateField.adjoin k imageSet)
  have hIndep31 : AlgebraicIndependent k z :=
    (hb.1.comp emb emb.injective).map' (f := (IntermediateField.adjoin k imageSet).val) (IntermediateField.adjoin k imageSet).val.injective
  have hAlg6 : ∀ i, IsAlgebraic (Algebra.adjoin k G) (z i) := by
    intro i
    have h1 : IsAlgebraic (IntermediateField.adjoin k imageSet) (z i) :=
      isAlgebraic_algebraMap ((emb i : b) : IntermediateField.adjoin k imageSet)
    rw [IntermediateField.isAlgebraic_adjoin_iff] at h1
    exact h1.adjoin_of_forall_isAlgebraic fun x hx => hAlgebraicOver x hx.1
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k (ControlData v)).exists_isBasis G
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  have hIsBasis : (AlgebraicIndependent.matroid k (ControlData v)).IsBasis B (G ∪ Set.range z) := by
    refine AlgebraicIndependent.matroid_isBasis_iff.2 ⟨hB.1, hB.2.1.trans Set.subset_union_left, ?_⟩
    rintro x (hx | ⟨i, rfl⟩)
    · exact hB.2.2 x hx
    · exact (hAlg6 i).adjoin_of_forall_isAlgebraic fun x hx => hB.2.2 x hx.1
  have hDataZ : (AlgebraicIndependent.matroid k (ControlData v)).Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.2 hIndep31.to_subtype_range
  have hcard := hDataZ.cardinalMk_le_isBasis hIsBasis Set.subset_union_right
  rw [Cardinal.mk_range_eq z hIndep31.injective] at hcard
  obtain ⟨cardEquiv⟩ := hcard
  have hlift : ∀ g ∈ G, ∃ w, p w ∧ v.OrderGE w 0 ∧ reduce2 v w = g := by
    rintro g (⟨i, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨_, hy i, v.ordGe_zero_iff.2 (hyv i), rfl⟩
    · exact ⟨_, (hψ e he).1, v.ordGe_zero_iff.2 (hψ e he).2.le, rfl⟩
  choose w hwp hUpperTail3 hComp18 using fun i : Fin n => hlift _ (hB.2.1 (cardEquiv i).2)
  have hres : AlgebraicIndependent k fun i => reduce2 v (w i) := by
    have : (fun i => reduce2 v (w i)) = (fun x : B => (x : ControlData v)) ∘ cardEquiv := funext fun i => hComp18 i
    rw [this]
    exact hB.1.comp cardEquiv cardEquiv.injective
  refine hp _ ?_ (residue_independence_lift v n w hUpperTail3 hres a hao)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using hwp j

theorem scaled_mem_fullField {g : Ω} {e : ℤ} (h : T.scaledMem u g e) : g ∈ T.fullField u := by
  have h0 : T.s u 0 ≠ 0 := (T.x_transcendence_basis_of_generators u).1.ne_zero 0
  have h1 : g / T.s u 0 ^ e ∈ T.fullField u := T.baseField_le_fullField u h
  have h2 : T.s u 0 ^ e ∈ T.fullField u := zpow_mem (T.coord_mem_fullField u 0) e
  have h3 : g = g / T.s u 0 ^ e * T.s u 0 ^ e := by
    rw [div_mul_cancel₀]
    exact zpow_ne_zero e h0
  rw [h3]
  exact mul_mem h1 h2

theorem integral_coe_of_coord_integral (x : T.fullField u) (hx : IsIntegral (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))) x) :
    T.Int u (x : Ω) := by
  have hMapEq : (Algebra.adjoin Qbar (Set.range (T.coordElem2 u))).map (T.fullField u).val =
      Algebra.adjoin Qbar (Set.range (T.s u)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hmem : ∀ y : Algebra.adjoin Qbar (Set.range (T.coordElem2 u)),
      ((y : T.fullField u) : Ω) ∈ Algebra.adjoin Qbar (Set.range (T.s u)) := fun y =>
    hMapEq ▸ Subalgebra.mem_map.2 ⟨y, y.2, rfl⟩
  let φ : Algebra.adjoin Qbar (Set.range (T.coordElem2 u)) →+* Algebra.adjoin Qbar (Set.range (T.s u)) :=
    { toFun := fun y => ⟨_, hmem y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (T.fullField u).val.toRingHom rfl hx

theorem basis_coord_ne_zero2 (a : Fin (T.t + 1)) : T.s u a ≠ 0 := (T.x_transcendence_basis_of_generators u).1.ne_zero a

theorem scaledMem_basis_coord (a : Fin (T.t + 1)) : T.scaledMem u (T.s u a) 1 := by
  have key : ∀ g ∈ Submodule.span Qbar (Set.range (T.w u)), g / T.s u 0 ∈ T.Φ u := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := (T.homogeneous_eval_scaled_and_integral (u := u) (isHomogeneous_X Qbar i)).1
      simpa [scaledMem] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_div_assoc]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) hx
  have := key _ (T.sMemSpan u a)
  simpa [scaledMem] using this

theorem scaled_div_basis_pow_mem {g : Ω} {e : ℤ} (h : T.scaledMem u g e) (a : Fin (T.t + 1)) : g / T.s u a ^ e ∈ T.Φ u := by
  have h0 := T.basis_coord_ne_zero2 (u := u) 0
  have ha := T.basis_coord_ne_zero2 (u := u) a
  have h1 : T.s u a / T.s u 0 ∈ T.Φ u := by simpa [scaledMem] using T.scaledMem_basis_coord (u := u) a
  have : g / T.s u a ^ e = (g / T.s u 0 ^ e) / (T.s u a / T.s u 0) ^ e := by
    rw [div_zpow]
    field_simp
  rw [this]
  exact div_mem h (zpow_mem h1 e)

theorem ratio_field_family_dependent (f : Fin (T.t + 1) → T.fullField u) (hf : ∀ i, (f i : Ω) ∈ T.Φ u) :
    ¬ AlgebraicIndependent Qbar f := by
  intro hind
  let g : Fin (T.t + 1) → T.Φ u := fun i => ⟨f i, hf i⟩
  have hg : AlgebraicIndependent Qbar g :=
    AlgebraicIndependent.of_comp (IntermediateField.inclusion (T.baseField_le_fullField u)) (by exact hind)
  have := hg.cardinalMk_le_trdeg
  rw [T.trdeg_ratio_field u, Cardinal.mk_fin] at this
  norm_cast at this
  omega

theorem succ_le_trdeg_fullField : ((T.t + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (T.fullField u) := by
  have hind : AlgebraicIndependent Qbar (T.coordElem2 u) :=
    AlgebraicIndependent.of_comp (T.fullField u).val (by exact (T.x_transcendence_basis_of_generators u).1)
  simpa using hind.cardinalMk_le_trdeg

theorem le_trdeg_coord_residues {v : IndexSet Qbar (T.fullField u)} (hWitness : isDivisorialOver (T.coordElem2 u) v) :
    (T.t : Cardinal) ≤ translateWitt Qbar (Set.range fun a => reduce2 v (T.coordElem2 u a)) := by
  have h := hWitness.2
  have h2 := T.succ_le_trdeg_fullField (u := u)
  rw [← h] at h2
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans (Cardinal.natCast_lt_aleph0))
  rw [hm] at hlt h2
  norm_cast at hlt h2
  omega

theorem exists_coord_val_eq_one {v : IndexSet Qbar (T.fullField u)} (hWitness : isDivisorialOver (T.coordElem2 u) v) : ∃ a, v.val (T.coordElem2 u a) = 1 := by
  by_contra hno
  push Not at hno
  have hz : ∀ a, reduce2 v (T.coordElem2 u a) = 0 := by
    intro a
    have hle : v.val (T.coordElem2 u a) ≤ 1 := v.ordGe_zero_iff.1 (hWitness.1 a)
    have hlt : v.val (T.coordElem2 u a) < 1 := lt_of_le_of_ne hle (hno a)
    have hmem : (T.coordElem2 u a) ∈ placeRing v := hle
    rw [reduce2, dif_pos hmem]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v.val)).2 hlt)
  have hTransDegEq := T.le_trdeg_coord_residues hWitness
  have hbot : IntermediateField.adjoin Qbar (Set.range fun a => reduce2 v (T.coordElem2 u a)) = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show reduce2 v (T.coordElem2 u a) ∈ ((⊥ : IntermediateField Qbar (ControlData v)) : Set (ControlData v))
    rw [hz a]
    exact zero_mem _
  have h0 : translateWitt Qbar (Set.range fun a => reduce2 v (T.coordElem2 u a)) = 0 := by
    unfold translateWitt
    rw [hbot]
    exact le_antisymm ((trdeg_le_of_injective (IntermediateField.botEquiv Qbar (ControlData v)).toAlgHom
      (IntermediateField.botEquiv Qbar (ControlData v)).injective).trans_eq trdeg_eq_zero) zero_le
  rw [h0] at hTransDegEq
  have := T.hTPos26
  norm_cast at hTransDegEq
  omega

theorem place_bound_scaled_components {v} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) (c : ℕ →₀ Ω) (hc : ∀ e, T.scaledMem u (c e) e) (x : T.fullField u)
    (hx : (x : Ω) = c.sum (fun _ y => y)) (e : ℕ) : v.val ⟨c e, T.scaled_mem_fullField (hc e)⟩ ≤ v.val x := by
  classical
  by_contra hlt
  push Not at hlt
  let f : ℕ → T.fullField u := fun e => ⟨c e, T.scaled_mem_fullField (hc e)⟩
  have hfe : ∀ e, ((f e : T.fullField u) : Ω) = c e := fun e => rfl
  have hxs : x = ∑ e ∈ c.support, f e := by
    apply Subtype.ext
    rw [hx, Finsupp.sum]
    push_cast
    rfl
  change v.val x < v.val (f e) at hlt
  have heSupp : e ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    have : f e = 0 := Subtype.ext (by simp [hfe, h0])
    rw [this, map_zero] at hlt
    exact not_lt_zero hlt
  obtain ⟨e0, he0, hmax⟩ := c.support.exists_max_image (fun e => v.val (f e)) ⟨e, heSupp⟩
  have hxm : v.val x < v.val (f e0) := lt_of_lt_of_le hlt (hmax e heSupp)
  have hm0 : v.val (f e0) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxm)
  obtain ⟨a, ha⟩ := T.exists_coord_val_eq_one hWitness.1
  have hNe46 : T.coordElem2 u a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact zero_ne_one ha
  have hFormNe : f e0 ≠ 0 := by
    intro h0
    apply hm0
    rw [h0, map_zero]
  have hQuotNeZero : f e0 / T.coordElem2 u a ^ e0 ≠ 0 := div_ne_zero hFormNe (pow_ne_zero _ hNe46)
  have hValDiv : v.val (f e0 / T.coordElem2 u a ^ e0) = v.val (f e0) := by
    rw [map_div₀, map_pow, ha, one_pow, div_one]
  obtain ⟨b, hbMem2, hbSpec⟩ := hWitness.2
  refine residue_family_card_bound v (fun y : T.fullField u => (y : Ω) ∈ T.Φ u) T.t T.ratio_field_family_dependent b hbMem2 hbSpec (T.coordElem2 u)
    hWitness.1.1 (T.le_trdeg_coord_residues hWitness.1) (T.coordElem2 u a) ha ?_ (c.support.filter fun e' => v.val (f e') = v.val (f e0))
    ⟨e0, Finset.mem_filter.2 ⟨he0, rfl⟩⟩ (fun e' => f e' / (T.coordElem2 u a ^ e' * (f e0 / T.coordElem2 u a ^ e0))) ?_ ?_
  · intro i
    have q := T.scaled_div_basis_pow_mem (T.scaledMem_basis_coord (u := u) i) a
    simpa [coordElem2] using q
  · intro e' hOneLeE4
    constructor
    · have hScaledMem := T.scaled_div_basis_pow_mem (hc e') a
      have hScaledMemBase := T.scaled_div_basis_pow_mem (hc e0) a
      rw [zpow_natCast] at hScaledMem hScaledMemBase
      have : (((f e' / (T.coordElem2 u a ^ e' * (f e0 / T.coordElem2 u a ^ e0))) : T.fullField u) : Ω) =
          (c e' / T.s u a ^ e') / (c e0 / T.s u a ^ e0) := by
        simp only [IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_pow, hfe, coordElem2]
        ring
      show _ ∈ T.Φ u
      rw [this]
      exact div_mem hScaledMem hScaledMemBase
    · rw [map_div₀, map_mul, map_pow, ha, one_pow, one_mul, hValDiv, (Finset.mem_filter.1 hOneLeE4).2, div_self hm0]
  · have hTerm11 : ∀ e', f e' / (T.coordElem2 u a ^ e' * (f e0 / T.coordElem2 u a ^ e0)) * T.coordElem2 u a ^ e' =
        f e' / (f e0 / T.coordElem2 u a ^ e0) := by
      intro e'
      field_simp
    simp_rw [hTerm11]
    rw [← Finset.sum_div, map_div₀, hValDiv]
    have hsplit : ∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e' =
        x - ∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e' := by
      rw [hxs, ← Finset.sum_filter_add_sum_filter_not c.support (fun e' => v.val (f e') = v.val (f e0))]
      ring
    have hOffValLt : v.val (∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e') < v.val (f e0) :=
      Valuation.map_sum_lt _ hm0 (fun e' hOneLeE4 => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hOneLeE4
        exact lt_of_le_of_ne (hmax e' h1) h2)
    have hEqValLt : v.val (∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e') < v.val (f e0) := by
      rw [hsplit]
      exact Valuation.map_sub_lt _ hxm hOffValLt
    exact (div_lt_one₀ (zero_lt_iff.2 hm0)).2 hEqValLt

theorem exists_scaled_place_separator {v v'} (hWitness : T.IsDivisorialWithNontrivialRestriction u v) (hv' : T.IsDivisorialWithNontrivialRestriction u v') (h : v ≠ v') : ∃ (s : T.fullField u) (e : ℕ), v.val s = 1 ∧
    v'.val s < 1 ∧ T.Int u s ∧ T.scaledMem u s e := by
  have := T.full_finiteDimensional_over_coords u
  obtain ⟨x, hxi, hv1, hxSpec⟩ := exists_integral_separating_places (T.coordElem2 u) hWitness.1 hv'.1 h
  obtain ⟨c, hcx, hc⟩ := T.exists_integral_scaled_decomposition x.2 (T.integral_coe_of_coord_integral x hxi)
  have key : ∃ e, 1 ≤ v.val ⟨c e, T.scaled_mem_fullField (hc e).2⟩ := by
    by_contra hNonzero
    push Not at hNonzero
    have hsum : (x : T.fullField u) = ∑ e ∈ c.support, (⟨c e, T.scaled_mem_fullField (hc e).2⟩ : T.fullField u) := by
      apply Subtype.ext
      rw [hcx]
      simp [Finsupp.sum]
    have : v.val x < 1 := by
      rw [hsum]
      exact Valuation.map_sum_lt _ one_ne_zero (fun e _ => hNonzero e)
    rw [hv1] at this
    exact lt_irrefl _ this
  obtain ⟨e, he⟩ := key
  refine ⟨⟨c e, T.scaled_mem_fullField (hc e).2⟩, e, le_antisymm ?_ he,
    lt_of_le_of_lt (T.place_bound_scaled_components hv' c (fun e => (hc e).2) x hcx e) hxSpec, (hc e).1, (hc e).2⟩
  rw [← hv1]
  exact T.place_bound_scaled_components hWitness c (fun e => (hc e).2) x hcx e
theorem span_div_span_mem_ratio_field (x y : Ω) (hx : x ∈ Submodule.span Qbar (Set.range (T.w u)))
    (hy : y ∈ Submodule.span Qbar (Set.range (T.w u))) (hy0 : y ≠ 0) : x / y ∈ T.Φ u := by
  have hw : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0
    have h' : Set.range (T.w u) ⊆ ((⊥ : Submodule Qbar Ω) : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      simp [h j]
    simpa using Submodule.span_le.2 h' hy
  obtain ⟨j, hj⟩ := hw
  have key : ∀ z ∈ Submodule.span Qbar (Set.range (T.w u)), z / T.w u j ∈ T.Φ u := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact subset_adjoin Qbar _ (Or.inl ⟨i, j, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
  have e : x / y = (x / T.w u j) / (y / T.w u j) := by field_simp
  rw [e]
  exact div_mem (key x hx) (key y hy)

theorem valuation_extension_along_field_map {k K L Γ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] (φ : K →ₐ[k] L) (v : IndexSet k K) (ν : Valuation L Γ)
    (h1 : ∀ c, ν (φ c) ≤ 1 ↔ v.val c ≤ 1) (h2 : ∀ a, ∃ c, ν a = ν (φ c)) :
    ∃ w : IndexSet k L, (∀ a b, w.val a ≤ w.val b ↔ ν a ≤ ν b) ∧ ∀ c, w.val (φ c) = v.val c := by
  have hK : ∀ c c', ν (φ c) ≤ ν (φ c') ↔ v.val c ≤ v.val c' := by
    intro c c'
    by_cases hc' : c' = 0
    · subst hc'
      simp
    · have h0 : v.val c' ≠ 0 := by simpa using hc'
      have hValNeZero : ν (φ c') ≠ 0 := by simpa using hc'
      rw [← div_le_one₀ (zero_lt_iff.2 hValNeZero), ← map_div₀ ν, ← map_div₀ φ, h1, map_div₀,
        div_le_one₀ (zero_lt_iff.2 h0)]
  obtain ⟨ch, hch⟩ : ∃ ch : L → K, ∀ a, ν a = ν (φ (ch a)) :=
    ⟨fun a => (h2 a).choose, fun a => (h2 a).choose_spec⟩
  have hValIff : ∀ a b, v.val (ch a) ≤ v.val (ch b) ↔ ν a ≤ ν b := by
    intro a b
    rw [hch a, hch b, hK]
  have heq : ∀ a b, ν a = ν b → v.val (ch a) = v.val (ch b) :=
    fun a b h => le_antisymm ((hValIff a b).2 h.le) ((hValIff b a).2 h.ge)
  have hφ : ∀ c, v.val (ch (φ c)) = v.val c :=
    fun c => le_antisymm ((hK _ _).1 (hch (φ c)).ge) ((hK _ _).1 (hch (φ c)).le)
  let val : Valuation L (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (ch a)
      map_zero' := by simpa using hφ 0
      map_one' := by simpa using hφ 1
      map_mul' := fun a b => by
        show v.val (ch (a * b)) = v.val (ch a) * v.val (ch b)
        rw [← map_mul v.val, ← hφ (ch a * ch b)]
        apply heq
        rw [map_mul φ, map_mul ν, map_mul ν, ← hch a, ← hch b]
      map_add_le_max' := fun a b => by
        show v.val (ch (a + b)) ≤ max (v.val (ch a)) (v.val (ch b))
        rcases le_total (ν a) (ν b) with h | h
        · rw [max_eq_right ((hValIff a b).2 h)]
          exact (hValIff _ _).2 ((ν.map_add a b).trans (max_eq_right h).le)
        · rw [max_eq_left ((hValIff b a).2 h)]
          exact (hValIff _ _).2 ((ν.map_add a b).trans (max_eq_left h).le) }
  refine ⟨⟨val, ?_, ?_⟩, fun a b => hValIff a b, fun c => hφ c⟩
  · intro n
    obtain ⟨c, rfl⟩ := v.surj n
    exact ⟨φ c, hφ c⟩
  · intro c hc
    show v.val (ch (algebraMap k L c)) = 1
    rw [← φ.commutes c, hφ]
    exact v.const c hc

theorem exists_unramified_normalized_lift (v : IndexSet Qbar (T.Φ u)) : ∃ w : IndexSet Qbar (T.fullField u), liesOverWithRamification (inclusion (T.baseField_le_fullField u)) w v 1 ∧
    (∀ a, w.OrderGE (T.coordElem2 u a) 0) ∧ ∃ a, w.ord2 (T.coordElem2 u a) = 0 := by
  classical
  obtain ⟨hTransDegEq, hsup⟩ := T.first_coord_transcendental_and_sup u
  have hs0 : T.s u 0 ≠ 0 := hTransDegEq.ne_zero
  have hr : ∀ a, T.s u a / T.s u 0 ∈ T.Φ u :=
    fun a => T.span_div_span_mem_ratio_field _ _ (T.sMemSpan u a) (T.sMemSpan u 0) hs0
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨_, hr a⟩
  have e1 : ∀ a, T.s u a = (r a : Ω) * T.s u 0 := fun a => by
    show T.s u a = T.s u a / T.s u 0 * T.s u 0
    rw [div_mul_cancel₀ _ hs0]
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => v.val (r a)) Finset.univ_nonempty
  have hrNeZero2 : r b ≠ 0 := by
    intro h
    have h1 := hb 0 (Finset.mem_univ _)
    have hr0 : r 0 = 1 := Subtype.ext (div_self hs0)
    simp [h, hr0] at h1
  have hrCastNeZero : (r b : Ω) ≠ 0 := fun h => hrNeZero2 (Subtype.ext h)
  have hsa : ∀ a, T.s u a = algebraMap (T.Φ u) Ω (r a / r b) * T.s u b := by
    intro a
    rw [e1 a, e1 b, map_div₀]
    show _ = (r a : Ω) / (r b : Ω) * ((r b : Ω) * T.s u 0)
    field_simp
  have hTranscendental : Transcendental (T.Φ u) (T.s u b) := by
    intro halg
    apply hTransDegEq
    rw [e1 b] at halg
    exact IsAlgebraic.of_mul (y := algebraMap (T.Φ u) Ω (r b))
      (mem_nonZeroDivisors_of_ne_zero hrCastNeZero) (isAlgebraic_algebraMap _) halg
  have hind : AlgebraicIndependent (T.Φ u) (fun _ : Unit => T.s u b) :=
    algebraicIndependent_unique_type_iff.2 hTranscendental
  obtain ⟨O, hO, hG⟩ := exists_valuation_extension_sup_coeff (placeRing v) (fun _ : Unit => T.s u b) hind
  have hmem : ∀ c : T.Φ u, O.valuation (algebraMap (T.Φ u) Ω c) ≤ 1 ↔ v.val c ≤ 1 := by
    intro c
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hO]
    exact Iff.rfl
  have hEvalConst : ∀ P : MvPolynomial Unit (T.Φ u), ∃ c : T.Φ u,
      O.valuation (aeval (fun _ : Unit => T.s u b) P) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro P
    rcases P.support.eq_empty_or_nonempty with h | h
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.support_eq_empty.1 h]
      simp
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h
        (fun α => O.valuation (algebraMap (T.Φ u) Ω (P.coeff α)))
      exact ⟨P.coeff α, by rw [hG, hα]⟩
  have hx1 : O.valuation (T.s u b) = 1 := by
    have := hG (MvPolynomial.X ())
    rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X] at this
    simpa using this
  have hValEq14 : ∀ a : T.fullField u, ∃ c : T.Φ u, O.valuation (a : Ω) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro a
    have hF : T.fullField u ≤ (adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).restrictScalars Qbar := by
      rw [← hsup]
      refine sup_le (fun z hz => ?_) ?_
      · exact (IntermediateField.mem_restrictScalars Qbar).2
          ((adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).algebraMap_mem ⟨z, hz⟩)
      · rw [adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
        have e : T.s u 0 = algebraMap (T.Φ u) Ω (r b)⁻¹ * T.s u b := by
          rw [e1 b, map_inv₀, ← mul_assoc]
          show T.s u 0 = ((r b : Ω))⁻¹ * (r b : Ω) * T.s u 0
          rw [inv_mul_cancel₀ hrCastNeZero, one_mul]
        rw [e]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨(), rfl⟩)
    have ha := hF a.2
    rw [IntermediateField.mem_restrictScalars, mem_adjoin_iff_div,
      Algebra.adjoin_range_eq_range_aeval] at ha
    simp only [AlgHom.mem_range] at ha
    obtain ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, hpq⟩ := ha
    obtain ⟨cp, hp⟩ := hEvalConst P
    obtain ⟨denom, hq⟩ := hEvalConst Q
    refine ⟨cp / denom, ?_⟩
    rw [hpq, map_div₀, hp, hq, map_div₀ (algebraMap (T.Φ u) Ω), map_div₀ O.valuation]
  obtain ⟨w, hw, hwEq⟩ := valuation_extension_along_field_map (inclusion (T.baseField_le_fullField u)) v
    (O.valuation.comap (algebraMap (T.fullField u) Ω)) (fun c => hmem c) (fun a => hValEq14 a)
  refine ⟨w, ⟨Nat.one_pos, fun c => ?_⟩, fun a => ?_, b, ?_⟩
  · simp [IndexSet.ord2, hwEq]
  · rw [IndexSet.ordGe_zero_iff, ← map_one w.val, hw]
    show O.valuation (T.s u a) ≤ O.valuation 1
    rw [hsa a, map_mul, hx1, mul_one, map_one, hmem, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (by simpa using hrNeZero2))]
    exact hb a (Finset.mem_univ _)
  · have hν : (O.valuation.comap (algebraMap (T.fullField u) Ω)) (T.coordElem2 u b) =
        (O.valuation.comap (algebraMap (T.fullField u) Ω)) 1 := by
      show O.valuation (T.s u b) = O.valuation 1
      rw [hx1, map_one]
    have h : w.val (T.coordElem2 u b) = 1 := by
      rw [← map_one w.val]
      exact le_antisymm ((hw _ _).2 hν.le) ((hw _ _).2 hν.ge)
    simp [IndexSet.ord2, h]
theorem derivation_aeval_chain_rule6 {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra Qbar Ω] (D : Derivation Qbar Ω Ω)
    (y : σ → Ω) (P : MvPolynomial σ Qbar) : D (aeval y P) = ∑ j, aeval y (pderiv j P) * D (y j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, aeval_X, pderiv_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, add_comm]

theorem derivation_aeval_sum_pderiv {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra Qbar Ω] (D : Derivation Qbar Ω Ω)
    (y : σ → Ω) (t : Ω) (q : Polynomial (MvPolynomial σ Qbar)) :
    D ((q.map (aeval y).toRingHom).eval t) = (q.derivative.map (aeval y).toRingHom).eval t * D t +
      ∑ j, (∑ k ∈ Finset.range (q.natDegree + 1), aeval y (pderiv j (q.coeff k)) * t ^ k) * D (y j) := by
  classical
  have hN : (q.map (aeval y).toRingHom).natDegree < q.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  rw [← Polynomial.derivative_map, Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ hN,
    Polynomial.eval_eq_sum_range' hN, map_sum]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    derivation_aeval_chain_rule6, smul_eq_mul, nsmul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem scheme_relation_coeff_substitution (S : Scheme2 Qbar) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι Qbar))
    (hχ : ∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) (k : ℕ) :
    (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[k] χ)).IsHomogeneous (χ.natDegree - k) := by
  classical
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hj : j + k ≤ χ.natDegree
  · have h1 : (bind₁ S.F ((j + k).descFactorial k • χ.coeff (j + k))).IsHomogeneous (χ.natDegree - (j + k)) := by
      rw [map_nsmul]
      have := (mem_homogeneousSubmodule _ _).mpr (hχ (j + k))
      exact (mem_homogeneousSubmodule _ _).mp (nsmul_mem this _)
    have h2 := h1.mul (isHomogeneous_X_pow i j)
    have h3 : χ.natDegree - (j + k) + j = χ.natDegree - k := by omega
    rw [h3] at h2
    simpa using h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [isHomogeneous_zero]

theorem valuation_subring_field_restriction (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω)
    (E : IntermediateField Qbar Ω) (v : IndexSet Qbar E) (hWitness : O.comap (algebraMap E Ω) = placeRing v) (x y : E) :
    O.valuation (x : Ω) ≤ O.valuation (y : Ω) ↔ v.val x ≤ v.val y := by
  have h1 : (O.valuation.comap (algebraMap E Ω)).IsEquiv v.val := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    have : z ∈ O.comap (algebraMap E Ω) ↔ z ∈ placeRing v := by rw [hWitness]
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    exact this
  exact h1 x y

theorem restricted_valuation_values_covered (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω)
    (E : IntermediateField Qbar Ω) (v : IndexSet Qbar E) (hWitness : O.comap (algebraMap E Ω) = placeRing v) (x y : E)
    (h : O.valuation (x : Ω) = O.valuation (y : Ω)) : v.val x = v.val y :=
  le_antisymm ((valuation_subring_field_restriction Ω O E v hWitness x y).1 h.le) ((valuation_subring_field_restriction Ω O E v hWitness y x).1 h.ge)

theorem valuation_coverage_field_extension (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω) (E E' : IntermediateField Qbar Ω)
    (hle : E ≤ E') (v : IndexSet Qbar E) (hWitness : O.comap (algebraMap E Ω) = placeRing v) (h : valuesCoveredBy O E' E) :
    ∃ v' : IndexSet Qbar E', O.comap (algebraMap E' Ω) = placeRing v' := by
  have hb : ∀ a : E', ∃ b : E, O.valuation (a : Ω) = O.valuation (b : Ω) := by
    intro a
    obtain ⟨b, hbMem, hb⟩ := h a a.2
    exact ⟨⟨b, hbMem⟩, hb⟩
  choose b hb using hb
  have K := valuation_subring_field_restriction Ω O E v hWitness
  have K' := restricted_valuation_values_covered Ω O E v hWitness
  let val' : Valuation E' (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (b a)
      map_zero' := by
        show v.val (b 0) = 0
        rw [K' (b 0) 0 (by rw [← hb]; simp)]; simp
      map_one' := by
        show v.val (b 1) = 1
        rw [K' (b 1) 1 (by rw [← hb]; simp)]; simp
      map_mul' := by
        intro x y
        show v.val (b (x * y)) = v.val (b x) * v.val (b y)
        rw [← map_mul]
        apply K'
        rw [← hb]
        push_cast
        rw [map_mul, map_mul, hb, hb]
      map_add_le_max' := by
        intro x y
        show v.val (b (x + y)) ≤ max (v.val (b x)) (v.val (b y))
        have hxy : O.valuation ((b (x + y) : E) : Ω) ≤ max (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) := by
          rw [← hb, ← hb, ← hb]
          push_cast
          exact O.valuation.map_add _ _
        rcases le_total (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) with hl | hl
        · rw [max_eq_right hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_right _ _)
        · rw [max_eq_left hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_left _ _) }
  refine ⟨⟨val', ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨c, hc⟩ := v.surj z
    refine ⟨⟨c, hle c.2⟩, ?_⟩
    show v.val (b ⟨c, hle c.2⟩) = z
    rw [← hc]
    apply K'
    rw [← hb]
  · intro c hc
    show v.val (b (algebraMap Qbar E' c)) = 1
    rw [K' _ (algebraMap Qbar E c) (by rw [← hb]; rfl)]
    exact v.const c hc
  · ext a
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]
    show O.valuation (a : Ω) ≤ 1 ↔ v.val (b a) ≤ 1
    rw [hb, ← map_one v.val, ← K]
    simp

theorem valuation_mem_of_isIntegral (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g : Ω) (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hg
  rw [← hx]; exact x.2

theorem isIntegral_of_mem_adjoin_inv2 (Ω : Type) [Field Ω] (R : Type) [CommRing R] [Algebra R Ω] (g : Ω)
    (hg : g ∈ Algebra.adjoin R {g⁻¹}) : IsIntegral R g := by
  by_cases h0 : g = 0
  · rw [h0]; exact isIntegral_zero
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨p, hp⟩ := hg
  let _ : Invertible g⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
  have key := Polynomial.eval₂_reflect_mul_pow (algebraMap R Ω) g⁻¹ p.natDegree p le_rfl
  have hinv : (⅟ g⁻¹ : Ω) = g := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at key
  refine ⟨Polynomial.X ^ (p.natDegree + 1) - p.reflect p.natDegree, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    calc (p.reflect p.natDegree).degree ≤ ((p.reflect p.natDegree).natDegree : WithBot ℕ) :=
          Polynomial.degree_le_natDegree
      _ < ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
          have := (Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p))
          exact_mod_cast (by omega)
  · have hp' : Polynomial.eval₂ (algebraMap R Ω) g⁻¹ p = g := by
      simpa [Polynomial.aeval_def] using hp
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero]
    have h2 : Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) = g * g ^ p.natDegree := by
      rw [hp'] at key
      calc Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree)
          = Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * (g⁻¹ ^ p.natDegree * g ^ p.natDegree) := by
            rw [← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
        _ = (Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * g⁻¹ ^ p.natDegree) * g ^ p.natDegree := by
            ring
        _ = g * g ^ p.natDegree := by rw [key]
    rw [h2, pow_succ, mul_comm]

theorem scheme_coords_mem_valuation_ring (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (y : S.ι → Ω) (hy : S.On2 y)
    (O : ValuationSubring Ω) (hO : Over Qbar O) (hinl : ∀ i, y (Sum.inl i) ∈ O) (j : Fin S.M) :
    y (Sum.inr j) ∈ O := by
  obtain ⟨χ, hm, hχ⟩ := S.integral j
  have h0 := hy hχ
  rw [defectIdeal, RingHom.mem_ker] at h0
  let ψ : MvPolynomial (Fin S.n) Qbar →+* O :=
    MvPolynomial.eval₂Hom ((algebraMap Qbar Ω).codRestrict O hO) (fun i => ⟨y (Sum.inl i), hinl i⟩)
  have hcomp : (algebraMap O Ω).comp ψ =
      ((aeval y).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) Qbar →ₐ[Qbar] S.R).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
      rfl
    · intro i; simp [ψ]
  apply valuation_mem_of_isIntegral Ω O
  refine ⟨χ.map ψ, hm.map ψ, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) Qbar →ₐ[Qbar] S.R).toRingHom
    (aeval y).toRingHom (X (Sum.inr j))
  have h2 : (aeval (R := Qbar) y).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
  rw [← h2]
  exact h1.symm.trans h0

theorem scheme_coord_integral_over_image (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (y : S.ι → Ω) (hy : S.On2 y) (j : S.ι) :
    IsIntegral (Algebra.adjoin Qbar (Set.range (S.map_mem2 y))) (y j) := by
  set R := Algebra.adjoin Qbar (Set.range (S.map_mem2 y)) with hR
  by_contra hg
  have hYjNe : y j ≠ 0 := fun h => hg (by rw [h]; exact isIntegral_zero)
  set B := Algebra.adjoin R {(y j)⁻¹} with hB
  have hgB : y j ∉ B := fun h => hg (isIntegral_of_mem_adjoin_inv2 Ω R (y j) h)
  let subringB : Subring Ω := B.toSubring
  let gi : subringB := ⟨(y j)⁻¹, Algebra.subset_adjoin rfl⟩
  have hGiNotUnit : ¬ IsUnit gi := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    apply hgB
    have hb' : (y j)⁻¹ * (b : Ω) = 1 := congrArg Subtype.val hb
    have : (b : Ω) = y j := by
      field_simp at hb'
      exact hb'
    rw [← this]; exact b.2
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {gi}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  let _ := Ideal.Quotient.field M
  let ξ : subringB →+* AlgebraicClosure (subringB ⧸ M) := (algebraMap (subringB ⧸ M) (AlgebraicClosure (subringB ⧸ M))).comp (Ideal.Quotient.mk M)
  obtain ⟨O, hBSubset, hCombined, hXi, hz⟩ := exists_valuationSubring_extending_hom subringB ξ
  have hInvLt : O.valuation (y j)⁻¹ < 1 := by
    have := (hz ⟨(y j)⁻¹, hBSubset gi.2⟩).1 (by
      rw [hXi gi]
      show algebraMap _ _ (Ideal.Quotient.mk M gi) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span rfl)), map_zero])
    exact this
  have hInRing : ∀ r ∈ R, r ∈ O := fun r hr => hBSubset (Subalgebra.algebraMap_mem B (⟨r, hr⟩ : R))
  have hO : Over Qbar O := fun c => hInRing _ (Subalgebra.algebraMap_mem R c)
  have happ : ∀ i, S.map_mem2 y i ∈ O := fun i => hInRing _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hPole := S.pole Ω y O hO hy
  have hL : max 1 (maxValuation2 O fun i => aeval y (S.F (Sum.inl i))) = 1 := by
    apply max_eq_left
    apply Finset.sup_le
    intro i _
    exact (O.valuation_le_one_iff _).2 (happ _)
  rw [hL] at hPole
  have hinl : ∀ i, y (Sum.inl i) ∈ O := by
    intro i
    have hmax : max 1 (maxValuation2 O fun i => y (Sum.inl i)) ≤ 1 := by
      by_contra hc
      push Not at hc
      have h2 := one_lt_pow' hc (k := S.d) (by have := S.two_le; omega)
      rw [← hPole] at h2
      exact lt_irrefl _ h2
    have : O.valuation (y (Sum.inl i)) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun i => O.valuation (y (Sum.inl i))) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) hmax)
    exact (O.valuation_le_one_iff _).1 this
  have hYMem : ∀ k, y k ∈ O := by
    rintro (i | i)
    · exact hinl i
    · exact scheme_coords_mem_valuation_ring S Ω y hy O hO hinl i
  have hValLeOne : O.valuation (y j) ≤ 1 := (O.valuation_le_one_iff _).2 (hYMem j)
  have hmul : O.valuation (y j) * O.valuation (y j)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hYjNe, map_one]
  have : O.valuation (y j) * O.valuation (y j)⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' hValLeOne) hInvLt
  rw [hmul] at this
  exact lt_irrefl _ this


theorem exists_monic_scheme_coord_relation (S : Scheme2 Qbar) (i : S.ι) : ∃ χ : Polynomial (MvPolynomial S.ι Qbar), χ.Monic ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := by
  have := S.prime
  let y₀ : S.ι → FractionRing (S.R ⧸ S.I) :=
    fun j => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X j))
  have homogeneousEvaluation : ∀ P : S.R, aeval y₀ P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
    intro P
    have : (aeval y₀ : S.R →ₐ[Qbar] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom Qbar (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
          (Ideal.Quotient.mkₐ Qbar S.I) := by
      ext j; simp [y₀]
    rw [this]; rfl
  have hKerLe7 : ∀ P : S.R, aeval y₀ P = 0 ↔ P ∈ S.I := by
    intro P
    rw [homogeneousEvaluation, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.On2 y₀ := by
    intro P hP
    exact (hKerLe7 P).2 hP
  obtain ⟨p, hMapMonic4, hp⟩ := scheme_coord_integral_over_image S (FractionRing (S.R ⧸ S.I)) y₀ hon i
  set f : MvPolynomial S.ι Qbar →+* FractionRing (S.R ⧸ S.I) := (aeval (S.map_mem2 y₀)).toRingHom
  have hl : p.map (algebraMap (Algebra.adjoin Qbar (Set.range (S.map_mem2 y₀))) (FractionRing (S.R ⧸ S.I))) ∈
      Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ((p.coeff n : Algebra.adjoin Qbar (Set.range (S.map_mem2 y₀))) : FractionRing (S.R ⧸ S.I)) ∈
        (aeval (R := Qbar) (S.map_mem2 y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff n).2
    obtain ⟨P, hP⟩ := h2
    exact ⟨P, by simpa [f] using hP⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hMapMonic4.map _)
  refine ⟨q, hqm, (hKerLe7 _).1 ?_⟩
  have hcomp : (aeval y₀).toRingHom.comp (bind₁ S.F).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro j; simp [f, aeval_bind₁, PolarizedDynamicalSystem.map_mem2]
  have := Polynomial.hom_eval₂ q (bind₁ S.F).toRingHom (aeval y₀).toRingHom (X i)
  rw [hcomp] at this
  change (aeval y₀).toRingHom (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) = 0
  rw [this, ← Polynomial.eval_map, hq, Polynomial.eval_map]
  simpa [y₀] using hp

theorem isHomogeneous_finset_sum {σ β : Type} (s : Finset β) (q : β → MvPolynomial σ Qbar) (e : β → ℕ)
    (hq : ∀ b ∈ s, (q b).IsHomogeneous (e b)) (n : ℕ) :
    homogeneousComponent n (∑ b ∈ s, q b) = ∑ b ∈ s with e b = n, q b := by
  classical
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [homogeneousComponent_of_mem (hq b hb)]
  by_cases h : e b = n
  · simp [h]
  · simp [h, Ne.symm h]

theorem homogeneous_monic_scheme_relation (S : Scheme2 Qbar) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι Qbar)) (hm : χ.Monic)
    (hI : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I) : ∃ χ' : Polynomial (MvPolynomial S.ι Qbar), χ'.Monic ∧
    (∀ j, (bind₁ S.F (χ'.coeff j)).IsHomogeneous (χ'.natDegree - j)) ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' ∈ S.I := by
  classical
  set m := χ.natDegree with hmDef
  let c' : ℕ → MvPolynomial S.ι Qbar := fun k => ∑ b ∈ Finset.range ((χ.coeff k).totalDegree + 1) with S.d * b = m - k,
    homogeneousComponent b (χ.coeff k)
  let χ' : Polynomial (MvPolynomial S.ι Qbar) := ∑ k ∈ Finset.range (m + 1), Polynomial.C (c' k) * Polynomial.X ^ k
  have hcoeff : ∀ j, χ'.coeff j = if j ≤ m then c' j else 0 := by
    intro j
    simp only [χ', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_iff]
  have hLeadCoeff : c' m = 1 := by
    have h1 : χ.coeff m = 1 := hm.coeff_natDegree
    simp only [c', h1]
    simp
    rw [Finset.filter_true_of_mem (by simp)]
    simp
  have hle : χ'.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun N hN => by rw [hcoeff, if_neg (by omega)])
  have hCoeff21 : χ'.coeff m = 1 := by rw [hcoeff, if_pos le_rfl, hLeadCoeff]
  have hNatDeg : χ'.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hCoeff21]; exact one_ne_zero)
  refine ⟨χ', Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle hCoeff21, ?_, ?_⟩
  · intro j
    rw [hNatDeg, hcoeff]
    split_ifs with hj
    · simp only [c', map_sum]
      apply IsHomogeneous.sum
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [← hb.2]
      exact (homogeneousComponent_isHomogeneous b (χ.coeff j)).aeval S.F S.mapFilt
    · rw [map_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · have key : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' =
        homogeneousComponent m (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ) := by
      rw [Polynomial.eval₂_eq_sum_range (p := χ)]
      simp only [χ', Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkLe : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [← sum_homogeneousComponent (χ.coeff k), map_sum, Finset.sum_mul]
      rw [isHomogeneous_finset_sum _ _ (fun b => S.d * b + k)]
      · simp only [c', map_sum, Finset.sum_mul]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext b
        simp only [Finset.mem_filter, Finset.mem_range]
        generalize S.d * b = z
        omega
      · intro b _
        exact ((homogeneousComponent_isHomogeneous b _).aeval S.F S.mapFilt).mul (isHomogeneous_X_pow i k)
    rw [key]
    exact S.hom _ hI m

theorem eval_scheme_coord_relation (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (w : S.ι → Ω) (i : S.ι)
    (q : Polynomial (MvPolynomial S.ι Qbar)) : aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) =
      (q.map (aeval (S.map_mem2 w)).toRingHom).eval (w i) := by
  simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, aeval_bind₁, PolarizedDynamicalSystem.map_mem2]
  rfl

theorem exists_first_nonzero_derivative (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (θ : Ω)
    (h0 : p.eval θ = 0) : ∃ r, 1 ≤ r ∧ r ≤ p.natDegree ∧ (Polynomial.derivative^[r - 1] p).eval θ = 0 ∧
      (Polynomial.derivative^[r] p).eval θ ≠ 0 := by
  classical
  have hn : (Polynomial.derivative^[p.natDegree] p).eval θ ≠ 0 := by
    have hd : Polynomial.derivative^[p.natDegree] p = Polynomial.C ((p.natDegree.factorial : Ω)) := by
      rw [Polynomial.eq_C_of_natDegree_le_zero (p := Polynomial.derivative^[p.natDegree] p)
        (by simpa using Polynomial.natDegree_iterate_derivative p p.natDegree)]
      congr 1
      rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hp.coeff_natDegree,
        nsmul_eq_mul, mul_one]
    rw [hd, Polynomial.eval_C]
    exact_mod_cast Nat.factorial_ne_zero _
  have hex : ∃ k, (Polynomial.derivative^[k] p).eval θ ≠ 0 := ⟨_, hn⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this h0
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 hpos, Nat.find_le hn, ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simpa using this

theorem monic_iterate_derivative_degree (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (k : ℕ)
    (hk : k ≤ p.natDegree) :
    (Polynomial.C ((p.natDegree.descFactorial k : Ω)⁻¹) * Polynomial.derivative^[k] p).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (p.natDegree - k)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_iterate_derivative p k)
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk,
      hp.coeff_natDegree, nsmul_eq_mul, mul_one]
    have : (p.natDegree.descFactorial k : Ω) ≠ 0 := by
      have : p.natDegree.descFactorial k ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    exact inv_mul_cancel₀ this

theorem aeval_mem_valuation_ring_of_coords (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω) {σ : Type} (w : σ → Ω)
    (hO : Over Qbar O) (hw : ∀ i, w i ∈ O) (P : MvPolynomial σ Qbar) : aeval w P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hw i)

theorem valuation_algebraMap_scalar (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω) (hO : Over Qbar O) (c : Qbar)
    (hc : c ≠ 0) : O.valuation (algebraMap Qbar Ω c) = 1 := by
  have h1 : O.valuation (algebraMap Qbar Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation (algebraMap Qbar Ω c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hNonzero : O.valuation (algebraMap Qbar Ω c) ≠ 0 := by simp [hc]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = O.valuation (algebraMap Qbar Ω c) * (O.valuation (algebraMap Qbar Ω c))⁻¹ :=
        (mul_inv_cancel₀ hNonzero).symm
    _ ≤ O.valuation (algebraMap Qbar Ω c) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem aeval_eq_sum_monomials2 (Ω : Type) [Field Ω] [Algebra Qbar Ω] {σ : Type} (y : σ → Ω) (c : MvPolynomial σ Qbar) :
    aeval y c ∈ adjoin Qbar (Set.range y) := by
  apply IntermediateField.algebra_adjoin_le_adjoin Qbar (Set.range y)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem valuesCoveredBy_trans (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h₁ : valuesCoveredBy O A B)
    (h₂ : valuesCoveredBy O B C) : valuesCoveredBy O A C := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h₁ a ha
  obtain ⟨c, hc, hbc⟩ := h₂ b hb
  exact ⟨c, hc, hab.trans hbc⟩

theorem valuesCoveredBy_mono_left (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h : A ⊆ B)
    (h₂ : valuesCoveredBy O B C) : valuesCoveredBy O A C := fun a ha => h₂ a (h ha)

theorem field_valuation_values_covered (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω) (E : IntermediateField Qbar Ω)
    (v : IndexSet Qbar E) (hWitness : O.comap (algebraMap E Ω) = placeRing v) {σ : Type} (w : σ → Ω)
    (hExtend14 : ∀ i, ∀ E' : IntermediateField Qbar Ω, E ≤ E' → ∀ v' : IndexSet Qbar E',
      O.comap (algebraMap E' Ω) = placeRing v' → valuesCoveredBy O (E' ⊔ Qbar⟮w i⟯ : IntermediateField Qbar Ω) E')
    (s : Finset σ) : valuesCoveredBy O (E ⊔ adjoin Qbar (w '' (s : Set σ)) : IntermediateField Qbar Ω) E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine valuesCoveredBy_mono_left Ω O _ E E ?_ (fun a ha => ⟨a, ha, rfl⟩)
    exact sup_le le_rfl (adjoin_le_iff.2 (by simp))
  | insert i s hi ih =>
    obtain ⟨v', hv'⟩ := valuation_coverage_field_extension Ω O E (E ⊔ adjoin Qbar (w '' (s : Set σ))) le_sup_left v hWitness ih
    have h2 := hExtend14 i _ le_sup_left v' hv'
    refine valuesCoveredBy_mono_left Ω O _ _ E ?_ (valuesCoveredBy_trans Ω O _ _ _ h2 ih)
    refine sup_le (le_sup_left.trans le_sup_left) (adjoin_le_iff.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj
    rcases hj with rfl | hj'
    · exact (le_sup_right : Qbar⟮w j⟯ ≤ _) (mem_adjoin_simple_self Qbar (w j))
    · exact (le_sup_left : E ⊔ adjoin Qbar (w '' (s : Set σ)) ≤ _)
        ((le_sup_right : adjoin Qbar (w '' (s : Set σ)) ≤ _) (subset_adjoin Qbar _ ⟨j, hj', rfl⟩))

theorem uniform_bound_of_monic_relations (S : Scheme2 Qbar) (χ : S.ι → Polynomial (MvPolynomial S.ι Qbar)) (hMonic54 : ∀ i, (χ i).Monic)
    (hhom : ∀ i j, (bind₁ S.F ((χ i).coeff j)).IsHomogeneous ((χ i).natDegree - j))
    (hI : ∀ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (χ i) ∈ S.I)
    (Ω : Type) [Field Ω] [Algebra Qbar Ω] (w : S.ι → Ω) (hw : S.On2 w) :
    ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ ∑ i, (χ i).natDegree ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation Qbar Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.map_mem2 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField Qbar Ω) (v : IndexSet Qbar E),
        O.comap (algebraMap E Ω) = placeRing v → IsValuationCenter O w P → h ∉ P → S.kerFixedField (S.map_mem2 w) ≤ E →
        valuesCoveredBy O (E ⊔ S.kerFixedField w : IntermediateField Qbar Ω) E := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
  have hb : ∀ c : S.R, aeval w (bind₁ S.F c) = aeval (S.map_mem2 w) c := fun c => by
    rw [aeval_bind₁]; rfl
  have hp0 : ∀ i, ((χ i).map (aeval (S.map_mem2 w)).toRingHom).eval (w i) = 0 := by
    intro i
    rw [← eval_scheme_coord_relation]
    exact RingHom.mem_ker.1 (hw (hI i))
  choose r hr1 hDegLe59 hr0 hEvalNe39 using fun i => exists_first_nonzero_derivative Ω _ ((hMonic54 i).map (aeval (S.map_mem2 w)).toRingHom) (w i) (hp0 i)
  have hH : ∀ i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i))) =
      (Polynomial.derivative^[r i] ((χ i).map (aeval (S.map_mem2 w)).toRingHom)).eval (w i) := by
    intro i; rw [eval_scheme_coord_relation, Polynomial.iterate_derivative_map]
  refine ⟨∏ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)),
    ∑ i, ((χ i).natDegree - r i),
    fun i j => -(∏ l ∈ Finset.univ.erase i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))) *
      ∑ k ∈ Finset.range ((Polynomial.derivative^[r i - 1] (χ i)).natDegree + 1),
        bind₁ S.F (pderiv j ((Polynomial.derivative^[r i - 1] (χ i)).coeff k)) * X i ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  · exact IsHomogeneous.prod _ _ _ fun i _ => scheme_relation_coeff_substitution S i (χ i) (hhom i) (r i)
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hH]; exact hEvalNe39 i
  · intro D i
    have key := derivation_aeval_sum_pderiv Ω D (S.map_mem2 w) (w i) (Polynomial.derivative^[r i - 1] (χ i))
    have hDerivEvalZero : ((Polynomial.derivative^[r i - 1] (χ i)).map (aeval (S.map_mem2 w)).toRingHom).eval (w i) = 0 := by
      rw [← Polynomial.iterate_derivative_map]; exact hr0 i
    have hd : Polynomial.derivative (Polynomial.derivative^[r i - 1] (χ i)) = Polynomial.derivative^[r i] (χ i) := by
      rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, Nat.sub_add_cancel (hr1 i)]
    rw [hDerivEvalZero, map_zero, hd, ← eval_scheme_coord_relation] at key
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [map_mul, map_neg, map_prod, map_sum, map_pow, aeval_X, hb]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination (-(∏ l ∈ Finset.univ.erase i, aeval w
      (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))))) * key
  · intro O P E v hWitness hCond hP hE
    obtain ⟨hO, hwMem, hPc⟩ := hCond
    have hmem : ∀ Q : S.R, aeval w Q ∈ O := aeval_mem_valuation_ring_of_coords Ω O w hO hwMem
    have hValEqOne : ∀ i, O.valuation (aeval w
        (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)))) = 1 := by
      intro i
      have hProdVal : O.valuation (aeval w (∏ l, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (hmem _)) (not_lt.1 fun hlt => hP ((hPc _).2 hlt))
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul] at hProdVal
      have h1 := (O.valuation_le_one_iff _).2 (hmem (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i)
        (Polynomial.derivative^[r i] (χ i))))
      have h2 : O.valuation (∏ l ∈ Finset.univ.erase i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) ≤ 1 := by
        rw [← map_prod]; exact (O.valuation_le_one_iff _).2 (hmem _)
      refine le_antisymm h1 ?_
      calc (1 : O.ValueGroup) = _ := hProdVal.symm
        _ ≤ _ := mul_le_of_le_one_right' h2
    have hExtend14 : ∀ i, ∀ E' : IntermediateField Qbar Ω, E ≤ E' → ∀ v' : IndexSet Qbar E',
        O.comap (algebraMap E' Ω) = placeRing v' → valuesCoveredBy O (E' ⊔ Qbar⟮w i⟯ : IntermediateField Qbar Ω) E' := by
      intro i E' instE v' hv'
      have hMapMonic4 : ((χ i).map (aeval (S.map_mem2 w)).toRingHom).Monic := (hMonic54 i).map _
      have hk : r i - 1 ≤ ((χ i).map (aeval (S.map_mem2 w)).toRingHom).natDegree := (Nat.sub_le _ _).trans (hDegLe59 i)
      have hnz : ((((χ i).map (aeval (S.map_mem2 w)).toRingHom).natDegree.descFactorial (r i - 1) : ℕ) : Qbar) ≠ 0 := by
        have : ((χ i).map (aeval (S.map_mem2 w)).toRingHom).natDegree.descFactorial (r i - 1) ≠ 0 := by
          rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
        exact_mod_cast this
      have hcast : ((((χ i).map (aeval (S.map_mem2 w)).toRingHom).natDegree.descFactorial (r i - 1) : Ω))⁻¹ =
          algebraMap Qbar Ω ((((χ i).map (aeval (S.map_mem2 w)).toRingHom).natDegree.descFactorial (r i - 1) : Qbar))⁻¹ := by
        simp
      refine place_extend_spec O E' v' hv' _ (monic_iterate_derivative_degree Ω _ hMapMonic4 _ hk) ?_ ?_ ?_
      · intro n
        rw [Polynomial.coeff_C_mul, Polynomial.iterate_derivative_map, Polynomial.coeff_map]
        constructor
        · refine E'.mul_mem (E'.inv_mem (E'.natCast_mem _)) (instE (hE ?_))
          exact aeval_eq_sum_monomials2 Ω (S.map_mem2 w) _
        · refine O.mul_mem _ _ ?_ ?_
          · rw [hcast]; exact hO _
          · have := hmem (bind₁ S.F ((Polynomial.derivative^[r i - 1] (χ i)).coeff n))
            rw [hb] at this; exact this
      · rw [Polynomial.eval_mul, Polynomial.eval_C, hr0 i, mul_zero]
      · rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (hr1 i), Polynomial.eval_mul, Polynomial.eval_C, map_mul, ← hH, hValEqOne i, mul_one, hcast]
        exact valuation_algebraMap_scalar Ω O hO _ (inv_ne_zero hnz)
    refine valuesCoveredBy_mono_left Ω O _ _ E ?_ (field_valuation_values_covered Ω O E v hWitness w hExtend14 Finset.univ)
    intro a ha
    simpa [PolarizedDynamicalSystem.kerFixedField, Set.image_univ] using ha

theorem exists_uniform_scheme_bound (S : Scheme2 Qbar) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (w : S.ι → Ω), S.On2 w → w ≠ 0 →
    Hom (defectIdeal Qbar w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation Qbar Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.map_mem2 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField Qbar Ω) (v : IndexSet Qbar E),
        O.comap (algebraMap E Ω) = placeRing v → IsValuationCenter O w P → h ∉ P → S.kerFixedField (S.map_mem2 w) ≤ E →
        valuesCoveredBy O (E ⊔ S.kerFixedField w : IntermediateField Qbar Ω) E := by
  have hχ : ∀ i : S.ι, ∃ χ : Polynomial (MvPolynomial S.ι Qbar), χ.Monic ∧
      (∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) ∧
      Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := fun i => by
    obtain ⟨χ, hm, hI⟩ := exists_monic_scheme_coord_relation S i
    exact homogeneous_monic_scheme_relation S i χ hm hI
  choose χ hMonic54 hhom hI using hχ
  exact ⟨∑ i, (χ i).natDegree, fun Ω _ _ w hw _ _ => uniform_bound_of_monic_relations S χ hMonic54 hhom hI Ω w hw⟩

theorem exists_bounded_derivation_and_value_cover (S : Scheme2 Qbar) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (w : S.ι → Ω), S.On2 w → w ≠ 0 →
    Hom (defectIdeal Qbar w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation Qbar Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.map_mem2 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField Qbar Ω) (v : IndexSet Qbar E),
        O.comap (algebraMap E Ω) = placeRing v → IsValuationCenter O w P → h ∉ P → S.kerFixedField (S.map_mem2 w) ≤ E →
        valuesCoveredBy O (E ⊔ S.kerFixedField w : IntermediateField Qbar Ω) E := exists_uniform_scheme_bound S
end OrbitDerivationData
end
end BoundContext
