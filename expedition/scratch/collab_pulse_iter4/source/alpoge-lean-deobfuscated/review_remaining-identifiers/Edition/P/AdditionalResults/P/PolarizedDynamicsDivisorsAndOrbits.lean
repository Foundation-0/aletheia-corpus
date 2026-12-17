/- Reading edition
Develops polarized self-maps of an affine variety with ideals, transcendence degree,
valuations and Galois automorphisms, proving codimension-one invariant prime divisors with
finitely many preimages are finite and relating backward orbits.
-/

import P.AdditionalResults.V.ValuationsFieldDegreesAndSpecialization
import P.AdditionalResults.P.PolarizedSystemRelativeDegree
import P.AdditionalResults.V.ValuationCentersAndReductionMaps
import P.AdditionalResults.P.PolynomialGrowthOfValuationBoundedSpaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.PolarizedDynamicalSystem
open MvPolynomial IntermediateField Filter ArithmeticBackground
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k) {Ω : Type} [Field Ω] [Algebra k Ω]

theorem exists_restricted_action : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (y : S.ι → Ω), S.GeneralPosition2 y ∧ S.kerFixedField y = ⊤ := by
  have := S.prime
  let A := S.R ⧸ S.I
  let Ω := FractionRing A
  let y : S.ι → Ω := fun i => algebraMap A Ω (Ideal.Quotient.mk S.I (X i))
  have hc : (aeval y : S.R →ₐ[k] Ω) =
      (IsScalarTower.toAlgHom k A Ω).comp (Ideal.Quotient.mkₐ k S.I) := by
    ext i; simp [y]; rfl
  refine ⟨Ω, inferInstance, inferInstance, y, ?_, ?_⟩
  · show RingHom.ker (aeval y : S.R →ₐ[k] Ω) = S.I
    rw [hc]
    ext p
    simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [← (algebraMap A Ω).map_zero, (IsFractionRing.injective A Ω).eq_iff,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  · have hA : ∀ a : A, algebraMap A Ω a ∈ S.kerFixedField y := by
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : algebraMap A Ω (Ideal.Quotient.mk S.I p) = aeval y p := by
        rw [hc]; rfl
      rw [this]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
theorem On2.map_mem2 {S : PolarizedDynamicalSystem k} {y : S.ι → Ω} (h : S.On2 y) : S.On2 (S.map_mem2 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ defectIdeal k y := h (S.maps P hP)
  simp only [defectIdeal, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1
theorem defectIdeal_map_eq_push (y : S.ι → Ω) : defectIdeal k (S.map_mem2 y) = S.push (defectIdeal k y) := by
  ext P
  show aeval (S.map_mem2 y) P = 0 ↔ aeval y (bind₁ S.F P) = 0
  rw [aeval_bind₁]
  rfl
theorem aeval_mk_inl_eq_mk_rename (Q : Ideal S.R) (P : MvPolynomial (Fin S.n) k) :
    aeval (fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) P =
      Ideal.Quotient.mk Q (rename Sum.inl P) := by
  have e : (aeval fun i : Fin S.n => Ideal.Quotient.mk Q (X (Sum.inl i) : S.R)) =
      (Ideal.Quotient.mkₐ k Q).comp (rename Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  simp

theorem quotient_push_isIntegral (Q : Ideal S.R) (hQ : S.I ≤ Q) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i : Fin S.n =>
      Ideal.Quotient.mk Q (X (Sum.inl i) : S.R))) (S.R ⧸ Q) := by
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  set B := Algebra.adjoin k (Set.range x) with hB
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hφ : (algebraMap B (S.R ⧸ Q)).comp φ.toRingHom =
      (Ideal.Quotient.mk Q).comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
      rfl
    · intro i
      simp [φ, x]
  have hgen : ∀ j : S.ι, IsIntegral B (Ideal.Quotient.mk Q (X j : S.R)) := by
    rintro (i | j)
    · exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q)
        (x := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hφ]
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hχ)
      rw [Polynomial.hom_eval₂] at h0
      exact h0
  refine ⟨fun a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction r using MvPolynomial.induction_on with
  | C c =>
    exact isIntegral_algebraMap (R := B) (A := S.R ⧸ Q) (x := algebraMap k B c)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul (hgen j)

theorem prime_over_I_eq (Q : Ideal S.R) [Q.IsPrime] (hQ : S.I ≤ Q) :
    Q = S.I ↔ Algebra.trdeg k (S.R ⧸ Q) = S.n := by
  have := S.prime
  have hint := quotient_push_isIntegral S Q hQ
  set x : Fin S.n → S.R ⧸ Q := fun i => Ideal.Quotient.mk Q (X (Sum.inl i)) with hx
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (S.R ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul k (S.R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have hle : Algebra.trdeg k (S.R ⧸ Q) ≤ S.n :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)).trans
      (Cardinal.mk_range_le.trans (by simp))
  constructor
  · intro hIndepAssump
    have hind : AlgebraicIndependent k x := by
      refine algebraicIndependent_iff.mpr fun P hP => S.indep P ?_
      rw [← hIndepAssump]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((aeval_mk_inl_eq_mk_rename S Q P).symm.trans hP)
    exact le_antisymm hle (by simpa using hind.cardinalMk_le_trdeg)
  · intro hTransDegEq
    have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
      (by rw [hTransDegEq]; simp)
    have hind : AlgebraicIndependent k x := hbasis.1
    set x' : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i)) with hx'
    have hint' := quotient_push_isIntegral S S.I le_rfl
    let J : Ideal (S.R ⧸ S.I) := Q.map (Ideal.Quotient.mk S.I)
    have hUnderBot : J.under (Algebra.adjoin k (Set.range x')) = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      have hb2 : (b : S.R ⧸ S.I) ∈ (aeval (R := k) x').range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨P, hP⟩ := hb2
      have hPJ : Ideal.Quotient.mk S.I (rename Sum.inl P) ∈ J := by
        rw [← aeval_mk_inl_eq_mk_rename S S.I P]
        exact hP ▸ hb
      have hPQ := (Ideal.mem_quotient_iff_mem hQ).mp hPJ
      have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P
        ((aeval_mk_inl_eq_mk_rename S Q P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hPQ))
      refine Ideal.mem_bot.mpr (Subtype.ext ?_)
      rw [← hP]
      simp [hP0]
    have hIndexJ : J = ⊥ := Ideal.eq_bot_of_under_eq_bot hUnderBot
    refine le_antisymm (fun r hr => ?_) hQ
    have hr' : Ideal.Quotient.mk S.I r ∈ J := Ideal.mem_map_of_mem _ hr
    rw [hIndexJ, Ideal.mem_bot] at hr'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr'

theorem generalPosition_iff {y : S.ι → Ω} (h : S.On2 y) : S.GeneralPosition2 y ↔ translateWitt k (Set.range y) = S.n := by
  have : (defectIdeal k y).IsPrime := RingHom.ker_isPrime _
  rw [BoundContext.D.trdeg_eq_of_generators y]
  exact prime_over_I_eq S (defectIdeal k y) h
theorem valuation_bound_over_base {κ : Type} (O : ValuationSubring Ω) (hO : Over k O) (z : κ → Ω)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial κ k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

theorem root_mem_valuationSubring (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : p.Monic)
    (hc : ∀ n, p.coeff n ∈ O) (x : Ω) (hx : p.eval x = 0) : x ∈ O := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  have hint : IsIntegral O x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hx]⟩
  have hWitness : O.valuation.Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => O.valuation_le_one a
      exists_of_le_one := fun r h => ⟨⟨r, O.mem_of_valuation_le_one r h⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 ((Valuation.mem_integer_iff _ _).1 (hWitness.mem_of_integral hint))

theorem coord_isIntegral_on {y : S.ι → Ω} (h : S.On2 y) (i) : IsIntegral (Algebra.adjoin k (Set.range (S.map_mem2 y))) (y i) := by
  rw [D.is_integral_iff_mem_all_valuation_rings]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hF : ∀ i, O.valuation (S.map_mem2 y i) ≤ 1 := fun i =>
    (O.valuation_le_one_iff _).2 (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hPole := S.pole Ω y O hO h
  have h1 : maxValuation2 O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => hF (.inl i)
  rw [max_eq_left h1] at hPole
  have h2 : max 1 (maxValuation2 O fun i => y (.inl i)) ≤ 1 :=
    calc _ ≤ max 1 (maxValuation2 O fun i => y (.inl i)) ^ S.d :=
          le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
      _ = 1 := hPole.symm
  have hinl : ∀ i, y (.inl i) ∈ O := fun i => (O.valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans h2))
  rcases i with i | j
  · exact hinl i
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h0 := RingHom.mem_ker.1 (h hI)
    refine root_mem_valuationSubring O (χ.map (aeval fun i => y (.inl i)).toRingHom) (hχ.map _)
      (fun n => by rw [Polynomial.coeff_map]; exact valuation_bound_over_base O hO _ hinl _) _ ?_
    rw [Polynomial.eval_map, ← h0]
    have hc : (aeval y).toRingHom.comp
        (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom =
          (aeval fun i => y (.inl i)).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, Function.comp_def]
    have := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (aeval y).toRingHom (X (Sum.inr j))
    rw [hc] at this
    simpa using this.symm
theorem adjoin_map_le (y : S.ι → Ω) : S.kerFixedField (S.map_mem2 y) ≤ S.kerFixedField y := by
  rw [kerFixedField, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

theorem coord_isAlgebraic {y : S.ι → Ω} (h : S.On2 y) (i : S.ι) :
    IsAlgebraic (S.kerFixedField (S.map_mem2 y)) (y i) :=
  (S.coord_isIntegral_on h i).isAlgebraic.tower_top_of_subalgebra_le
    (B := (S.kerFixedField (S.map_mem2 y)).toSubalgebra) (algebra_adjoin_le_adjoin k _)

theorem isAlgebraic_of_le_tower (K L : IntermediateField k Ω) (hKL : K ≤ L)
    (halg : ∀ x ∈ L, IsAlgebraic K x) : Algebra.trdeg k K = Algebra.trdeg k L := by
  have : Algebra.IsAlgebraic K (IntermediateField.extendScalars hKL) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.mpr (halg x.1 x.2)⟩
  have : FaithfulSMul k K :=
    (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K (IntermediateField.extendScalars hKL) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K _).injective
  have e := trdeg_add_eq k K (A := IntermediateField.extendScalars hKL)
  rw [trdeg_eq_zero (R := K) (A := IntermediateField.extendScalars hKL), add_zero] at e
  exact e

theorem indep_range_map {y : S.ι → Ω} (h : S.On2 y) :
    translateWitt k (Set.range (S.map_mem2 y)) = translateWitt k (Set.range y) := by
  refine isAlgebraic_of_le_tower _ _ (adjoin_map_le S y) fun x hx => ?_
  have hc : S.kerFixedField y ≤ (algebraicClosure (S.kerFixedField (S.map_mem2 y)) Ω).restrictScalars k := by
    rw [kerFixedField, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (coord_isAlgebraic S h i)
  exact mem_algebraicClosure_iff.mp (hc hx)

theorem generalPosition_map {y : S.ι → Ω} (h : S.On2 y) : S.GeneralPosition2 (S.map_mem2 y) ↔ S.GeneralPosition2 y := by
  rw [S.generalPosition_iff h.map_mem2, S.generalPosition_iff h, indep_range_map S h]
theorem isIntegral_of_tower_domain {T A K : Type} [CommRing T] [CommRing A] [IsDomain A] [Algebra T A]
    [Algebra.IsIntegral T A] [Field K] [IsAlgClosed K] (ζ : T →+* K)
    (hKerLe7 : RingHom.ker (algebraMap T A) ≤ RingHom.ker ζ) :
    ∃ h : A →+* K, h.comp (algebraMap T A) = ζ := by
  classical
  set P := RingHom.ker ζ with hPEq
  have : P.IsPrime := RingHom.ker_isPrime ζ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
    (by
      intro t ht
      apply hKerLe7
      simpa [Ideal.mem_comap, RingHom.mem_ker] using ht)
  have := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (T ⧸ P) K := (RingHom.kerLift ζ).toAlgebra
  have : Module.IsTorsionFree (T ⧸ P) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.kerLift_injective ζ)
  have : Module.IsTorsionFree (T ⧸ P) (A ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2
      ((faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance)
  have : Algebra.IsAlgebraic (T ⧸ P) (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g : (A ⧸ Q) →ₐ[T ⧸ P] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext t
  have h1 : Ideal.Quotient.mk Q (algebraMap T A t) =
      algebraMap (T ⧸ P) (A ⧸ Q) (Ideal.Quotient.mk P t) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

theorem jet_block_map_eq_top [IsAlgClosed Ω] {z : S.ι → Ω} (h : S.On2 z) : ∃ y, S.On2 y ∧ S.map_mem2 y = z := by
  classical
  obtain ⟨integralRing, _, _, hyPos, hy0, -⟩ := S.exists_restricted_action
  have hOnGen : S.On2 hyPos := hy0.ge
  have hGenPosImage : S.GeneralPosition2 (S.map_mem2 hyPos) := (S.generalPosition_map hOnGen).2 hy0
  set B := Algebra.adjoin k (Set.range (S.map_mem2 hyPos)) with hB
  let w : S.ι → B := fun i => ⟨S.map_mem2 hyPos i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : S.R →ₐ[k] B := aeval w
  have hφ : ∀ t, ((φ t : B) : integralRing) = aeval (S.map_mem2 hyPos) t := by
    intro t
    have := congrArg (fun f : S.R →ₐ[k] integralRing => f t) (MvPolynomial.comp_aeval (R := k) w B.val)
    simpa [φ, w, Function.comp_def] using this
  have hsurj : Function.Surjective φ := by
    intro b
    have hb : (b : integralRing) ∈ (aeval (S.map_mem2 hyPos) : S.R →ₐ[k] integralRing).range := by
      rw [MvPolynomial.aeval_range]; exact b.2
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, Subtype.ext ((hφ t).trans ht)⟩
  letI : Algebra S.R B := φ.toRingHom.toAlgebra
  letI : Algebra S.R integralRing := (B.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower S.R B integralRing := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S.R B := Algebra.isIntegral_of_surjective hsurj
  have hcoe : ∀ t, algebraMap S.R integralRing t = aeval (S.map_mem2 hyPos) t := hφ
  have hint : ∀ i, hyPos i ∈ integralClosure S.R integralRing := fun i =>
    isIntegral_trans (R := S.R) (A := B) (hyPos i) (S.coord_isIntegral_on hOnGen i)
  set A' := integralClosure S.R integralRing
  obtain ⟨hh, hLiftSpec⟩ := isIntegral_of_tower_domain (T := S.R) (A := A') (K := Ω) (aeval z).toRingHom (by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    have h0 : algebraMap S.R integralRing t = 0 := by
      rw [IsScalarTower.algebraMap_apply S.R A' integralRing, ht, map_zero]
    rw [hcoe] at h0
    have : t ∈ defectIdeal k (S.map_mem2 hyPos) := RingHom.mem_ker.2 h0
    rw [hGenPosImage] at this
    exact RingHom.mem_ker.1 (h this))
  have hζ : ∀ t, hh (algebraMap S.R A' t) = aeval z t := fun t => RingHom.congr_fun hLiftSpec t
  let ψ : S.R →+* A' := eval₂Hom ((algebraMap S.R A').comp C) (fun i => ⟨hyPos i, hint i⟩)
  have hψ : ∀ p, ((ψ p : A') : integralRing) = aeval hyPos p := by
    intro p
    have : (A'.val.toRingHom.comp ψ) = (aeval hyPos : S.R →ₐ[k] integralRing).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hcoe]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  have hy : ∀ p, aeval (fun i => hh ⟨hyPos i, hint i⟩) p = hh (ψ p) := by
    intro p
    have : (aeval (fun i => hh ⟨hyPos i, hint i⟩) : S.R →ₐ[k] Ω).toRingHom = hh.comp ψ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [ψ, hζ]
      · intro i
        simp [ψ]
    exact RingHom.congr_fun this p
  refine ⟨fun i => hh ⟨hyPos i, hint i⟩, ?_, ?_⟩
  · intro p hp
    rw [defectIdeal, RingHom.mem_ker, hy]
    have : ψ p = 0 := Subtype.ext (by rw [hψ]; exact RingHom.mem_ker.1 (hOnGen hp))
    rw [this, map_zero]
  · funext i
    change aeval _ (S.F i) = z i
    rw [hy]
    have : ψ (S.F i) = algebraMap S.R A' (X i) := Subtype.ext (by
      rw [hψ]
      change _ = algebraMap S.R integralRing (X i)
      rw [hcoe, aeval_X]
      rfl)
    rw [this, hζ, aeval_X]
theorem exists_integral_eq_coord (i : S.ι) :
    ∃ (N : ℕ) (q : Fin N → S.R), ∀ (y : S.ι → Ω), S.On2 y → y i ^ N + ∑ m : Fin N, aeval (S.map_mem2 y) (q m) * y i ^ (m : ℕ) = 0 := by
  obtain ⟨Ω₀, _, _, y₀, hg, -⟩ := S.exists_restricted_action
  have hon : S.On2 y₀ := hg.ge
  obtain ⟨p, hMapMonic4, hp⟩ := S.coord_isIntegral_on hon i
  have hc : ∀ m, ∃ q : S.R, aeval (S.map_mem2 y₀) q = (p.coeff m : Ω₀) := by
    intro m
    have h : (p.coeff m : Ω₀) ∈ (aeval (R := k) (S.map_mem2 y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff m).2
    exact h
  choose q hq using hc
  refine ⟨p.natDegree, fun m => q m, fun y hy => ?_⟩
  set Q : S.R := X i ^ p.natDegree + ∑ m : Fin p.natDegree, bind₁ S.F (q m) * X i ^ (m : ℕ)
    with hQ
  have hAevalExpand : aeval y₀ Q =
      y₀ i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.map_mem2 y₀) (q m) * y₀ i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have homogeneousEvaluation : aeval y Q =
      y i ^ p.natDegree + ∑ m : Fin p.natDegree, aeval (S.map_mem2 y) (q m) * y i ^ (m : ℕ) := by
    simp only [hQ, map_add, map_pow, map_sum, map_mul, aeval_X, aeval_bind₁]
    rfl
  have h0 : aeval y₀ Q = 0 := by
    rw [hAevalExpand]
    have h1 := hp
    rw [hMapMonic4.as_sum] at h1
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Finset.sum_range] at h1
    simpa [hq] using h1
  have hI : Q ∈ S.I := hg ▸ (RingHom.mem_ker.2 h0)
  rw [← homogeneousEvaluation]
  exact RingHom.mem_ker.1 (hy hI)

theorem finite_preimage_map (z : S.ι → Ω) : {y | S.On2 y ∧ S.map_mem2 y = z}.Finite := by
  have h : ∀ i, ∃ s : Set Ω, s.Finite ∧ ∀ y, S.On2 y → S.map_mem2 y = z → y i ∈ s := by
    intro i
    obtain ⟨N, q, hq⟩ := S.exists_integral_eq_coord (Ω := Ω) i
    let P : Polynomial Ω := Polynomial.X ^ N +
      ∑ m : Fin N, Polynomial.C (aeval z (q m)) * Polynomial.X ^ (m : ℕ)
    have hP : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
    refine ⟨{x | P.IsRoot x}, Polynomial.finite_setOfPred_isRoot hP.ne_zero,
      fun y hy hz => ?_⟩
    have h2 := hq y hy
    subst hz
    show P.IsRoot (y i)
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact h2
  choose s hs hmem using h
  refine (Set.Finite.pi (t := s) (fun i => hs i)).subset ?_
  rintro y ⟨hy, hz⟩
  exact Set.mem_univ_pi.2 fun i => hmem i y hy hz

theorem finite_iterate_fiber2 (l : ℕ) (z : S.ι → Ω) : {y | S.On2 y ∧ S.map_mem2^[l] y = z}.Finite := by
  induction l with
  | zero => exact (Set.finite_singleton z).subset fun y hy => hy.2
  | succ l ih =>
    refine (ih.biUnion fun w _ => S.finite_preimage_map w).subset ?_
    rintro y ⟨hy, hz⟩
    rw [Function.iterate_succ_apply] at hz
    exact Set.mem_biUnion (x := S.map_mem2 y) ⟨hy.map_mem2, hz⟩ ⟨hy, rfl⟩
theorem trdeg_eq_of_le_of_algebraic {K : Type} [Field K] [Algebra k K] {E' E : IntermediateField k K}
    (hle : E' ≤ E) (halg : ∀ x ∈ E, IsAlgebraic E' x) :
    Algebra.trdeg k E' = Algebra.trdeg k E := by
  letI : Algebra E' E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E' E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E' E := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E' E K) (algebraMap E K).injective).mp
      (halg x x.2)⟩
  have key := _root_.trdeg_add_eq k E' (A := E)
  rw [_root_.trdeg_eq_zero (R := E') (A := E), add_zero] at key
  exact key

theorem subalgebra_isIntegral_trans {K : Type} [Field K] [Algebra k K] {A : Subalgebra k K}
    {E : IntermediateField k K} (hle : A ≤ E.toSubalgebra) {x : K} (hx : IsIntegral A x) :
    IsIntegral E x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem push_isPrime {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) : S.IsPrimeDivisor (S.push D) ↔ S.IsPrimeDivisor D := by
  have hI : S.I ≤ S.push D := fun P hP => h' (S.maps P hP)
  have hp : (S.push D).IsPrime := by
    have := h
    exact Ideal.comap_isPrime _ _
  suffices e : Algebra.trdeg k (S.R ⧸ S.push D) = Algebra.trdeg k (S.R ⧸ D) by
    unfold IsPrimeDivisor
    rw [e]
    exact ⟨fun H => ⟨h, h', H.2.2⟩, fun H => ⟨hp, hI, H.2.2⟩⟩
  haveI := h
  let K := FractionRing (S.R ⧸ D)
  let y : S.ι → K := fun i => algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D (X i))
  have hay : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ D) K (Ideal.Quotient.mk D P) := by
    intro P
    have hh : (aeval y : S.R →ₐ[k] K) =
        (IsScalarTower.toAlgHom k (S.R ⧸ D) K).comp (Ideal.Quotient.mkₐ k D) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [y]
    rw [hh]
    rfl
  have hy : defectIdeal k y = D := by
    ext P
    simp only [defectIdeal, RingHom.mem_ker, hay]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hy' : defectIdeal k (S.map_mem2 y) = S.push D := by
    ext P
    simp only [defectIdeal, RingHom.mem_ker]
    show aeval (fun i => aeval y (S.F i)) P = 0 ↔ bind₁ S.F P ∈ D
    rw [← MvPolynomial.aeval_bind₁, hay, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.On2 y := by
    unfold On2
    rw [hy]
    exact h'
  have t1 := BoundContext.D.trdeg_eq_of_generators (k := k) y
  have t2 := BoundContext.D.trdeg_eq_of_generators (k := k) (S.map_mem2 y)
  rw [hy] at t1
  rw [hy'] at t2
  rw [← t1, ← t2]
  have hsub : Algebra.adjoin k (Set.range (S.map_mem2 y)) ≤ (adjoin k (Set.range y)).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm : S.map_mem2 y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [← MvPolynomial.aeval_range]
      exact ⟨S.F i, rfl⟩
    exact algebra_adjoin_le_adjoin k _ hm
  have hAdjoinLe : Algebra.adjoin k (Set.range (S.map_mem2 y)) ≤
      (adjoin k (Set.range (S.map_mem2 y))).toSubalgebra := algebra_adjoin_le_adjoin k _
  apply trdeg_eq_of_le_of_algebraic (adjoin_le_iff.mpr fun _ hx => hsub (Algebra.subset_adjoin hx))
  intro x hx
  have hle : adjoin k (Set.range y) ≤
      (algebraicClosure (adjoin k (Set.range (S.map_mem2 y))) K).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (subalgebra_isIntegral_trans hAdjoinLe (S.coord_isIntegral_on hon i)).isAlgebraic
  exact mem_algebraicClosure_iff.mp (hle hx)
theorem finite_divisors_containing {g : S.R} (hg : g ∉ S.I) : {D | S.IsPrimeDivisor D ∧ g ∈ D}.Finite := by
  obtain ⟨Ω, _, _, y, hy, htop⟩ := S.exists_restricted_action
  have hfd : ∀ E : IntermediateField k Ω, E = ⊤ → FiniteDimensional E Ω := by
    rintro E rfl
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  have htd : ∀ E : IntermediateField k Ω, E = ⊤ →
      Algebra.trdeg k E = Algebra.trdeg k Ω := by
    rintro E rfl
    exact IntermediateField.topEquiv.trdeg_eq
  have _ : FiniteDimensional (adjoin k (Set.range y)) Ω := hfd _ htop
  have hTransDegEq : Algebra.trdeg k Ω = S.n := by
    rw [← htd _ htop]
    exact (S.generalPosition_iff hy.ge).1 hy
  have hg' : aeval y g ≠ 0 := fun h0 => hg (hy ▸ (RingHom.mem_ker).2 h0)
  have hfin := (finite_divisorial_places_order_ne_zero y hg').image
    (fun v : IndexSet k Ω => {P : S.R | (placeRing v).valuation (aeval y P) < 1})
  refine Set.Finite.of_finite_image (f := fun D : Ideal S.R => (D : Set S.R)) (hfin.subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨D, ⟨hD, hGMem18⟩, rfl⟩
  obtain ⟨O, hO⟩ := BoundContext.D.center2 y hD.1 (hy.le.trans hD.2.1)
  obtain ⟨v, hVSpec, hWitness⟩ := center_trdeg_lt y O D hO (hD.2.2.trans hTransDegEq.symm)
  refine ⟨v, ⟨hWitness, ?_⟩, ?_⟩
  · have h1 : (placeRing v).valuation (aeval y g) < 1 := hVSpec ▸ (hO.2.2 g).1 hGMem18
    have h2 : v.val (aeval y g) < 1 :=
      (Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one.2 h1
    intro h0
    have h3 := v.val_eq_measure hg'
    rw [h0] at h3
    rw [h3] at h2
    simp at h2
  · ext P
    show (placeRing v).valuation (aeval y P) < 1 ↔ P ∈ D
    rw [hVSpec]
    exact (hO.2.2 P).symm
theorem trdeg_eq_of_isIntegral {K A B : Type} [Field K] [CommRing A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] : Algebra.trdeg K B = Algebra.trdeg K A := by
  have : Nontrivial A := nontrivial_of_ne (0 : A) 1 (fun h => by
    have := congrArg (algebraMap A B) h
    simp at this)
  have : Algebra.IsAlgebraic A B := Algebra.IsIntegral.isAlgebraic
  rw [← trdeg_add_eq K A (A := B), trdeg_eq_zero (R := A) (A := B), add_zero]

theorem trdeg_quotient_le_card {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    Ideal.Quotient.mk I p = aeval (fun i => Ideal.Quotient.mk I (X i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem trdeg_quotient_lt {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]
    {n : ℕ} (j : Fin n) (v : Fin n → Q) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval₂ (aeval fun i : {b // b ≠ j} => v i).toRingHom (v j)
      (optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)) = aeval v p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, rename_X]
    by_cases h : i = j
    · subst h; simp [optionEquivLeft_X_none]
    · simp [Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

theorem finSuccEquiv_leadingCoeff {K : Type} [Field K] {n : ℕ} {j : Fin n}
    {f : MvPolynomial (Fin n) K} (hj : f.degreeOf j ≠ 0) (p : MvPolynomial {b // b ≠ j} K)
    (h : f ∣ rename Subtype.val p) : p = 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hp
  have h0 : rename Subtype.val p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)]
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at hc; exact h0 hc
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact h0 hc
  have h1 : (rename Subtype.val p).degreeOf j = 0 := by
    by_contra hNonzero
    obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hNonzero)
    exact i.2 hi
  rw [hc, degreeOf_mul_eq hf hc0] at h1
  omega

theorem finSuccEquiv_natDegree {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) : AlgebraicIndependent K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  apply finSuccEquiv_leadingCoeff hj p
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, trdeg_quotient_le_card,
    aeval_rename]
  exact hp

theorem isIntegral_X_of_monic_var {K : Type} [Field K] {n : ℕ} {j : Fin n} {f : MvPolynomial (Fin n) K}
    (hj : f.degreeOf j ≠ 0) :
    IsAlgebraic (Algebra.adjoin K (Set.range
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1))))
      (Ideal.Quotient.mk (Ideal.span {f}) (X j)) := by
  classical
  let x : {b // b ≠ j} → MvPolynomial (Fin n) K ⧸ Ideal.span {f} :=
    fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)
  have hind : AlgebraicIndependent K x := finSuccEquiv_natDegree hj
  let A₀ := Algebra.adjoin K (Set.range x)
  let φ : MvPolynomial {b // b ≠ j} K →ₐ[K] A₀ :=
    aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcomp : A₀.val.comp φ = aeval x := MvPolynomial.algHom_ext fun i => by simp [φ]
  have key : ∀ p, ((φ p : A₀) : MvPolynomial (Fin n) K ⧸ Ideal.span {f}) = aeval x p :=
    fun p => by rw [← hcomp]; rfl
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hind
    rw [← key, ← key, hab]
  have hf : f ≠ 0 := by rintro rfl; simp at hj
  let G := optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm f)
  have hG : G ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _),
      map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))]
    exact hf
  refine ⟨G.map φ.toRingHom, (Polynomial.map_ne_zero_iff hφ).mpr hG, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hr : (algebraMap A₀ (MvPolynomial (Fin n) K ⧸ Ideal.span {f})).comp φ.toRingHom =
      (aeval x).toRingHom := RingHom.ext fun p => key p
  rw [hr]
  have h2 := trdeg_quotient_lt (K := K) j
    (fun i => Ideal.Quotient.mk (Ideal.span {f}) (X i)) f
  rw [← trdeg_quotient_le_card, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self f)] at h2
  exact h2

theorem trdeg_quotient_span_prime_add_one {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K)
    (hf : Prime f) :
    Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.span {f}) + 1 = n := by
  classical
  have hFormNe := hf.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, f.degreeOf j ≠ 0 := by
    by_contra! h
    have hWitness : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (mem_vars_iff_degreeOf_ne_zero.mp hi) (h i)
    rw [vars_eq_empty_iff_eq_C] at hWitness
    apply hf.not_isUnit
    rw [hWitness]
    refine IsUnit.map C (IsUnit.mk0 _ ?_)
    intro h0
    rw [h0, C_0] at hWitness
    exact hFormNe hWitness
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hFormNe).mpr hf
  have hind := finSuccEquiv_natDegree (K := K) hj
  have hbasis : IsTranscendenceBasis K
      (fun i : {b // b ≠ j} => Ideal.Quotient.mk (Ideal.span {f}) (X i.1)) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    constructor
    intro a
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i))
    · rintro _ ⟨⟨i, rfl⟩, hnt⟩
      by_cases hij : i = j
      · subst hij; exact isIntegral_X_of_monic_var hj
      · exact absurd ⟨⟨i, hij⟩, rfl⟩ hnt
    · have hmem : a ∈ Algebra.adjoin K
          (Set.range fun i : Fin n => Ideal.Quotient.mk (Ideal.span {f}) (X i)) := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, (trdeg_quotient_le_card _ p).symm⟩
      exact isAlgebraic_algebraMap (⟨a, hmem⟩ : Algebra.adjoin K _)
  rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hc : Fintype.card {b // b ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [hc]
  have := j.pos
  norm_cast
  omega

theorem trdeg_quotient_height_one_add_one {K : Type} [Field K] {n : ℕ} (q : Ideal (MvPolynomial (Fin n) K))
    [q.IsPrime] (hq : q.height = 1) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) + 1 = n := by
  have hp : q.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  obtain ⟨f, rfl⟩ := hp.principal
  have hNeBot9 : Ideal.span {f} ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  have hFormNe : f ≠ 0 := by simpa using hNeBot9
  exact trdeg_quotient_span_prime_add_one f ((Ideal.span_singleton_prime hFormNe).mp inferInstance)

theorem trdeg_eq_of_finiteType {K : Type} [Field K] {n : ℕ} {B : Type} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [Algebra K B] (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    (hφ : Function.Injective φ) (hi : φ.toRingHom.IsIntegral) (primeIdeal4 : Ideal B) [primeIdeal4.IsPrime]
    (h1 : primeIdeal4.height ≤ 1) (h0 : primeIdeal4 ≠ ⊥) : Algebra.trdeg K (B ⧸ primeIdeal4) + 1 = n := by
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ
  haveI : Algebra.IsIntegral (MvPolynomial (Fin n) K) B := ⟨hi⟩
  let q := primeIdeal4.under (MvPolynomial (Fin n) K)
  have hNeBot9 : q ≠ ⊥ := Ideal.under_ne_bot _ h0
  have hHeightLe : q.height ≤ primeIdeal4.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q primeIdeal4]
    exact le_self_add
  have hHeightOne : q.height = 1 := by
    have h0 : q.height ≠ 0 := by rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have := hHeightLe.trans h1
    exact le_antisymm this (Order.one_le_iff_ne_zero.mpr h0)
  rw [trdeg_eq_of_isIntegral (A := MvPolynomial (Fin n) K ⧸ q)]
  exact trdeg_quotient_height_one_add_one q hHeightOne

theorem mem_divisor_of_not_mem (S : PolarizedDynamicalSystem k) {g : S.R} (hg : g ∉ S.I) {D : Ideal S.R}
    (hD : D ∈ (S.I ⊔ Ideal.span {g}).minimalPrimes) : Algebra.trdeg k (S.R ⧸ D) + 1 = S.n := by
  classical
  have hID : S.I ≤ D := le_sup_left.trans hD.1.2
  have hGMem18 : g ∈ D := (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl)
  have : S.I.IsPrime := S.prime
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ S.I :=
    (Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    rcases i with i | j
    · have : Ideal.Quotient.mk S.I (X (Sum.inl i)) = φ.toRingHom (X i) := by simp [φ]
      rw [this]; exact RingHom.isIntegralElem_map _
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ, hm, ?_⟩
      rw [show φ.toRingHom = (Ideal.Quotient.mk S.I).comp (rename Sum.inl).toRingHom from rfl,
        ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hχ
  have hi : φ.toRingHom.IsIntegral := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S.I (C a) = φ.toRingHom (C a) := by
        simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, rename_C,
          Ideal.Quotient.mkₐ_eq_mk]
      rw [this]; exact RingHom.isIntegralElem_map _
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (hX i)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact S.indep a (by simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using ha)
  have : D.IsPrime := hD.1.1
  have hKerLe7 : RingHom.ker (Ideal.Quotient.mk S.I) ≤ D := by rwa [Ideal.mk_ker]
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hKerLe7
  have hMapNeBot : D.map (Ideal.Quotient.mk S.I) ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk S.I g ∈ D.map (Ideal.Quotient.mk S.I) := Ideal.mem_map_of_mem _ hGMem18
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hg this
  have hMapEq12 : D.map (Ideal.Quotient.mkₐ k S.I) = D.map (Ideal.Quotient.mk S.I) := rfl
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ k hID).trdeg_eq, hMapEq12]
  exact trdeg_eq_of_finiteType φ hinj hi _ (Ideal.map_height_le_one_of_mem_minimalPrimes hD) hMapNeBot

theorem exists_prime_divisor_mem_le {P : Ideal S.R} (hP : P.IsPrime) (h : S.I ≤ P) {g : S.R} (hg : g ∉ S.I) (hg' : g ∈ P) :
    ∃ D, S.IsPrimeDivisor D ∧ g ∈ D ∧ D ≤ P := by
  obtain ⟨D, hD, hDLe⟩ := Ideal.exists_minimalPrimes_le
    (show S.I ⊔ Ideal.span {g} ≤ P from sup_le h (by simpa [Ideal.span_le] using hg'))
  exact ⟨D, ⟨hD.1.1, le_sup_left.trans hD.1.2, mem_divisor_of_not_mem S hg hD⟩,
    (le_sup_right.trans hD.1.2) (Ideal.subset_span rfl), hDLe⟩
theorem aeval_push_iterate (b : ℕ) {Λ : Type} [Field Λ] [Algebra k Λ] (y : S.ι → Λ)
    (P : S.R) :
    aeval y (((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) P) = aeval (S.map_mem2^[b] y) P := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', AlgHom.mul_apply, aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.map_mem2 y)
theorem push_iterate_eq_comap (b : ℕ) (D : Ideal S.R) :
    S.push^[b] D = D.comap ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
  induction b generalizing D with
  | zero => ext P; simp
  | succ b ih =>
    ext P
    rw [Function.iterate_succ_apply, ih, Ideal.mem_comap, push, Ideal.mem_comap, Ideal.mem_comap,
      pow_succ', AlgHom.mul_apply]
theorem exists_iterate_polys2 (b : ℕ) (hb : 0 < b) : ∃ G : S.ι → S.R, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω),
    (fun i => aeval y (G i)) = S.map_mem2^[b] y) ∧ ∀ D, S.push^[b] D = D.comap (bind₁ G) := by
  refine ⟨fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i), fun Λ _ _ y => ?_,
    fun D => ?_⟩
  · funext i
    rw [S.aeval_push_iterate b y (X i), aeval_X]
  · have hG : (bind₁ fun i => ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) (X i)) =
        ((bind₁ S.F : S.R →ₐ[k] S.R) ^ b) := by
      ext i
      simp
    rw [hG, push_iterate_eq_comap]
theorem isIntegral_tower_fraction {A B K : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K] (f : A →+* K)
    (hf : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* K, g.comp (algebraMap A B) = f := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal B) (by
      show Ideal.comap (algebraMap A B) ⊥ ≤ _
      rw [← RingHom.ker_eq_comap_bot]; exact hf)
  have := hQ
  have : Q.LiesOver (RingHom.ker f) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (B ⧸ Q) := inferInstance
  let φ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 := φ.commutes (Ideal.Quotient.mk (RingHom.ker f) a)
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver] at h1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h1]
  exact RingHom.kerLift_mk f a

theorem aeval_bind_iterate (l : ℕ) (x : S.ι → Ω) (i : S.ι) :
    aeval x ((bind₁ S.F)^[l] (X i)) = S.map_mem2^[l] x i := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, aeval_bind₁]
    exact ih (S.map_mem2 x)

theorem exists_preimage_iterate [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.On2 y) :
    ∃ w, S.On2 w ∧ S.map_mem2^[l] w = y := by
  induction l with
  | zero => exact ⟨y, hy, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨w', hw', rfl⟩ := S.jet_block_map_eq_top hw
    exact ⟨w', hw', by rw [Function.iterate_succ_apply]⟩

theorem generalPosition_iterate_iff (l : ℕ) {w : S.ι → Ω} (h : S.On2 w) :
    S.GeneralPosition2 (S.map_mem2^[l] w) ↔ S.GeneralPosition2 w := by
  induction l generalizing w with
  | zero => exact Iff.rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.map_mem2, S.generalPosition_map h]

theorem valuation_coords_over {ι : Type} (V : ValuationSubring Ω) (hV : Over k V) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) : aeval x P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hV a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hx i)

theorem valuation_coords_over_field {ι K : Type} [Field K] [Algebra k K] (V : ValuationSubring Ω)
    (hV : Over k V) (ρ : V →+* K) (hρ : ∀ c, ρ ⟨_, hV c⟩ = algebraMap k K c) (x : ι → Ω)
    (hx : ∀ i, x i ∈ V) (P : MvPolynomial ι k) (a : Ω) (ha : a ∈ V) (hP : aeval x P = a) :
    ρ ⟨a, ha⟩ = aeval (fun i => ρ ⟨x i, hx i⟩) P := by
  subst hP
  have key : ρ.comp ((aeval x).toRingHom.codRestrict V (valuation_coords_over V hV x hx)) =
      (aeval fun i => ρ ⟨x i, hx i⟩ : MvPolynomial ι k →ₐ[k] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have e : (aeval x).toRingHom.codRestrict V (valuation_coords_over V hV x hx) (C c) =
          ⟨_, hV c⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e, hρ]
      simp
    · intro i
      have e : (aeval x).toRingHom.codRestrict V (valuation_coords_over V hV x hx) (X i) =
          ⟨x i, hx i⟩ := Subtype.ext (by simp)
      rw [RingHom.comp_apply, e]
      simp
  exact RingHom.congr_fun key P

theorem maxVal_iterate_pow (l : ℕ) {w : S.ι → Ω} (h : S.On2 w) (V : ValuationSubring Ω)
    (hV : Over k V) (hw : ∀ i, S.map_mem2^[l] w i ∈ V) (i : S.ι) : w i ∈ V := by
  induction l generalizing w i with
  | zero => exact hw i
  | succ l ih =>
    have h1 : ∀ j, S.map_mem2 w j ∈ V := fun j =>
      ih h.map_mem2 (by simpa only [Function.iterate_succ_apply] using hw) j
    refine (D.is_integral_iff_mem_all_valuation_rings _ _).1 (S.coord_isIntegral_on h i) V (fun a ha => ?_)
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hV c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) ha
    obtain ⟨j, rfl⟩ := hx
    exact h1 j

theorem isIntegral_subalgebra_iff (A : Subalgebra k Ω) (x : Ω) : IsIntegral A.toSubring x ↔ IsIntegral A x :=
  Iff.rfl

theorem exists_gp_preimage_iterate [IsAlgClosed Ω] (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (O : ValuationSubring Ω) (hO : Over k O)
    (z : S.ι → Ω) (hz : ∀ i, z i ∈ O) (hz' : ∀ P ∈ S.I, O.valuation (aeval z P) < 1)
    (h : ∀ i, O.valuation (S.map_mem2^[l] z i - y i) < 1) :
    ∃ y', S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ ∀ i, O.valuation (y' i - z i) < 1 := by
  classical
  obtain ⟨K, _, _, ρ, -, hRhoSpec, hρ, hK⟩ := D.exists_residue_field_map O hO
  have : IsAlgClosed K := hK inferInstance
  have hRhoEqIff : ∀ (a b : Ω) (ha : a ∈ O) (hb : b ∈ O),
      ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ ↔ O.valuation (a - b) < 1 := by
    intro a b ha hb
    rw [← sub_eq_zero, ← map_sub, hρ]
    rfl
  have hOn : S.On2 y := hy.symm.le
  obtain ⟨w, hw, hwy⟩ := S.exists_preimage_iterate l hOn
  have hGenPosW : S.GeneralPosition2 w := (S.generalPosition_iterate_iff l hw).1 (hwy ▸ hy)
  have hIterEval : ∀ i, aeval w ((bind₁ S.F)^[l] (X i)) = y i := fun i => by
    rw [S.aeval_bind_iterate, hwy]
  have hAevalMem3 : ∀ P : S.R, aeval z P ∈ O := valuation_coords_over O hO z hz
  have hMemO15 : ∀ i, y i ∈ O := fun i => by
    have h1 : S.map_mem2^[l] z i - y i ∈ O := (O.valuation_le_one_iff _).1 (h i).le
    have h2 := hAevalMem3 ((bind₁ S.F)^[l] (X i))
    rw [S.aeval_bind_iterate] at h2
    have h3 := O.sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.R →ₐ[k] K, ζ = aeval fun i => ρ ⟨z i, hz i⟩ := ⟨_, rfl⟩
  have hRhoAeval : ∀ P, ρ ⟨aeval z P, hAevalMem3 P⟩ = ζ P := fun P => by
    rw [hζ]; exact valuation_coords_over_field O hO ρ hRhoSpec z hz P _ _ rfl
  have hZetaVanish : ∀ P ∈ S.I, ζ P = 0 := fun P hP => by
    rw [← hRhoAeval, hρ]; exact hz' P hP
  have hRhoY : ∀ i, ρ ⟨y i, hMemO15 i⟩ = ζ ((bind₁ S.F)^[l] (X i)) := fun i => by
    rw [← hRhoAeval, hRhoEqIff, S.aeval_bind_iterate, Valuation.map_sub_swap]; exact h i
  set A : Subalgebra k Ω := (aeval y : S.R →ₐ[k] Ω).range with hA
  set A' : Subalgebra k Ω := (aeval w : S.R →ₐ[k] Ω).range with hA'
  have hMemAlgebra : ∀ a, a ∈ A ↔ ∃ P, aeval y P = a := fun a => AlgHom.mem_range _
  have hMemRange6 : ∀ a, a ∈ A' ↔ ∃ P, aeval w P = a := fun a => AlgHom.mem_range _
  have hMemAprime : ∀ a ∈ A, a ∈ A' := by
    intro a ha
    obtain ⟨P, rfl⟩ := (hMemAlgebra a).1 ha
    exact (hMemRange6 _).2 ⟨bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P, by simp only [aeval_bind₁, hIterEval]⟩
  have hMemO : ∀ a ∈ A, a ∈ O := fun a ha => by
    obtain ⟨P, rfl⟩ := (hMemAlgebra a).1 ha
    exact valuation_coords_over O hO y hMemO15 P
  have hIntegral77 : ∀ x : Ω, (∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V) → IsIntegral A' x :=
    fun x hx => (D.is_integral_iff_mem_all_valuation_rings A' x).2 fun V hV => hx V fun a ha => hV a (hMemAprime a ha)
  have hIntegralW : ∀ i, IsIntegral A (w i) := fun i =>
    (D.is_integral_iff_mem_all_valuation_rings A (w i)).2 fun V hV => S.maxVal_iterate_pow l hw V
      (fun c => hV _ (A.algebraMap_mem c))
      (fun j => by rw [hwy]; exact hV _ ((hMemAlgebra _).2 ⟨X j, aeval_X _ _⟩)) i
  have := S.normal
  let R : Subring Ω := A.toSubring
  have : IsIntegrallyClosed R := by
    have e : S.R ⧸ S.I ≃+* A := (Ideal.quotEquivOfEq hy.symm).trans
      (Ideal.quotientKerEquivRange (aeval y : S.R →ₐ[k] Ω)).toRingEquiv
    exact IsIntegrallyClosed.of_equiv (S := R) e
  have hRA : ∀ x, IsIntegral R x → ∀ V : ValuationSubring Ω, (∀ a ∈ A, a ∈ V) → x ∈ V :=
    fun x hx => (D.is_integral_iff_mem_all_valuation_rings A x).1 ((isIntegral_subalgebra_iff A x).1 hx)
  let B := integralClosure A' Ω
  have hKerLe7 : ∀ a ∈ RingHom.ker (aeval w : S.R →ₐ[k] Ω), ζ.toRingHom a = 0 := fun a ha => by
    have h4 : a ∈ defectIdeal k w := ha
    rw [hGenPosW] at h4
    exact hZetaVanish a h4
  let f : A' →+* K := (Ideal.Quotient.lift (RingHom.ker (aeval w : S.R →ₐ[k] Ω)) ζ.toRingHom
    hKerLe7).comp (Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm.toRingEquiv.toRingHom
  have hFEval : ∀ (a : Ω) (ha : a ∈ A') (P : S.R), aeval w P = a → f ⟨a, ha⟩ = ζ P := by
    rintro a ha P rfl
    have e : (⟨aeval w P, ha⟩ : A') =
        Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω) (Ideal.Quotient.mk _ P) :=
      Subtype.ext rfl
    show (Ideal.Quotient.lift _ ζ.toRingHom hKerLe7)
      ((Ideal.quotientKerEquivRange (aeval w : S.R →ₐ[k] Ω)).symm ⟨aeval w P, ha⟩) = ζ P
    rw [e, AlgEquiv.symm_apply_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have hKerLe : RingHom.ker (algebraMap A' B) ≤ RingHom.ker f := by
    intro a ha
    have h0 : (a : Ω) = 0 := congrArg Subtype.val (RingHom.mem_ker.1 ha)
    rw [RingHom.mem_ker, show a = 0 from Subtype.ext h0, map_zero]
  obtain ⟨g, hg⟩ := isIntegral_tower_fraction (A := A') (B := B) f hKerLe
  have hGfEq : ∀ (a : Ω) (ha : a ∈ A') (hb : a ∈ B), g ⟨a, hb⟩ = f ⟨a, ha⟩ :=
    fun a ha _ => RingHom.congr_fun hg ⟨a, ha⟩
  let ξ : integralClosure R Ω →+* K :=
    ρ.comp ((integralClosure R Ω).val.toRingHom.codRestrict O fun b => hRA b b.2 O hMemO)
  let compositeMap : integralClosure R Ω →+* K :=
    g.comp ((integralClosure R Ω).val.toRingHom.codRestrict B fun b => hIntegral77 b (hRA b b.2))
  have hXiAlgebraMap : ∀ a : R, ξ (algebraMap _ _ a) = compositeMap (algebraMap _ _ a) := by
    intro a
    obtain ⟨P, hP⟩ := (hMemAlgebra _).1 a.2
    have hb : (a : Ω) ∈ B := hIntegral77 _ fun V hV => hV _ a.2
    have h1 : ξ (algebraMap R (integralClosure R Ω) a) = ρ ⟨(a : Ω), hMemO _ a.2⟩ := rfl
    have h2 : compositeMap (algebraMap R (integralClosure R Ω) a) = g ⟨(a : Ω), hb⟩ := rfl
    rw [h1, h2, hGfEq _ (hMemAprime _ a.2), hFEval _ _ (bind₁ (fun i => (bind₁ S.F)^[l] (X i)) P)
      (by simp only [aeval_bind₁, hIterEval]; exact hP), valuation_coords_over_field O hO ρ hRhoSpec y hMemO15 P _ _ hP]
    simp only [hRhoY]
    rw [hζ, aeval_bind₁]
  obtain ⟨τ, hτ⟩ := D.integralClosure_maps_conjugate R ξ compositeMap hXiAlgebraMap
  have hFixes6 : ∀ r ∈ A, τ r = r := fun r hr => τ.commutes ⟨r, hr⟩
  have hAevalComm : ∀ P : S.R, aeval (fun i => τ (w i)) P = τ (aeval w P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact (hFixes6 _ (A.algebraMap_mem c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  have hIntegralR : ∀ i, IsIntegral R (w i) := fun i => (isIntegral_subalgebra_iff A _).2 (hIntegralW i)
  refine ⟨fun i => τ (w i), ?_, ?_, ?_⟩
  · intro P hP
    exact RingHom.mem_ker.2 (by rw [hAevalComm, RingHom.mem_ker.1 (hw hP), map_zero])
  · funext i
    rw [← S.aeval_bind_iterate l (fun i => τ (w i)) i, hAevalComm, S.aeval_bind_iterate, hwy]
    exact hFixes6 _ ((hMemAlgebra _).2 ⟨X i, aeval_X _ _⟩)
  · intro i
    have hb : IsIntegral R (τ (w i)) := (hIntegralR i).map τ
    have h5 := hτ ⟨w i, hIntegralR i⟩ ⟨τ (w i), hb⟩ rfl
    have e1 : compositeMap ⟨w i, hIntegralR i⟩ = ρ ⟨z i, hz i⟩ := by
      show g ⟨w i, _⟩ = _
      refine (hGfEq _ ((hMemRange6 _).2 ⟨X i, aeval_X _ _⟩) _).trans ?_
      rw [hFEval _ _ (X i) (aeval_X _ _), hζ, aeval_X]
    have e2 : ξ ⟨τ (w i), hb⟩ = ρ ⟨τ (w i), hRA _ hb O hMemO⟩ := rfl
    rw [e1, e2] at h5
    exact (hRhoEqIff _ _ _ _).1 h5.symm

theorem adjoin_algebraic_mono {F L : Type} [Field F] [Field L] [Algebra F L] {s B : Set L}
    (h : ∀ x ∈ s, IsAlgebraic (Algebra.adjoin F B) x) :
    ∀ z ∈ IntermediateField.adjoin F s, IsAlgebraic (Algebra.adjoin F B) z := by
  intro z hz
  simp only [← IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  have hle : IntermediateField.adjoin F s ≤
      (algebraicClosure (IntermediateField.adjoin F B) L).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact mem_algebraicClosure_iff.2 (h x hx)
  exact mem_algebraicClosure_iff.1 (hle hz)

theorem isAlgebraic_adjoin_sup {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) :
    Algebra.trdeg F E ≤ Cardinal.mk B := by
  set B' : Set E := Subtype.val ⁻¹' B with hB'
  set A' := Algebra.adjoin F B' with hA'
  have hMapEq12 : A'.map E.val = Algebra.adjoin F B := by
    rw [hA', AlgHom.map_adjoin]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hB)
  let e := A'.equivMapOfInjective E.val E.val.toRingHom.injective
  let _ : Algebra (A'.map E.val) A' := e.symm.toRingHom.toAlgebra
  have : IsScalarTower (A'.map E.val) A' L := .of_algebraMap_eq fun r => by
    show (r : L) = E.val ((e.symm r : A') : E)
    conv_lhs => rw [← e.apply_symm_apply r]
    rfl
  have : Algebra.IsAlgebraic A' E := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (A := L) (algebraMap E L).injective]
    have hz := h z z.2
    rw [← hMapEq12] at hz
    exact hz.extendScalars e.symm.injective⟩
  calc Algebra.trdeg F E ≤ Cardinal.mk B' := Algebra.IsAlgebraic.trdeg_le_cardinalMk F B'
    _ ≤ Cardinal.mk B := Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective

theorem trdeg_eq_mk_of_algebraic_over_adjoin {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {B : Set L} (hB : B ⊆ E) (hi : AlgebraicIndepOn F id B)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z) : Algebra.trdeg F E = Cardinal.mk B := by
  refine le_antisymm (isAlgebraic_adjoin_sup E hB h) ?_
  let g : B → E := fun b => ⟨b.1, hB b.2⟩
  have hg : AlgebraicIndependent F g := AlgebraicIndependent.of_comp E.val hi
  exact hg.cardinalMk_le_trdeg

theorem adjoin_union_algebraic {F L : Type} [Field F] [Field L] [Algebra F L] {s s' : Set L} (hss : s ⊆ s')
    (h : ∀ x ∈ s', IsAlgebraic (Algebra.adjoin F s) x) :
    Algebra.trdeg F (IntermediateField.adjoin F s) =
      Algebra.trdeg F (IntermediateField.adjoin F s') := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis s (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  rw [trdeg_eq_mk_of_algebraic_over_adjoin _ (hBs.trans (IntermediateField.subset_adjoin F s)) hi (adjoin_algebraic_mono halg),
    trdeg_eq_mk_of_algebraic_over_adjoin _ ((hBs.trans hss).trans (IntermediateField.subset_adjoin F s')) hi
      (adjoin_algebraic_mono fun x hx => (h x hx).adjoin_of_forall_isAlgebraic fun z hz => halg z hz.1)]

theorem isAlgebraic_trans_field {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    {m : ℕ} (hm : Algebra.trdeg F E = m) (v : Fin m → L) (hWitness : ∀ a, v a ∈ E)
    (h : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F (Set.range v)) z) : AlgebraicIndependent F v := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F L).exists_isBasis (Set.range v) (by simp)
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  obtain ⟨hi, hBs, halg⟩ := hB
  have hE : ∀ z ∈ E, IsAlgebraic (Algebra.adjoin F B) z := fun z hz =>
    (h z hz).adjoin_of_forall_isAlgebraic fun x hx => halg x hx.1
  have h1 := isAlgebraic_adjoin_sup E (hBs.trans (Set.range_subset_iff.2 hWitness)) hE
  rw [hm] at h1
  have hfin : (Set.range v).Finite := Set.finite_range v
  have hFinite6 : B.Finite := hfin.subset hBs
  have hNcardCard : (B.ncard : Cardinal) = Cardinal.mk B := by
    have := hFinite6.to_subtype
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  have hLeNcard : m ≤ B.ncard := by exact_mod_cast h1.trans hNcardCard.symm.le
  have hrv : (Set.range v).ncard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hBRange2 : B = Set.range v :=
    Set.eq_of_subset_of_ncard_le hBs (hrv.trans hLeNcard) hfin
  have hinj : Function.Injective v := by
    have hb := (Set.rangeFactorization_surjective (f := v)).bijective_of_nat_card_le
      (by rw [Nat.card_coe_set_eq, ← hBRange2, Nat.card_eq_fintype_card, Fintype.card_fin]; exact hLeNcard)
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  rw [hBRange2] at hi
  exact (algebraicIndependent_subtype_range hinj).1 hi

theorem valuation_finMax_attained {L ι : Type} [Field L] [Fintype ι] (O : ValuationSubring L) (w : ι → L)
    {e : ℕ} (he : 0 < e) : max 1 (maxValuation2 O fun a => w a ^ e) = max 1 (maxValuation2 O w) ^ e := by
  have hWitness : maxValuation2 O (fun a => w a ^ e) = maxValuation2 O w ^ e := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (w i)) (Finset.mem_univ a)) e
    · show (Finset.univ.sup fun i => O.valuation (w i)) ^ e ≤
        Finset.univ.sup fun i => O.valuation (w i ^ e)
      rcases isEmpty_or_nonempty ι with hι | hι
      · have h0 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
        simp [Finset.univ_eq_empty, h0, zero_pow he.ne']
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i => O.valuation (w i))
        rw [ha, ← map_pow]
        exact Finset.le_sup (f := fun i => O.valuation (w i ^ e)) (Finset.mem_univ a)
  rw [hWitness]
  rcases le_total (maxValuation2 O w) 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h e), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h e)]

theorem degree_pos_and_relfinrank_eq_pow_mul (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) {m : ℕ} (hm : translateWitt Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ S.kerFixedField y) (e : ℕ) (he : 0 < e) (hWitness : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (maxValuation2 O u) = max 1 (maxValuation2 O fun i => y (.inl i)) ^ e) :
    0 < S.degree4 Ψ y ∧ (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.kerFixedField y) = e ^ m * S.degree4 Ψ y := by
  classical
  set t : Fin S.n → Ω := fun i => y (.inl i) with ht
  set E : IntermediateField Ψ Ω := IntermediateField.adjoin Ψ (Set.range y) with hEEq
  have hTrdeg : Algebra.trdeg Ψ E = m := hm
  have hOver10 : ∀ O : ValuationSubring Ω, Over Ψ O → Over k O := fun O hO c => by
    rw [IsScalarTower.algebraMap_apply k Ψ Ω]; exact hO _
  have hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y (.inr j)) := by
    intro j
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      (RingHom.mem_ker).1 (h hmem)
    let φ := (aeval (fun i => (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin k (Set.range t))) : MvPolynomial (Fin S.n) k →ₐ[k] _).toRingHom
    have hφ : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ =
        (aeval (R := k) y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] _).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, t]
    refine ⟨χ.map φ, hχ.map _, ?_⟩
    have hy : y (.inr j) = (aeval (R := k) y).toRingHom (X (Sum.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h0
  have hAevalMem : ∀ O : ValuationSubring Ω, Over k O → (∀ i, t i ∈ O) → ∀ i, y i ∈ O := by
    intro O hO ht' i
    cases i with
    | inl i => exact ht' i
    | inr j =>
      refine (D.is_integral_iff_mem_all_valuation_rings (Algebra.adjoin k (Set.range t)) (y (.inr j))).1 (hint j) O
        fun a ha => ?_
      let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
      exact (Algebra.adjoin_le (S := A) (by rintro _ ⟨i, rfl⟩; exact ht' i)) ha
  have hAllFamilies : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → maxValuation2 O t ≤ max 1 (maxValuation2 O w)) →
      ∀ i, IsIntegral (Algebra.adjoin Ψ (Set.range w)) (y i) := by
    intro ι' _ w hw i
    rw [D.is_integral_iff_mem_all_valuation_rings]
    intro O hO
    have hOver3 : Over Ψ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
    have hw1 : maxValuation2 O w ≤ 1 := Finset.sup_le fun a _ =>
      (O.valuation_le_one_iff _).2 (hO _ (Algebra.subset_adjoin ⟨a, rfl⟩))
    have hTMemO : ∀ i, t i ∈ O := fun i => (O.valuation_le_one_iff _).1 <|
      (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)).trans
        ((hw O hOver3).trans (max_le le_rfl hw1))
    exact hAevalMem O (hOver10 O hOver3) hTMemO i
  have hAllFamilies2 : ∀ {ι' : Type} [Fintype ι'] (w : ι' → Ω),
      (∀ O : ValuationSubring Ω, Over Ψ O → maxValuation2 O t ≤ max 1 (maxValuation2 O w)) →
      ∀ z ∈ E, IsAlgebraic (Algebra.adjoin Ψ (Set.range w)) z := fun w hw =>
    adjoin_algebraic_mono (by rintro _ ⟨i, rfl⟩; exact (hAllFamilies w hw i).isAlgebraic)
  have hindep : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → maxValuation2 O t ≤ max 1 (maxValuation2 O w)) →
      AlgebraicIndependent Ψ w := fun w hRange25 hw => isAlgebraic_trans_field E hTrdeg w hRange25 (hAllFamilies2 w hw)
  have hpos : ∀ w : Fin m → Ω, (∀ a, w a ∈ E) →
      (∀ O : ValuationSubring Ω, Over Ψ O → maxValuation2 O t ≤ max 1 (maxValuation2 O w)) →
      0 < (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w hRange25 hw
    have hle : IntermediateField.adjoin Ψ (Set.range w) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hRange25)
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, IntermediateField.extendScalars_adjoin]
    have : FiniteDimensional (IntermediateField.adjoin Ψ (Set.range w))
        (IntermediateField.adjoin (IntermediateField.adjoin Ψ (Set.range w)) (Set.range y)) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨i, rfl⟩ := hx
        exact (IntermediateField.isAlgebraic_adjoin_iff.2 (hAllFamilies w hw i).isAlgebraic).isIntegral
    exact Module.finrank_pos
  have hmt : translateWitt Ψ (Set.range t) = m := by
    show Algebra.trdeg Ψ (IntermediateField.adjoin Ψ (Set.range t)) = m
    rw [adjoin_union_algebraic (s' := Set.range y) (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact (hAllFamilies t (fun O _ => le_max_right _ _) i).isAlgebraic)]
    exact hm
  obtain ⟨u₀, hU0Mem2, hU0Height⟩ := D.exists_linear_sup_bound_of_trdeg_eq Ψ t hmt
  have hSpanMemE : ∀ x ∈ Submodule.span k (Set.range t), x ∈ E := fun x hx =>
    (Submodule.span_le (p := (E.restrictScalars k).toSubalgebra.toSubmodule)).2
      (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin Ψ _ ⟨.inl i, rfl⟩) hx
  have hSpanMemO : ∀ O : ValuationSubring Ω, Over k O → ∀ x ∈ Submodule.span k (Set.range t),
      O.valuation x ≤ maxValuation2 O t := by
    intro O hO x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)
    | zero => simp
    | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
    | smul a x _ hx =>
      rw [Algebra.smul_def, Valuation.map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO a))).trans hx
  have hFixedMem2 : ∀ x ∈ S.kerFixedField y, x ∈ E := fun x hx =>
    (IntermediateField.adjoin_le_iff.2
      (fun z hz => (IntermediateField.subset_adjoin Ψ _ hz : z ∈ E)) :
      S.kerFixedField y ≤ E.restrictScalars k) hx
  have hU0MemE : ∀ a, u₀ a ∈ E := fun a => hSpanMemE _ (hU0Mem2 a)
  have hMaxValEq : ∀ O : ValuationSubring Ω, Over Ψ O → max 1 (maxValuation2 O u₀) = max 1 (maxValuation2 O t) :=
    fun O hO => le_antisymm
      (max_le_max le_rfl (Finset.sup_le fun a _ => hSpanMemO O (hOver10 O hO) _ (hU0Mem2 a)))
      (max_le (le_max_left _ _) (hU0Height O hO))
  have hMaxValPow : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (maxValuation2 O u) = max 1 (maxValuation2 O fun a => u₀ a ^ e) := fun O hO => by
    rw [hWitness O hO, valuation_finMax_attained O u₀ he, hMaxValEq O hO]
  have hMaxPow : ∀ O : ValuationSubring Ω, Over Ψ O →
      maxValuation2 O t ≤ max 1 (maxValuation2 O fun a => u₀ a ^ e) := fun O hO => by
    rw [valuation_finMax_attained O u₀ he, hMaxValEq O hO]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) he.ne')
  have hIndepU0 := hindep u₀ hU0MemE hU0Height
  have hU0PowE : ∀ a, u₀ a ^ e ∈ E := fun a => pow_mem (hU0MemE a) e
  have hIndepPow := hindep _ hU0PowE hMaxPow
  have hUMemE : ∀ a, u a ∈ E := fun a => hFixedMem2 _ (hu a)
  have hHeightLe18 : ∀ O : ValuationSubring Ω, Over Ψ O → maxValuation2 O t ≤ max 1 (maxValuation2 O u) :=
    fun O hO => by rw [hMaxValPow O hO]; exact hMaxPow O hO
  have hui := hindep u hUMemE hHeightLe18
  have h1 := D.degree_le3 u (fun a => u₀ a ^ e) hui E hUMemE hU0PowE (hpos u hUMemE hHeightLe18)
    (fun O hO => (le_max_right _ _).trans (hMaxValPow O hO).ge)
  have h2 := D.degree_le3 (fun a => u₀ a ^ e) u hIndepPow E hU0PowE hUMemE (hpos _ hU0PowE hMaxPow)
    (fun O hO => (le_max_right _ _).trans (hMaxValPow O hO).le)
  have hPowBound8 := D.relfinrank_adjoin_powers u₀ hIndepU0 he
  have hSupLe5 : IntermediateField.adjoin Ψ (Set.range fun a => u₀ a ^ e) ≤
      IntermediateField.adjoin Ψ (Set.range u₀) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact pow_mem (IntermediateField.subset_adjoin Ψ (Set.range u₀) ⟨a, rfl⟩ :
        u₀ a ∈ IntermediateField.adjoin Ψ (Set.range u₀)) e)
  have hAdjoinLe9 : IntermediateField.adjoin Ψ (Set.range u₀) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hU0MemE)
  have hRelfinrankMul := IntermediateField.relfinrank_mul_relfinrank hSupLe5 hAdjoinLe9
  have hconv : ∀ w : Fin m → Ω, (Ψ ⊔ adjoin k (Set.range w)).relfinrank (Ψ ⊔ S.kerFixedField y) =
      (IntermediateField.adjoin Ψ (Set.range w)).relfinrank E := by
    intro w
    rw [PolarizedDynamicalSystem.kerFixedField, ← IntermediateField.restrictScalars_adjoin_eq_sup,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    rfl
  have hDegreeEq12 : S.degree4 Ψ y = (IntermediateField.adjoin Ψ (Set.range u₀)).relfinrank E := by
    unfold PolarizedDynamicalSystem.degree4
    apply IsGreatest.csSup_eq
    refine ⟨⟨m, u₀, hm, hU0Mem2, (hconv u₀).symm⟩, ?_⟩
    rintro N ⟨m', u', hm', hu', rfl⟩
    obtain rfl : m' = m := by exact_mod_cast hm'.symm.trans hm
    rw [hconv]
    exact D.degree_le3 u₀ u' hIndepU0 E hU0MemE (fun a => hSpanMemE _ (hu' a)) (hpos u₀ hU0MemE hU0Height)
      (fun O hO => (Finset.sup_le fun a _ => hSpanMemO O (hOver10 O hO) _ (hu' a)).trans (hU0Height O hO))
  refine ⟨?_, ?_⟩
  · rw [hDegreeEq12]; exact hpos u₀ hU0MemE hU0Height
  · rw [hconv, hDegreeEq12, le_antisymm h2 h1, ← hRelfinrankMul, hPowBound8]
theorem exists_approxDegree_bound (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ∃ m : ℕ, translateWitt Ψ (Set.range y) = m := by
  classical
  have : Algebra.EssFiniteType Ψ (adjoin Ψ (Set.range y)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨(Set.range y).toFinset, by simp⟩
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 _ _)

theorem approxDegree_le_degree (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) (i : S.ι) :
    IsIntegral (adjoin Ψ (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ :=
      eval₂Hom ((algebraMap Ψ E₀).comp (algebraMap k Ψ)) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rw [← IsScalarTower.algebraMap_apply Ψ E₀ Ω, ← IsScalarTower.algebraMap_apply k Ψ Ω]
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem degree_map_le2 (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) :
    translateWitt Ψ (Set.range y) = translateWitt Ψ (Set.range fun i => y (.inl i)) := by
  set E₀ := adjoin Ψ (Set.range fun j => y (.inl j))
  set E' : IntermediateField E₀ Ω := adjoin E₀ (Set.range y)
  have hE : E'.restrictScalars Ψ = adjoin Ψ (Set.range y) := by
    rw [adjoin_adjoin_left]
    congr 1
    exact Set.union_eq_right.mpr (Set.range_comp_subset_range Sum.inl y)
  have : Algebra.IsAlgebraic E₀ E' := by
    refine isAlgebraic_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact S.approxDegree_le_degree Ψ h i
  have : FaithfulSMul Ψ E₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Ψ E₀).injective
  have : FaithfulSMul E₀ E' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap E₀ E').injective
  have h0 := trdeg_add_eq Ψ E₀ (A := E')
  rw [trdeg_eq_zero (R := E₀) (A := E'), add_zero] at h0
  unfold translateWitt
  rw [← hE]
  exact h0.symm

theorem degree_valuation_bound (Ψ : IntermediateField k Ω) (y : S.ι → Ω) (O : ValuationSubring Ω)
    (hO : Over Ψ O) {x : Ω} (hx : x ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    O.valuation x ≤ max 1 (maxValuation2 O fun i => y (.inl i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right
      (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff, IsScalarTower.algebraMap_apply k Ψ Ω]
      exact hO _
    exact (mul_le_of_le_one_left' hc).trans hx

theorem degree_iterate_le (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) : 0 < S.degree4 Ψ y := by
  obtain ⟨m, hm⟩ := S.exists_approxDegree_bound Ψ y
  obtain ⟨u, hu, hWitness⟩ := BoundContext.D.exists_linear_sup_bound_of_trdeg_eq Ψ (fun i : Fin S.n => y (.inl i))
    ((S.degree_map_le2 Ψ h).symm.trans hm)
  refine (S.degree_pos_and_relfinrank_eq_pow_mul Ψ h hm u (fun a => ?_) 1 one_pos (fun O hO => ?_)).1
  · refine Submodule.span_le (p := (S.kerFixedField y).toSubalgebra.toSubmodule).mpr ?_ (hu a)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨_, rfl⟩
  · rw [pow_one]
    apply le_antisymm
    · exact max_le le_sup_left (Finset.sup_le fun a _ => S.degree_valuation_bound Ψ y O hO (hu a))
    · exact max_le le_sup_left (hWitness O hO)
theorem trdeg_le_of_surjective_of_injective {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Surjective f)
    (hg : Function.Injective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun i ↦
    (i.2.ringHom_of_comp_eq f g hf hg (RingHom.ext fun r ↦ h r)).cardinalMk_le_trdeg
theorem trdeg_le_of_surjective2 {R R' A A' : Type} [Field R] [Field R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (f : R →+* R') (g : A →+* A') (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : ∀ r, algebraMap R' A' (f r) = g (algebraMap R A r)) :
    Algebra.trdeg R' A' ≤ Algebra.trdeg R A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i ↦ ?_
  have hx : AlgebraicIndependent R (fun a : i.1 ↦ Function.invFun g (a : A')) := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq f g ?_ hf (RingHom.ext fun r ↦ h r)
    convert i.2 using 1
    funext a
    exact Function.invFun_eq (hg a)
  exact hx.cardinalMk_le_trdeg
theorem on_comp_algHom {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) :
    ((adjoin Ψ s).restrictScalars k).map φ = (adjoin (Ψ.map φ) (φ '' s)).restrictScalars k := by
  rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_map, Set.image_union, coe_map]
theorem generalPosition_comp_algHom {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (Ψ : IntermediateField k Ω) (s : Set Ω) : translateWitt (Ψ.map φ) (φ '' s) = translateWitt Ψ s := by
  have hinj : Function.Injective φ := (φ : Ω →+* Ω').injective
  have hmem : ∀ x : Ω, x ∈ adjoin Ψ s → φ x ∈ adjoin (Ψ.map φ) (φ '' s) := fun x hx ↦ by
    have : φ x ∈ ((adjoin Ψ s).restrictScalars k).map φ :=
      (IntermediateField.mem_map _).mpr ⟨x, hx, rfl⟩
    rwa [on_comp_algHom] at this
  let f : Ψ →+* Ψ.map φ :=
    { toFun := fun r ↦ ⟨φ r, (IntermediateField.mem_map _).mpr ⟨r, r.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  let g : adjoin Ψ s →+* adjoin (Ψ.map φ) (φ '' s) :=
    { toFun := fun x ↦ ⟨φ x, hmem x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hf' : Function.Surjective f := fun b ↦ by
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp b.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (hinj (congrArg Subtype.val hab))
  have hg' : Function.Surjective g := fun b ↦ by
    have hb : (b : Ω') ∈ ((adjoin Ψ s).restrictScalars k).map φ := by
      rw [on_comp_algHom]; exact b.2
    obtain ⟨x, hx, hxb⟩ := (IntermediateField.mem_map _).mp hb
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  have h : ∀ r, algebraMap (Ψ.map φ) (adjoin (Ψ.map φ) (φ '' s)) (f r) =
      g (algebraMap Ψ (adjoin Ψ s) r) := fun r ↦ Subtype.ext rfl
  exact le_antisymm (trdeg_le_of_surjective2 f g hf hg' h) (trdeg_le_of_surjective_of_injective f g hf' hg h)
theorem degree_map3 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (Ψ : IntermediateField k Ω) (y : S.ι → Ω) :
    S.degree4 (Ψ.map φ) (φ ∘ y) = S.degree4 Ψ y := by
  have hFieldLe3 : S.kerFixedField (φ ∘ y) = (S.kerFixedField y).map φ := by
    unfold PolarizedDynamicalSystem.kerFixedField; rw [adjoin_map, Set.range_comp]
  have hsup : ∀ {m : ℕ} (v : Fin m → Ω),
      Ψ.map φ ⊔ adjoin k (Set.range (φ ∘ v)) = (Ψ ⊔ adjoin k (Set.range v)).map φ := by
    intro m v; rw [IntermediateField.map_sup, adjoin_map, Set.range_comp]
  have hTransDegEq : translateWitt (Ψ.map φ) (Set.range (φ ∘ y)) = translateWitt Ψ (Set.range y) := by
    rw [Set.range_comp]; exact generalPosition_comp_algHom φ Ψ _
  have hSpanEq : Submodule.span k (Set.range fun i ↦ (φ ∘ y) (.inl i)) =
      (Submodule.span k (Set.range fun i ↦ y (.inl i))).map φ.toLinearMap := by
    rw [← Submodule.span_image]
    congr 1
    ext x
    simp
  unfold PolarizedDynamicalSystem.degree4
  congr 1
  ext N
  constructor
  · rintro ⟨m, u, hm, hu, rfl⟩
    have hex : ∀ a, ∃ v, v ∈ Submodule.span k (Set.range fun i ↦ y (.inl i)) ∧
        φ.toLinearMap v = u a := fun a ↦ by
      have := hu a
      rw [hSpanEq] at this
      exact Submodule.mem_map.mp this
    choose v hWitness hvu using hex
    obtain rfl : u = φ ∘ v := funext fun a ↦ by simpa using (hvu a).symm
    refine ⟨m, v, by rw [← hTransDegEq]; exact hm, hWitness, ?_⟩
    rw [hsup, hFieldLe3, ← IntermediateField.map_sup, relfinrank_map_map]
  · rintro ⟨m, v, hm, hWitness, rfl⟩
    refine ⟨m, φ ∘ v, hTransDegEq.trans hm, fun a ↦ ?_, ?_⟩
    · rw [hSpanEq]; exact Submodule.mem_map_of_mem (hWitness a)
    · rw [hsup, hFieldLe3, ← IntermediateField.map_sup, relfinrank_map_map]
theorem map_comp_algHom2 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'}
    (h : defectIdeal k y = defectIdeal k y') : ∃ φ : IntermediateField.adjoin k (Set.range y) →ₐ[k] Ω',
      ∀ i, φ ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = y' i := by
  classical
  let f := (aeval y : S.R →ₐ[k] Ω).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have hKerLe7 : RingHom.ker f = defectIdeal k y := AlgHom.ker_rangeRestrict _
  let g₀ : S.R ⧸ RingHom.ker f →ₐ[k] Ω' := Ideal.Quotient.liftₐ (RingHom.ker f) (aeval y') (by
    intro a ha
    rw [hKerLe7, h] at ha
    exact RingHom.mem_ker.mp ha)
  have hg₀ : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, hKerLe7, h]
    simp only [g₀, Ideal.Quotient.liftₐ_apply] at hq
    exact RingHom.mem_ker.mpr hq
  have heq := Algebra.adjoin_range_eq_range_aeval k y
  let g : Algebra.adjoin k (Set.range y) →ₐ[k] Ω' :=
    (g₀.comp e.symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq).toAlgHom
  have hg : Function.Injective g :=
    hg₀.comp (e.symm.injective.comp (Subalgebra.equivOfEq _ _ heq).injective)
  open IntermediateField.algebraAdjoinAdjoin in
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (Set.range y)) hg, fun i => ?_⟩
  have hmem : y i ∈ Algebra.adjoin k (Set.range y) := Algebra.subset_adjoin ⟨i, rfl⟩
  have hx : (⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin k (Set.range y)) =
      algebraMap (Algebra.adjoin k (Set.range y)) (IntermediateField.adjoin k (Set.range y))
        ⟨y i, hmem⟩ := rfl
  rw [hx, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have he : e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩) = Ideal.Quotient.mk _ (X i) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, f]
  show g₀ (e.symm (Subalgebra.equivOfEq _ _ heq ⟨y i, hmem⟩)) = y' i
  rw [he]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)
theorem degree_bot_eq_of_defect_ideal_eq {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y : S.ι → Ω} {y' : S.ι → Ω'} (h : defectIdeal k y = defectIdeal k y') :
    S.degree4 ⊥ y = S.degree4 ⊥ y' := by
  obtain ⟨φ, hφ⟩ := S.map_comp_algHom2 h
  let L := IntermediateField.adjoin k (Set.range y)
  let y₀ : S.ι → L := fun i => ⟨y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have h1 := S.degree_map3 L.val ⊥ y₀
  have h2 := S.degree_map3 φ ⊥ y₀
  rw [IntermediateField.map_bot] at h1 h2
  have e1 : (L.val ∘ y₀) = y := rfl
  have e2 : (φ ∘ y₀) = y' := funext hφ
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm
theorem valuation_family_over (O : ValuationSubring Ω) (hO : Over k O) {ι : Type} [Fintype ι] (t : ι → Ω)
    {x : Ω} (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (maxValuation2 O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem mem_adjoin_of_mem_adjoin_base (Ψ : IntermediateField k Ω) {s : Set Ω} {x : Ω} (hx : x ∈ adjoin k s) :
    x ∈ adjoin Ψ s :=
  (adjoin_le_iff.mpr (subset_adjoin Ψ s) : adjoin k s ≤ (adjoin Ψ s).restrictScalars k) hx

theorem indep_subalgebra (Ψ : IntermediateField k Ω) {A : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ a ∈ A, a ∈ adjoin Ψ s) {x : Ω} (hx : IsIntegral A x) : IsIntegral (adjoin Ψ s) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : A →+* adjoin Ψ s :=
    { toFun := fun a => ⟨a, hA a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have e : (algebraMap (adjoin Ψ s) Ω).comp φ = algebraMap A Ω := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e]
  exact hpx

theorem indep_mono (Ψ : IntermediateField k Ω) {s t : Set Ω} (h₁ : s ⊆ adjoin Ψ t)
    (h₂ : ∀ x ∈ t, IsIntegral (adjoin Ψ s) x) : translateWitt Ψ s = translateWitt Ψ t := by
  show Algebra.trdeg Ψ (adjoin Ψ s) = Algebra.trdeg Ψ (adjoin Ψ t)
  have hle : adjoin Ψ s ≤ adjoin Ψ t := adjoin_le_iff.mpr h₁
  let _ : Algebra (adjoin Ψ s) (adjoin Ψ t) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower Ψ (adjoin Ψ s) (adjoin Ψ t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (adjoin Ψ s) (adjoin Ψ t) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : adjoin Ψ t ≤ (algebraicClosure (adjoin Ψ s) Ω).restrictScalars Ψ :=
    adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (h₂ x hx).isAlgebraic
  have : Algebra.IsAlgebraic (adjoin Ψ s) (adjoin Ψ t) := by
    constructor
    intro z
    rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective (adjoin Ψ t) Ω)]
    exact mem_algebraicClosure_iff.mp (hc z.2)
  have : FaithfulSMul Ψ (adjoin Ψ s) :=
    (faithfulSMul_iff_algebraMap_injective (R := Ψ) (A := adjoin Ψ s)).mpr
      (algebraMap Ψ (adjoin Ψ s)).injective
  have : FaithfulSMul (adjoin Ψ s) (adjoin Ψ t) :=
    (faithfulSMul_iff_algebraMap_injective (R := adjoin Ψ s) (A := adjoin Ψ t)).mpr
      (algebraMap (adjoin Ψ s) (adjoin Ψ t)).injective
  have h0 : Algebra.trdeg (adjoin Ψ s) (adjoin Ψ t) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq Ψ (adjoin Ψ s) (A := adjoin Ψ t), h0, add_zero]

theorem inr_coord_isIntegral {z : S.ι → Ω} (hz : S.On2 z) (j : Fin S.M) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (.inl i))) (z (.inr j)) := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range fun i => z (.inl i)) :=
    aeval fun i => ⟨z (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
  have h0 : (aeval z : S.R →ₐ[k] Ω).toRingHom
      (χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j))) = 0 :=
    RingHom.mem_ker.mp (hz hI)
  rw [Polynomial.hom_eval₂] at h0
  rw [Polynomial.eval₂_map]
  convert h0 using 2
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [φ]
  · simp

theorem degree_eq_of_algebraic (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) {m : ℕ} (hm : translateWitt Ψ (Set.range y) = m) :
    (Ψ ⊔ S.kerFixedField (S.map_mem2 y)).relfinrank (Ψ ⊔ S.kerFixedField y) * S.degree4 Ψ (S.map_mem2 y) = S.d ^ m * S.degree4 Ψ y := by
  have hz : S.On2 (S.map_mem2 y) := PolarizedDynamicalSystem.On2.map_mem2 h
  have hFieldLe3 : S.kerFixedField (S.map_mem2 y) ≤ S.kerFixedField y := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  have hm1 : translateWitt Ψ (Set.range (S.map_mem2 y)) = m := by
    refine (indep_mono Ψ ?_ ?_).trans hm
    · rintro _ ⟨i, rfl⟩
      exact mem_adjoin_of_mem_adjoin_base Ψ (hFieldLe3 (subset_adjoin k _ ⟨i, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      exact indep_subalgebra Ψ (fun a ha => mem_adjoin_of_mem_adjoin_base Ψ (algebra_adjoin_le_adjoin k _ ha))
        (S.coord_isIntegral_on h i)
  have hRankEq : translateWitt Ψ (Set.range fun i => S.map_mem2 y (.inl i)) = m := by
    refine (indep_mono Ψ ?_ ?_).trans hm1
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin Ψ _ ⟨.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      cases j with
      | inl i =>
        have hmem : S.map_mem2 y (.inl i) ∈ adjoin Ψ (Set.range fun i => S.map_mem2 y (.inl i)) :=
          subset_adjoin Ψ _ ⟨i, rfl⟩
        exact isIntegral_algebraMap (A := Ω)
          (x := (⟨_, hmem⟩ : adjoin Ψ (Set.range fun i => S.map_mem2 y (.inl i))))
      | inr j =>
        exact indep_subalgebra Ψ (fun a ha => mem_adjoin_of_mem_adjoin_base Ψ (algebra_adjoin_le_adjoin k _ ha))
          (S.inr_coord_isIntegral hz j)
  obtain ⟨u, hu, hWitness⟩ := BoundContext.D.exists_linear_sup_bound_of_trdeg_eq Ψ (fun i => S.map_mem2 y (.inl i)) hRankEq
  have hv' : ∀ O : ValuationSubring Ω, Over Ψ O →
      max 1 (maxValuation2 O u) = max 1 (maxValuation2 O fun i => S.map_mem2 y (.inl i)) := by
    intro O hO
    have hOver10 : Over k O := fun c => by
      have := hO (algebraMap k Ψ c)
      rwa [← IsScalarTower.algebraMap_apply] at this
    refine le_antisymm (max_le (le_max_left _ _) ?_) (max_le (le_max_left _ _) (hWitness O hO))
    exact Finset.sup_le (f := fun a => O.valuation (u a)) fun a _ => valuation_family_over O hOver10 _ (hu a)
  have hu1 : ∀ a, u a ∈ S.kerFixedField (S.map_mem2 y) := by
    intro a
    have hs : Submodule.span k (Set.range fun i => S.map_mem2 y (.inl i)) ≤
        (S.kerFixedField (S.map_mem2 y)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨.inl i, rfl⟩
    exact hs (hu a)
  obtain ⟨-, h1⟩ := S.degree_pos_and_relfinrank_eq_pow_mul Ψ hz hm1 u hu1 1 one_pos fun O hO => by rw [pow_one]; exact hv' O hO
  obtain ⟨-, h2⟩ := S.degree_pos_and_relfinrank_eq_pow_mul Ψ h hm u (fun a => hFieldLe3 (hu1 a)) S.d (by have := S.two_le; omega)
    fun O hO => by
      have hOver10 : Over k O := fun c => by
        have := hO (algebraMap k Ψ c)
        rwa [← IsScalarTower.algebraMap_apply] at this
      rw [hv' O hO]
      exact S.pole Ω y O hOver10 h
  rw [one_pow, one_mul] at h1
  have hSupLe5 : Ψ ⊔ adjoin k (Set.range u) ≤ Ψ ⊔ S.kerFixedField (S.map_mem2 y) :=
    sup_le_sup_left (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hu1)) _
  have hAdjoinLe9 : Ψ ⊔ S.kerFixedField (S.map_mem2 y) ≤ Ψ ⊔ S.kerFixedField y := sup_le_sup_left hFieldLe3 _
  rw [← h1, ← h2, ← IntermediateField.relfinrank_mul_relfinrank hSupLe5 hAdjoinLe9]
  exact mul_comm _ _
theorem relfinrank_le_degree_of_mem_span (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) {m : ℕ} (hm : translateWitt Ψ (Set.range y) = m)
    (u : Fin m → Ω) (hu : ∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) :
    (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.kerFixedField y) ≤ S.degree4 Ψ y := by
  have hpos := S.degree_iterate_le Ψ h
  by_cases hb : BddAbove {N | ∃ (m : ℕ) (u : Fin m → Ω), translateWitt Ψ (Set.range y) = m ∧
      (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
        N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.kerFixedField y)}
  · exact le_csSup hb ⟨m, u, hm, hu, rfl⟩
  · exfalso
    have h0 : S.degree4 Ψ y = 0 := Nat.sSup_of_not_bddAbove hb
    omega
theorem trdeg_adjoin_bot_eq (s : Set Ω) : translateWitt (⊥ : IntermediateField k Ω) s = translateWitt k s := by
  unfold translateWitt
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap (⊥ : IntermediateField k Ω)
        (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω)
    (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [trdeg_eq_zero, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.2 (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    exact fun x hx => (bot_le : ⊥ ≤ adjoin k s) hx
  exact (equivOfEq h2).trdeg_eq
theorem adjoin_map_finiteDimensional {y : S.ι → Ω} (h : S.GeneralPosition2 y) : (S.kerFixedField (S.map_mem2 y)).relfinrank (S.kerFixedField y) = S.d ^ S.n := by
  have hOn : S.On2 y := h.ge
  have hm : translateWitt (⊥ : IntermediateField k Ω) (Set.range y) = S.n := by
    rw [trdeg_adjoin_bot_eq]; exact (S.generalPosition_iff hOn).1 h
  have key := S.degree_eq_of_algebraic ⊥ hOn hm
  have hg : S.GeneralPosition2 (S.map_mem2 y) := (S.generalPosition_map hOn).2 h
  have hDegreeEq12 : S.degree4 ⊥ (S.map_mem2 y) = S.degree4 ⊥ y := S.degree_bot_eq_of_defect_ideal_eq (hg.trans h.symm)
  have hpos := S.degree_iterate_le ⊥ hOn
  simp only [bot_sup_eq] at key
  rw [hDegreeEq12] at key
  exact Nat.eq_of_mul_eq_mul_right hpos key
theorem adjoinRange_map_le (z : S.ι → Ω) : S.kerFixedField (S.map_mem2 z) ≤ S.kerFixedField z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem adjoin_iterate_le (z : S.ι → Ω) (l : ℕ) : S.kerFixedField (S.map_mem2^[l] z) ≤ S.kerFixedField z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.adjoinRange_map_le _).trans ih

theorem on_iterate {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) : S.On2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map_mem2

theorem trdeg_adjoin_range_map_eq_of_on (Ψ : IntermediateField k Ω) {z : S.ι → Ω} (h : S.On2 z) :
    translateWitt Ψ (Set.range (S.map_mem2 z)) = translateWitt Ψ (Set.range z) := by
  set A := adjoin Ψ (Set.range (S.map_mem2 z)) with hA
  set B := adjoin Ψ (Set.range z) with hB
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 := S.adjoinRange_map_le z (subset_adjoin k _ ⟨i, rfl⟩)
    have h2 : S.kerFixedField z ≤ B.restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin Ψ _ hx)
    exact h2 h1
  have hle : Algebra.adjoin k (Set.range (S.map_mem2 z)) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range (S.map_mem2 z)) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint : ∀ x ∈ Set.range z, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hpx⟩ := S.coord_isIntegral_on h i
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range (S.map_mem2 z))) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range z)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have hTrdegAdd := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at hTrdegAdd
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [hTrdegAdd]
  exact e.trdeg_eq

theorem degree_map_eq (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) :
    translateWitt Ψ (Set.range (S.map_mem2^[l] y)) = translateWitt Ψ (Set.range y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', S.trdeg_adjoin_range_map_eq_of_on Ψ (S.on_iterate h l), ih]


theorem degree_pos_of_on (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.On2 y) {m : ℕ} (hm : translateWitt Ψ (Set.range y) = m) (l : ℕ) :
    (Ψ ⊔ S.kerFixedField (S.map_mem2^[l] y)).relfinrank (Ψ ⊔ S.kerFixedField y) * S.degree4 Ψ (S.map_mem2^[l] y) = S.d ^ (l * m) * S.degree4 Ψ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hOn := S.on_iterate h l
    have key := S.degree_eq_of_algebraic Ψ hOn ((S.degree_map_eq Ψ h l).trans hm)
    have hFixedFieldLe : Ψ ⊔ S.kerFixedField (S.map_mem2 (S.map_mem2^[l] y)) ≤ Ψ ⊔ S.kerFixedField (S.map_mem2^[l] y) :=
      sup_le_sup_left (S.adjoinRange_map_le _) Ψ
    have hFixedIterLe : Ψ ⊔ S.kerFixedField (S.map_mem2^[l] y) ≤ Ψ ⊔ S.kerFixedField y :=
      sup_le_sup_left (S.adjoin_iterate_le y l) Ψ
    rw [Function.iterate_succ_apply', ← relfinrank_mul_relfinrank hFixedFieldLe hFixedIterLe]
    calc _ = ((Ψ ⊔ S.kerFixedField (S.map_mem2 (S.map_mem2^[l] y))).relfinrank (Ψ ⊔ S.kerFixedField (S.map_mem2^[l] y)) *
          S.degree4 Ψ (S.map_mem2 (S.map_mem2^[l] y))) * (Ψ ⊔ S.kerFixedField (S.map_mem2^[l] y)).relfinrank (Ψ ⊔ S.kerFixedField y) := by
          ring
      _ = S.d ^ m * ((Ψ ⊔ S.kerFixedField (S.map_mem2^[l] y)).relfinrank (Ψ ⊔ S.kerFixedField y) *
          S.degree4 Ψ (S.map_mem2^[l] y)) := by rw [key]; ring
      _ = _ := by rw [ih]; ring
theorem on_of_generalPosition {w : S.ι → Ω} (h : S.GeneralPosition2 w) : S.On2 w := by
  have h' : defectIdeal k w = S.I := h
  show S.I ≤ defectIdeal k w
  rw [h']

theorem generalPosition_iterate (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition2 y) : S.GeneralPosition2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.generalPosition_map (S.on_of_generalPosition ih)).mpr ih

theorem coordField_map_le (w : S.ι → Ω) : S.kerFixedField (S.map_mem2 w) ≤ S.kerFixedField w := by
  unfold PolarizedDynamicalSystem.kerFixedField
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  have hj : S.map_mem2 w j ∈ Algebra.adjoin k (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F j, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hj

theorem coordField_iterate_le (l : ℕ) (w : S.ι → Ω) : S.kerFixedField (S.map_mem2^[l] w) ≤ S.kerFixedField w := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.coordField_map_le _).trans ih

theorem adjoin_iterate_finiteDimensional (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition2 y) :
    (S.kerFixedField (S.map_mem2^[l] y)).relfinrank (S.kerFixedField y) = S.d ^ (l * S.n) := by
  induction l with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← IntermediateField.relfinrank_mul_relfinrank
      (S.coordField_map_le _) (S.coordField_iterate_le l y), ih,
      S.adjoin_map_finiteDimensional (S.generalPosition_iterate l h)]
    ring

theorem valuation_iterate_bound (l : ℕ) (y : S.ι → Ω) (h : S.On2 y) (O : ValuationSubring Ω)
    (hO : ∀ a ∈ Algebra.adjoin k (Set.range (S.map_mem2^[l] y)), a ∈ O) (i : S.ι) : y i ∈ O := by
  induction l generalizing y i with
  | zero => exact hO _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  | succ l ih =>
    have h1 : ∀ j, S.map_mem2 y j ∈ O := fun j => ih (S.map_mem2 y) h.map_mem2 hO j
    have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.map_mem2 y)), a ∈ O := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h1 j
      | algebraMap c =>
        exact hO _ (Subalgebra.algebraMap_mem _ c)
      | add x x' _ _ hx hx' => exact O.add_mem _ _ hx hx'
      | mul x x' _ _ hx hx' => exact O.mul_mem _ _ hx hx'
    exact (D.is_integral_iff_mem_all_valuation_rings _ _).mp (S.coord_isIntegral_on h i) O h2

theorem coord_isIntegral_over_iterate (l : ℕ) {y : S.ι → Ω} (h : S.On2 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range (S.map_mem2^[l] y))) (y i) :=
  (D.is_integral_iff_mem_all_valuation_rings _ _).mpr fun O hO => S.valuation_iterate_bound l y h O hO i

theorem isIntegrallyClosed_coordRing {w : S.ι → Ω} (h : S.GeneralPosition2 w) :
    IsIntegrallyClosed (Algebra.adjoin k (Set.range w)) := by
  have h' : defectIdeal k w = S.I := h
  have hk : S.I = RingHom.ker (aeval w : S.R →ₐ[k] Ω).rangeRestrict := by
    rw [AlgHom.ker_rangeRestrict]
    exact h'.symm
  let e1 : (S.R ⧸ S.I) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    (Ideal.quotientEquivAlgOfEq k hk).trans
      (Ideal.quotientKerAlgEquivOfSurjective (aeval w : S.R →ₐ[k] Ω).rangeRestrict_surjective)
  let e2 : Algebra.adjoin k (Set.range w) ≃ₐ[k] (aeval w : S.R →ₐ[k] Ω).range :=
    Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k w)
  have := S.normal
  exact IsIntegrallyClosed.of_equiv (e1.trans e2.symm).toRingEquiv

theorem fiber_card_le_degree2 (l : ℕ) (z : S.ι → Ω) : {y | S.On2 y ∧ S.map_mem2^[l] y = z}.ncard ≤ S.d ^ (l * S.n) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero]
    calc _ ≤ ({z} : Set (S.ι → Ω)).ncard :=
          Set.ncard_le_ncard (fun y hy => hy.2) (Set.finite_singleton z)
      _ = 1 := Set.ncard_singleton z
  obtain ⟨G, hG, -⟩ := S.exists_iterate_polys2 l hl
  obtain ⟨Ω₀, _, _, y₀, hy₀, -⟩ := S.exists_restricted_action
  have hu : (fun a => aeval y₀ (G a)) = S.map_mem2^[l] y₀ := hG Ω₀ y₀
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) := by
    rw [hu]
    exact S.isIntegrallyClosed_coordRing (S.generalPosition_iterate l hy₀)
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (G a))) (y₀ i) := by
    rw [hu]
    exact S.coord_isIntegral_over_iterate l (S.on_of_generalPosition hy₀)
  have key := D.fiber_card_le_degree2 y₀ G hn hi Ω z
  have hSetEq14 : {y' : S.ι → Ω | defectIdeal k y₀ ≤ defectIdeal k y' ∧ ∀ a, aeval y' (G a) = z a} =
      {y | S.On2 y ∧ S.map_mem2^[l] y = z} := by
    ext y'
    have h0 : defectIdeal k y₀ = S.I := hy₀
    simp only [Set.mem_ofPred_eq]
    rw [h0, ← hG Ω y', funext_iff]
    exact Iff.rfl
  have hr : (adjoin k (Set.range (S.map_mem2^[l] y₀))).relfinrank (adjoin k (Set.range y₀)) =
      S.d ^ (l * S.n) := S.adjoin_iterate_finiteDimensional l hy₀
  rw [hSetEq14, hu, hr] at key
  have hfin := Set.finite_of_encard_le_coe key
  rw [← hfin.cast_ncard_eq] at key
  exact_mod_cast key
theorem exists_iterate_polynomials (u : ℕ) : ∃ G : S.ι → S.R, ∀ (K : Type) [Field K] [Algebra k K]
    (y : S.ι → K) (i : S.ι), aeval y (G i) = S.map_mem2^[u] y i := by
  induction u with
  | zero => exact ⟨X, fun K _ _ y i => by simp⟩
  | succ u ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨fun i => bind₁ G (S.F i), fun K _ _ y i => ?_⟩
    rw [Function.iterate_succ_apply', aeval_bind₁]
    have hFunEq9 : (fun j => aeval y (G j)) = S.map_mem2^[u] y := funext (hG K y)
    rw [hFunEq9]
    rfl

theorem on_mapIter {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) : S.On2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map_mem2

theorem fieldOf_map_le (z : S.ι → Ω) : S.kerFixedField (S.map_mem2 z) ≤ S.kerFixedField z := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  show aeval z (S.F i) ∈ adjoin k (Set.range z)
  have : aeval z (S.F i) ∈ Algebra.adjoin k (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨S.F i, rfl⟩
  exact algebra_adjoin_le_adjoin k _ this

theorem fieldOf_iterate_le (z : S.ι → Ω) (l : ℕ) : S.kerFixedField (S.map_mem2^[l] z) ≤ S.kerFixedField z := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.fieldOf_map_le _).trans ih

theorem valuation_bound_of_on {y : S.ι → Ω} (h : S.On2 y) (O : ValuationSubring Ω) (hO : Over k O)
    (u : ℕ) : max 1 (maxValuation2 O fun i => S.map_mem2^[u] y (.inl i)) =
      max 1 (maxValuation2 O fun i => y (.inl i)) ^ (S.d ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    have key := S.pole Ω (S.map_mem2^[u] y) O hO (S.on_mapIter h u)
    have hFunEq9 : (fun i => S.map_mem2 (S.map_mem2^[u] y) (.inl i)) =
        fun i => aeval (S.map_mem2^[u] y) (S.F (.inl i)) := rfl
    rw [hFunEq9, key, ih, ← pow_mul, pow_succ]

theorem valuation_base_coords (t : Fin S.n → Ω) (O : ValuationSubring Ω) (hO : Over k O) {x : Ω}
    (hx : x ∈ Submodule.span k (Set.range t)) : O.valuation x ≤ max 1 (maxValuation2 O t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i))
  | zero => simp
  | add x z _ _ hx hz => exact (Valuation.map_add _ _ _).trans (max_le hx hz)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    have hc : O.valuation (algebraMap k Ω c) ≤ 1 := by
      rw [O.valuation_le_one_iff]; exact hO c
    exact (mul_le_of_le_one_left' hc).trans hx

theorem over_bot_of_over (O : ValuationSubring Ω) (hO : Over k O) :
    Over (⊥ : IntermediateField k Ω) O := by
  intro c
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp c.2
  show (c : Ω) ∈ O
  rw [← hc']
  exact hO c'

theorem over_of_over_bot (O : ValuationSubring Ω)
    (hO : Over (⊥ : IntermediateField k Ω) O) : Over k O := fun c =>
  hO ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩

theorem valuation_sup_family (y : S.ι → Ω) (O : ValuationSubring Ω) {α : Type} [Fintype α]
    (a : α → Ω) (ha : ∀ i, a i ∈ O) {e : ℕ} (he : 0 < e)
    (hrel : max 1 (maxValuation2 O a) = max 1 (maxValuation2 O fun i => y (.inl i)) ^ e) (j : Fin S.n) :
    y (.inl j) ∈ O := by
  have h1 : maxValuation2 O a ≤ 1 := Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (ha i)
  rw [max_eq_left h1] at hrel
  have h3 : max 1 (maxValuation2 O fun i => y (.inl i)) ≤ 1 := by
    by_contra hc
    push Not at hc
    have h4 := one_lt_pow' hc he.ne'
    rw [← hrel] at h4
    exact lt_irrefl _ h4
  rw [← O.valuation_le_one_iff]
  exact (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans h3)

theorem coord_isIntegral_of_on {y : S.ι → Ω} (h : S.On2 y) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j => y (.inl j))) (y i) := by
  set E₀ := Algebra.adjoin k (Set.range fun j => y (.inl j))
  have hmem : ∀ j, y (.inl j) ∈ E₀ := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  rcases i with i | j
  · exact isIntegral_algebraMap (R := E₀) (A := Ω) (x := ⟨_, hmem i⟩)
  · obtain ⟨χ, hχ, hI⟩ := S.integral j
    have h1 := RingHom.mem_ker.mp (h hI)
    let φ : MvPolynomial (Fin S.n) k →+* E₀ := eval₂Hom (algebraMap k E₀) fun j => ⟨_, hmem j⟩
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have hφ : (algebraMap E₀ Ω).comp φ =
        (aeval y).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [φ, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, aeval_C]
        rfl
      · simp [φ]
    have hy : y (.inr j) = (aeval y : S.R →ₐ[k] Ω).toRingHom (X (.inr j)) := by simp
    rw [Polynomial.eval₂_map, hφ, hy, ← Polynomial.hom_eval₂]
    exact h1

theorem valuation_reindex_of_on {y : S.ι → Ω} (h : S.On2 y) {α : Type} (a : α → Ω)
    (ha : ∀ O : ValuationSubring Ω, Over k O → (∀ i, a i ∈ O) → ∀ j, y (.inl j) ∈ O) (i : S.ι) :
    IsIntegral (Algebra.adjoin k (Set.range a)) (y i) := by
  rw [BoundContext.D.is_integral_iff_mem_all_valuation_rings]
  intro O hA
  have hO : Over k O := fun c => hA _ (Subalgebra.algebraMap_mem _ c)
  have hinl := ha O hO (fun i => hA _ (Algebra.subset_adjoin ⟨i, rfl⟩))
  have hE : ∀ x ∈ Algebra.adjoin k (Set.range fun j => y (.inl j)), x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hinl j
    | algebraMap c => exact hO c
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  exact (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ (y i)).mp (S.coord_isIntegral_of_on h i) O hE

omit [IsAlgClosed k] in
theorem trdeg_adjoin_bot_eq2 (s : Set Ω) : translateWitt (⊥ : IntermediateField k Ω) s = translateWitt k s := by
  unfold translateWitt
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul k (⊥ : IntermediateField k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap k (⊥ : IntermediateField k Ω)).injective
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s)).injective
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← h2]
  rfl

omit [IsAlgClosed k] in
theorem indep_reindex (Ψ : IntermediateField k Ω) {α β : Type} (a : α → Ω) (b : β → Ω)
    (hab : ∀ i, a i ∈ adjoin Ψ (Set.range b))
    (hint : ∀ j, IsIntegral (Algebra.adjoin k (Set.range a)) (b j)) :
    translateWitt Ψ (Set.range a) = translateWitt Ψ (Set.range b) := by
  set A := adjoin Ψ (Set.range a) with hA
  set B := adjoin Ψ (Set.range b) with hB
  have hAB : A ≤ B := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hle : Algebra.adjoin k (Set.range a) ≤ (A.restrictScalars k).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact subset_adjoin Ψ _ ⟨i, rfl⟩)
  let φ : Algebra.adjoin k (Set.range a) →+* A :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hint' : ∀ x ∈ Set.range b, IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hint j
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hφ : (algebraMap A Ω).comp φ = algebraMap (Algebra.adjoin k (Set.range a)) Ω :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hφ]
    exact hpx
  let C := adjoin A (Set.range b)
  have hC : Algebra.IsAlgebraic A C := isAlgebraic_adjoin hint'
  have hBC : B ≤ C.restrictScalars Ψ := adjoin_le_iff.mpr (fun x hx => subset_adjoin A _ hx)
  let B' := extendScalars hAB
  have halg : Algebra.IsAlgebraic A B' := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic A (⟨x.1, hBC x.2⟩ : C) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic A (x.1 : Ω) :=
      (IntermediateField.isAlgebraic_iff (x := (⟨x.1, hBC x.2⟩ : C))).mp hx
    exact IntermediateField.isAlgebraic_iff.mpr hx'
  have : FaithfulSMul Ψ A :=
    (faithfulSMul_iff_algebraMap_injective Ψ A).mpr (algebraMap Ψ A).injective
  have : FaithfulSMul A B' :=
    (faithfulSMul_iff_algebraMap_injective A B').mpr (algebraMap A B').injective
  have hTrdegAdd := trdeg_add_eq (A := B') Ψ A
  have h0 : Algebra.trdeg A B' = 0 := trdeg_eq_zero_iff.mpr halg
  rw [h0, add_zero] at hTrdegAdd
  let e : B' ≃ₐ[Ψ] B :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  show Algebra.trdeg Ψ A = Algebra.trdeg Ψ B
  rw [hTrdegAdd]
  exact e.trdeg_eq

omit [IsAlgClosed k] in
theorem card_le_of_indep {m : ℕ} (w : Fin m → Ω) (hw : translateWitt k (Set.range w) = m) :
    AlgebraicIndependent k w := by
  set F := adjoin k (Set.range w)
  let x : Fin m → F := fun a => ⟨w a, subset_adjoin k _ ⟨a, rfl⟩⟩
  have htop : ∀ e : F, e ∈ adjoin k (Set.range x) := by
    intro e
    have hm : (e : Ω) ∈ (adjoin k (Set.range x)).map F.val := by
      rw [adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', hOneLeE4, hee'⟩ := hm
    have : e' = e := Subtype.val_injective hee'
    exact this ▸ hOneLeE4
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun e => isAlgebraic_algebraMap (⟨e, htop e⟩ : adjoin k (Set.range x))⟩
  have : FaithfulSMul k F :=
    (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have hle : Cardinal.mk (Fin m) ≤ Algebra.trdeg k F := by
    rw [Cardinal.mk_fin]
    exact (show Algebra.trdeg k F = m from hw).ge
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hle
  exact hb.1.map' (f := F.val) Subtype.val_injective

theorem comap_prime_divisor {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) {m : ℕ} (hm : Algebra.trdeg k (S.R ⧸ D) = m) :
    ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
      {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z}.ncard ≤ C * S.d ^ (u * m) := by
  classical
  obtain ⟨K, _, _, _, y₀, hy₀⟩ := BoundContext.D.trivialAbelianVariety h
  have hOn : S.On2 y₀ := by unfold On2; rw [hy₀]; exact h'
  refine ⟨S.degree4 ⊥ y₀, fun Ω' _ _ u z => ?_⟩
  have hm0 : translateWitt (⊥ : IntermediateField k K) (Set.range y₀) = m := by
    rw [trdeg_adjoin_bot_eq2, BoundContext.D.trdeg_eq_of_generators, hy₀, hm]
  have hd : 0 < S.d ^ u := pow_pos (by have := S.two_le; omega) u
  have hFieldLe3 : ∀ x ∈ S.kerFixedField y₀, x ∈ adjoin (⊥ : IntermediateField k K) (Set.range y₀) := by
    intro x hx
    have hle : S.kerFixedField y₀ ≤ (adjoin (⊥ : IntermediateField k K) (Set.range y₀)).restrictScalars k :=
      adjoin_le_iff.mpr (fun x hx => subset_adjoin (⊥ : IntermediateField k K) _ hx)
    exact hle hx
  set t : Fin S.n → K := fun i => S.map_mem2^[u] y₀ (.inl i) with ht
  have hTMemFixed : ∀ i, t i ∈ S.kerFixedField y₀ := fun i =>
    S.fieldOf_iterate_le y₀ u (subset_adjoin k _ ⟨.inl i, rfl⟩)
  have hPole : ∀ O : ValuationSubring K, Over k O →
      max 1 (maxValuation2 O t) = max 1 (maxValuation2 O fun i => y₀ (.inl i)) ^ (S.d ^ u) :=
    fun O hO => S.valuation_bound_of_on hOn O hO u
  have hIntegralY0 : ∀ j, IsIntegral (Algebra.adjoin k (Set.range t)) (y₀ j) :=
    S.valuation_reindex_of_on hOn t
      (fun O hO hOver11 => S.valuation_sup_family y₀ O t hOver11 hd (hPole O hO))
  have hTransDegEq : translateWitt (⊥ : IntermediateField k K) (Set.range t) = m :=
    (indep_reindex ⊥ t y₀ (fun i => hFieldLe3 _ (hTMemFixed i)) hIntegralY0).trans hm0
  obtain ⟨w, hWSpec2, hwv⟩ := BoundContext.D.exists_linear_sup_bound_of_trdeg_eq (⊥ : IntermediateField k K) t hTransDegEq
  have hWMem5 : ∀ a, w a ∈ S.kerFixedField y₀ := fun a =>
    (Submodule.span_le (p := (S.kerFixedField y₀).toSubalgebra.toSubmodule)).mpr
      (by rintro _ ⟨i, rfl⟩; exact hTMemFixed i) (hWSpec2 a)
  have hrel : ∀ O : ValuationSubring K, Over k O →
      max 1 (maxValuation2 O w) = max 1 (maxValuation2 O fun i => y₀ (.inl i)) ^ (S.d ^ u) := by
    intro O hO
    rw [← hPole O hO]
    apply le_antisymm
    · exact max_le le_sup_left
        (Finset.sup_le fun a _ => S.valuation_base_coords t O hO (hWSpec2 a))
    · exact max_le le_sup_left (hwv O (over_bot_of_over O hO))
  have hIntegralOverW : ∀ j, IsIntegral (Algebra.adjoin k (Set.range w)) (y₀ j) :=
    S.valuation_reindex_of_on hOn w
      (fun O hO hOver11 => S.valuation_sup_family y₀ O w hOver11 hd (hrel O hO))
  have hTranslate5 : translateWitt k (Set.range w) = m := by
    rw [← trdeg_adjoin_bot_eq2]
    exact (indep_reindex ⊥ w y₀ (fun a => hFieldLe3 _ (hWMem5 a)) hIntegralOverW).trans hm0
  have hind := card_le_of_indep w hTranslate5
  obtain ⟨-, hIndexWeightEq⟩ := S.degree_pos_and_relfinrank_eq_pow_mul ⊥ hOn hm0 w hWMem5 (S.d ^ u) hd
    (fun O hO => hrel O (over_of_over_bot O hO))
  rw [bot_sup_eq, bot_sup_eq] at hIndexWeightEq
  obtain ⟨G, hG⟩ := S.exists_iterate_polynomials u
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).mp (hWSpec2 a)
  let P : Fin m → S.R := fun a => ∑ i, c a i • G (.inl i)
  have hP : ∀ (K' : Type) [Field K'] [Algebra k K'] (y : S.ι → K') (a : Fin m),
      aeval y (P a) = ∑ i, c a i • S.map_mem2^[u] y (.inl i) := by
    intro K' _ _ y a
    simp [P, map_sum, map_smul, hG]
  have hAevalP : (fun a => aeval y₀ (P a)) = w := funext fun a => by rw [hP]; exact hc a
  have hn : IsIntegrallyClosed (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) := by
    rw [hAevalP]
    exact IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y₀ (P a))) (y₀ i) := by
    rw [hAevalP]; exact hIntegralOverW
  have hcard := BoundContext.D.fiber_card_le_degree2 y₀ P hn hi Ω' (fun a => ∑ i, c a i • z (.inl i))
  rw [hAevalP] at hcard
  have hsub : {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z} ⊆
      {y' : S.ι → Ω' | defectIdeal k y₀ ≤ defectIdeal k y' ∧ ∀ a, aeval y' (P a) = ∑ i, c a i • z (.inl i)} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨by rw [hy₀]; exact hy1, fun a => ?_⟩
    rw [hP, hy2]
  have hfin := (Set.encard_le_encard hsub).trans hcard
  have hValEq14 : (adjoin k (Set.range w)).relfinrank (adjoin k (Set.range y₀)) =
      S.degree4 ⊥ y₀ * S.d ^ (u * m) := by
    rw [show adjoin k (Set.range y₀) = S.kerFixedField y₀ from rfl, hIndexWeightEq, pow_mul]
    ring
  rw [hValEq14] at hfin
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hfin
def HasDegreeBound2 (g : S.R) (H : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω),
  Over k O → S.On2 y → O.valuation (aeval y g) ≤ max 1 (maxValuation2 O fun i => y (.inl i)) ^ H
theorem valuation_le_max_pow {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (p : Polynomial K) (hp : p.Monic) {x : K} (hx : p.eval x = 0) {C : Γ}
    (hC : 1 ≤ C) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ C ^ (p.natDegree - i)) : v x ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : v x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hC.trans hlt.le))
  have hsum : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < v (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hpos : p.natDegree - i ≠ 0 := by omega
    rw [map_mul, map_pow, map_pow]
    calc v (p.coeff i) * v x ^ i ≤ C ^ (p.natDegree - i) * v x ^ i :=
          mul_le_mul' (h i hi') le_rfl
      _ < v x ^ (p.natDegree - i) * v x ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hpos)
            (pow_pos (zero_lt_iff.mpr hx0) _)
      _ = v x ^ p.natDegree := by rw [← pow_add]; congr 1; omega
  have heq : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have := Valuation.map_add_eq_of_lt_left v hsum
  rw [← heq, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem valuation_eval_le {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (w : σ → L) {B : O.ValueGroup} (hB : 1 ≤ B) (hw : ∀ s, O.valuation (w s) ≤ B)
    (P : MvPolynomial σ k) : O.valuation (aeval w P) ≤ B ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  calc O.valuation (algebraMap k L (P.coeff d)) * ∏ i ∈ d.support, O.valuation (w i ^ d i)
        ≤ 1 * ∏ i ∈ d.support, B ^ d i := by
          apply mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          apply Finset.prod_le_prod'
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hw i) _
    _ = B ^ (d.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ P.totalDegree := pow_le_pow_right' hB (le_totalDegree hd)

theorem exists_supportDegree (g : S.R) : ∃ H, S.HasDegreeBound2 g H := by
  choose χ hChiMonic hχ using S.integral
  let T : Fin S.M → ℕ := fun j =>
    (Finset.range ((χ j).natDegree + 1)).sup fun i => ((χ j).coeff i).totalDegree
  refine ⟨(1 + ∑ j, T j) * g.totalDegree, ?_⟩
  intro Ω _ _ y O hO hy
  have hB : (1 : O.ValueGroup) ≤ max 1 (maxValuation2 O fun i => y (.inl i)) := le_max_left _ _
  set B := max 1 (maxValuation2 O fun i => y (.inl i)) with hBDef
  have hl : ∀ i, O.valuation (y (.inl i)) ≤ B := fun i =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i))
  have hr : ∀ j, O.valuation (y (.inr j)) ≤ B ^ T j := by
    intro j
    have hm := (hChiMonic j).map (aeval fun i => y (.inl i) : MvPolynomial (Fin S.n) k →ₐ[k] Ω).toRingHom
    apply valuation_le_max_pow O.valuation _ hm _ (one_le_pow₀ hB)
    · intro i hi
      rw [(hChiMonic j).natDegree_map] at hi ⊢
      rw [Polynomial.coeff_map]
      have hT : ((χ j).coeff i).totalDegree ≤ T j :=
        Finset.le_sup (f := fun i => ((χ j).coeff i).totalDegree) (Finset.mem_range.mpr (by omega))
      calc _ ≤ B ^ ((χ j).coeff i).totalDegree :=
            valuation_eval_le O hO _ hB (fun i => hl i) _
        _ ≤ B ^ T j := pow_le_pow_right' hB hT
        _ = (B ^ T j) ^ 1 := (pow_one _).symm
        _ ≤ (B ^ T j) ^ ((χ j).natDegree - i) :=
            pow_le_pow_right' (one_le_pow₀ hB) (by omega)
    · have h0 := hy (hχ j)
      rw [defectIdeal, RingHom.mem_ker] at h0
      have h1 : (aeval y : S.R →ₐ[k] Ω).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j)) (χ j)) = 0 := h0
      rw [Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval_map]
      convert h1 using 2
      all_goals first | (ext <;> simp) | simp
  have imported_bound_spec : ∀ s, O.valuation (y s) ≤ B ^ (1 + ∑ j, T j) := by
    rintro (i | j)
    · exact (hl i).trans (by
        simpa using pow_le_pow_right' hB (Nat.le_add_right 1 (∑ j, T j)))
    · refine (hr j).trans (pow_le_pow_right' hB ?_)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)
  calc O.valuation (aeval y g) ≤ (B ^ (1 + ∑ j, T j)) ^ g.totalDegree :=
        valuation_eval_le O hO y (one_le_pow₀ hB) imported_bound_spec g
    _ = B ^ ((1 + ∑ j, T j) * g.totalDegree) := (pow_mul _ _ _).symm
theorem exists_polynomial_bound_rank_aeval_span (hS : S.ShiftChainCondition) (Ψ : IntermediateField k Ω) {y : S.ι → Ω} (h : S.GeneralPosition2 y) {m : ℕ} (hm : translateWitt Ψ (Set.range y) = m) : ∃ C : ℕ,
    ∀ H, Module.rank Ψ (Submodule.span Ψ {a | ∃ g, S.HasDegreeBound2 g H ∧ a = aeval y g}) ≤ (C * (H + 1) ^ m : ℕ) :=
  by exact D.exists_polynomial_bound_rank_aeval_span S hS S.exists_supportDegree Ψ h hm

theorem isPrimeDivisor_trdeg_eq_sub_one {D : Ideal S.R} (hD : S.IsPrimeDivisor D) : D.IsPrime ∧ S.I ≤ D ∧ 0 < S.n ∧
    Algebra.trdeg k (S.R ⧸ D) = ((S.n - 1 : ℕ) : Cardinal) := by
  obtain ⟨h1, h2, h⟩ := hD
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 hlt
  rw [ha] at h ⊢
  have e : a + 1 = S.n := by exact_mod_cast h
  refine ⟨h1, h2, by omega, ?_⟩
  congr 1
  omega
theorem exists_valuation_bound {g : S.R} (hg : g ∉ S.I) : ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (u : ℕ) (z : S.ι → Ω),
    {y | S.On2 y ∧ S.map_mem2^[u] y = z ∧ aeval y g = 0}.ncard * S.d ^ u ≤ C * S.d ^ (u * S.n) := by
  classical
  have hT := S.finite_divisors_containing hg
  have hex : ∀ D ∈ {D | S.IsPrimeDivisor D ∧ g ∈ D}, ∃ C : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
      (u : ℕ) (z : S.ι → Ω),
        {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z}.ncard ≤ C * S.d ^ (u * (S.n - 1)) :=
    fun D hD => S.comap_prime_divisor (S.isPrimeDivisor_trdeg_eq_sub_one hD.1).1
      (S.isPrimeDivisor_trdeg_eq_sub_one hD.1).2.1 (S.isPrimeDivisor_trdeg_eq_sub_one hD.1).2.2.2
  choose! C hC using hex
  refine ⟨∑ D ∈ hT.toFinset, C D, fun Ω _ _ u z => ?_⟩
  have key : ∀ y : S.ι → Ω, S.On2 y → aeval y g = 0 →
      ∃ D, S.IsPrimeDivisor D ∧ g ∈ D ∧ D ≤ defectIdeal k y := by
    intro y hy hy0
    have hP : (defectIdeal k y).IsPrime := RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)
    have hgy : g ∈ defectIdeal k y := RingHom.mem_ker.2 hy0
    exact S.exists_prime_divisor_mem_le hP hy hg hgy
  rcases Nat.eq_zero_or_pos S.n with hn | hn
  · have h0 : {y | S.On2 y ∧ S.map_mem2^[u] y = z ∧ aeval y g = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, -, hy0⟩
      obtain ⟨D, hD, -, -⟩ := key y hy hy0
      have := (S.isPrimeDivisor_trdeg_eq_sub_one hD).2.2.1
      omega
    rw [h0, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  · have hsub : {y | S.On2 y ∧ S.map_mem2^[u] y = z ∧ aeval y g = 0} ⊆
        ⋃ D ∈ hT.toFinset, {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z} := by
      rintro y ⟨hy, hyz, hy0⟩
      obtain ⟨D, hD, hGMem18, hContains7⟩ := key y hy hy0
      exact Set.mem_iUnion₂.2 ⟨D, hT.mem_toFinset.2 ⟨hD, hGMem18⟩, hContains7, hyz⟩
    have hfin : (⋃ D ∈ hT.toFinset, {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z}).Finite := by
      refine (S.finite_iterate_fiber2 u z).subset fun y hy => ?_
      obtain ⟨D, hD, hContains7, hyz⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨le_trans (S.isPrimeDivisor_trdeg_eq_sub_one (hT.mem_toFinset.1 hD).1).2.1 hContains7, hyz⟩
    have hle : {y | S.On2 y ∧ S.map_mem2^[u] y = z ∧ aeval y g = 0}.ncard ≤
        (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) :=
      calc _ ≤ (⋃ D ∈ hT.toFinset, {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z}).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ ∑ D ∈ hT.toFinset, {y | D ≤ defectIdeal k y ∧ S.map_mem2^[u] y = z}.ncard :=
            hT.toFinset.set_ncard_biUnion_le _
        _ ≤ ∑ D ∈ hT.toFinset, C D * S.d ^ (u * (S.n - 1)) :=
            Finset.sum_le_sum fun D hD => hC D (hT.mem_toFinset.1 hD) Ω u z
        _ = _ := (Finset.sum_mul _ _ _).symm
    have e : u * (S.n - 1) + u = u * S.n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hn]
    calc _ ≤ (∑ D ∈ hT.toFinset, C D) * S.d ^ (u * (S.n - 1)) * S.d ^ u :=
          Nat.mul_le_mul_right _ hle
      _ = _ := by rw [mul_assoc, ← pow_add, e]

variable (hS : S.ShiftChainCondition)
omit [IsAlgClosed k] in
theorem aeval_polynomial_coord (w : S.ι → Ω) (Q : Polynomial S.R) (i : S.ι) :
    aeval w (Q.eval₂ (bind₁ S.F).toRingHom (X i)) =
      Q.eval₂ (aeval (S.map_mem2 w) : S.R →ₐ[k] Ω).toRingHom (w i) := by
  have hc : (aeval w : S.R →ₐ[k] Ω).toRingHom.comp (bind₁ S.F).toRingHom =
      (aeval (S.map_mem2 w) : S.R →ₐ[k] Ω).toRingHom := by
    have : (aeval w : S.R →ₐ[k] Ω).comp (bind₁ S.F) = aeval (S.map_mem2 w) :=
      MvPolynomial.algHom_ext fun j => by simp [map_mem2]
    rw [← this]; rfl
  have key := Polynomial.hom_eval₂ Q (bind₁ S.F).toRingHom (aeval w : S.R →ₐ[k] Ω).toRingHom (X i)
  rw [hc] at key
  have hx : (aeval w : S.R →ₐ[k] Ω).toRingHom (X i) = w i := aeval_X _ _
  rw [hx] at key
  exact key

theorem exists_monic_coord_poly (i : S.ι) : ∃ Q : Polynomial S.R, Q.Monic ∧ Q.natDegree ≤ S.d ^ S.n ∧
    Q.eval₂ (bind₁ S.F).toRingHom (X i) ∈ S.I := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.exists_restricted_action
  have hOn : S.On2 y₀ := by unfold On2; rw [hg]
  have hga : S.GeneralPosition2 (S.map_mem2 y₀) := (S.generalPosition_map hOn).2 hg
  let f : S.R →ₐ[k] Algebra.adjoin k (Set.range (S.map_mem2 y₀)) :=
    aeval fun j => ⟨S.map_mem2 y₀ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (Algebra.adjoin k (Set.range (S.map_mem2 y₀))).val.comp f = aeval (S.map_mem2 y₀) :=
    MvPolynomial.algHom_ext fun j => by simp [f]
  have hf : ∀ r, (f r : Ω₀) = aeval (S.map_mem2 y₀) r := fun r =>
    congrArg (fun g : S.R →ₐ[k] Ω₀ => g r) hcomp
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨r, hr⟩ := hb
    exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  have hKerLe7 : RingHom.ker f = S.I := by
    ext r
    rw [RingHom.mem_ker, ← hga, defectIdeal, RingHom.mem_ker, ← hf]
    constructor
    · intro h0; rw [h0]; rfl
    · intro h0; exact Subtype.ext h0
  have : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range (S.map_mem2 y₀))) := IsIntegrallyClosed.of_equiv
    ((Ideal.quotEquivOfEq hKerLe7.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv)
  have hint : IsIntegral (Algebra.adjoin k (Set.range (S.map_mem2 y₀))) (y₀ i) := S.coord_isIntegral_on hOn i
  have hfin : Module.finrank (adjoin k (Set.range (S.map_mem2 y₀))) Ω₀ = S.d ^ S.n := by
    rw [← relfinrank_top_right, ← htop]; exact S.adjoin_map_finiteDimensional hg
  have : FiniteDimensional (adjoin k (Set.range (S.map_mem2 y₀))) Ω₀ :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact pow_pos (by have := S.two_le; omega) _)
  have hIndexWeightEq : (minpoly (Algebra.adjoin k (Set.range (S.map_mem2 y₀))) (y₀ i)).natDegree ≤ S.d ^ S.n := by
    open IntermediateField.algebraAdjoinAdjoin in
    have hBelowFind := minpoly.isIntegrallyClosed_eq_field_fractions'
      (adjoin k (Set.range (S.map_mem2 y₀))) hint
    have h1 := minpoly.natDegree_le (A := adjoin k (Set.range (S.map_mem2 y₀))) (y₀ i)
    rw [hBelowFind, (minpoly.monic hint).natDegree_map] at h1
    exact h1.trans hfin.le
  obtain ⟨Q, hQ, hNatDegree7, hMonic55⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := f.toRingHom) hsurj _) (minpoly.monic hint)
  refine ⟨Q, hMonic55, hNatDegree7 ▸ hIndexWeightEq, ?_⟩
  rw [← hg, defectIdeal, RingHom.mem_ker, aeval_polynomial_coord]
  have hc : (aeval (S.map_mem2 y₀) : S.R →ₐ[k] Ω₀).toRingHom =
      (algebraMap (Algebra.adjoin k (Set.range (S.map_mem2 y₀))) Ω₀).comp f.toRingHom :=
    RingHom.ext fun r => (hf r).symm
  rw [hc, ← Polynomial.eval₂_map, hQ, ← Polynomial.aeval_def, minpoly.aeval]

theorem coord_isIntegral_base {y : S.ι → Ω} (h : S.On2 y) (i : S.ι) :
    IsIntegral (S.kerFixedField (S.map_mem2 y)) (y i) ∧
      (minpoly (S.kerFixedField (S.map_mem2 y)) (y i)).natDegree ≤ S.d ^ S.n := by
  obtain ⟨Q, hMonic55, hNatDegree7, hQ⟩ := S.exists_monic_coord_poly i
  let g : S.R →ₐ[k] S.kerFixedField (S.map_mem2 y) := aeval fun j => ⟨S.map_mem2 y j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hc : (aeval (S.map_mem2 y) : S.R →ₐ[k] Ω).toRingHom =
      (algebraMap (S.kerFixedField (S.map_mem2 y)) Ω).comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k (S.kerFixedField (S.map_mem2 y)) Ω).comp g = aeval (S.map_mem2 y) :=
      MvPolynomial.algHom_ext fun j => by simp [g]
    rw [← this]; rfl
  have h0 : Polynomial.aeval (y i) (Q.map g.toRingHom) = 0 := by
    have h1 := h hQ
    rw [defectIdeal, RingHom.mem_ker, aeval_polynomial_coord, hc, ← Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]; exact h1
  have hMonic54 : (Q.map g.toRingHom).Monic := hMonic55.map _
  refine ⟨⟨_, hMonic54, by rwa [Polynomial.aeval_def] at h0⟩, ?_⟩
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.min (S.kerFixedField (S.map_mem2 y)) (y i) hMonic54 h0)
  rw [hMonic55.natDegree_map] at h2
  exact h2.trans hNatDegree7

theorem charP_degree_case (hS : S.ShiftChainCondition) (p : ℕ) (hp : p.Prime) (hpk : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω₀, _, _, y₀, hg, htop⟩ := S.exists_restricted_action
  have hT := hS p hp hpk Ω₀ y₀ hg
  have hint : ∀ x ∈ Set.range (fun j => y₀ (.inr j)),
      IsIntegral (adjoin k (Set.range fun i => y₀ (.inl i))) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hEvalZero61⟩ := S.integral j
    let g : MvPolynomial (Fin S.n) k →ₐ[k] adjoin k (Set.range fun i => y₀ (.inl i)) :=
      aeval fun i => ⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hc : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom.comp (rename Sum.inl : _ →ₐ[k] S.R).toRingHom =
        (algebraMap (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g.toRingHom := by
      have : (IsScalarTower.toAlgHom k (adjoin k (Set.range fun i => y₀ (.inl i))) Ω₀).comp g =
          (aeval y₀ : S.R →ₐ[k] Ω₀).comp (rename Sum.inl) :=
        MvPolynomial.algHom_ext fun i => by simp [g]
      exact RingHom.ext fun r => (DFunLike.congr_fun this r).symm
    have h0 : χ.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ defectIdeal k y₀ := by
      rw [hg]; exact hEvalZero61
    rw [defectIdeal, RingHom.mem_ker] at h0
    have key := Polynomial.hom_eval₂ χ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom
      (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j))
    have hx : (aeval y₀ : S.R →ₐ[k] Ω₀).toRingHom (X (Sum.inr j)) = y₀ (.inr j) := aeval_X _ _
    rw [hc, hx] at key
    refine ⟨χ.map g.toRingHom, hχ.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← key]
    exact h0
  have hfd : FiniteDimensional (adjoin k (Set.range fun i => y₀ (.inl i)))
      (adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j))) :=
    finiteDimensional_adjoin hint
  have hAdjoinEq : adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
      (Set.range fun j => y₀ (.inr j)) = ⊤ := by
    rw [eq_top_iff]
    have hle : S.kerFixedField y₀ ≤ (adjoin (adjoin k (Set.range fun i => y₀ (.inl i)))
        (Set.range fun j => y₀ (.inr j))).restrictScalars k := by
      rw [kerFixedField, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rcases j with i | j
      · exact IntermediateField.algebraMap_mem _
          (⟨y₀ (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range fun i => y₀ (.inl i)))
      · rw [SetLike.mem_coe, mem_restrictScalars]; exact subset_adjoin _ _ ⟨j, rfl⟩
    intro x _
    have hx : x ∈ S.kerFixedField y₀ := by rw [htop]; trivial
    exact hle hx
  have hpos := Module.finrank_pos (R := adjoin k (Set.range fun i => y₀ (.inl i)))
    (M := adjoin (adjoin k (Set.range fun i => y₀ (.inl i))) (Set.range fun j => y₀ (.inr j)))
  rw [hAdjoinEq, IntermediateField.finrank_top', ← relfinrank_top_right, ← htop] at hpos
  calc S.d ^ S.n ≤ (adjoin k (Set.range fun i => y₀ (.inl i))).relfinrank (S.kerFixedField y₀) * S.d ^ S.n :=
        Nat.le_mul_of_pos_left _ hpos
    _ < p := hT

theorem shiftChain_on_bound (hS : S.ShiftChainCondition) {y : S.ι → Ω} (h : S.On2 y) (i : S.ι) :
    IsSeparable (S.kerFixedField (S.map_mem2 y)) (y i) := by
  obtain ⟨hint, hIndexWeightEq⟩ := S.coord_isIntegral_base h i
  have hirr := minpoly.irreducible hint
  have hpos := minpoly.natDegree_pos hint
  have hDegNeZero : (((minpoly (S.kerFixedField (S.map_mem2 y)) (y i)).natDegree : ℕ) : S.kerFixedField (S.map_mem2 y)) ≠ 0 := by
    intro h0
    have hdvd := (ringChar.spec (S.kerFixedField (S.map_mem2 y)) _).1 h0
    have hcp : CharP (S.kerFixedField (S.map_mem2 y)) (ringChar (S.kerFixedField (S.map_mem2 y))) := ringChar.charP _
    rcases CharP.char_is_prime_or_zero (S.kerFixedField (S.map_mem2 y)) (ringChar (S.kerFixedField (S.map_mem2 y))) with hp | hp
    · have hpk : ((ringChar (S.kerFixedField (S.map_mem2 y)) : ℕ) : k) = 0 := by
        apply (algebraMap k (S.kerFixedField (S.map_mem2 y))).injective
        rw [map_natCast, map_zero]; exact ringChar.Nat.cast_ringChar
      have h3 := S.charP_degree_case hS _ hp hpk
      have h4 := Nat.le_of_dvd hpos hdvd
      omega
    · rw [hp, zero_dvd_iff] at hdvd; omega
  unfold IsSeparable
  rw [Polynomial.separable_iff_derivative_ne_zero hirr]
  intro hd
  have h5 := congrArg (fun q => q.coeff ((minpoly (S.kerFixedField (S.map_mem2 y)) (y i)).natDegree - 1)) hd
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h5
  rw [← Nat.cast_succ, Nat.sub_add_cancel hpos, (minpoly.monic hint).coeff_natDegree, one_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hpos] at h5
  exact hDegNeZero h5

omit [IsAlgClosed k] in
theorem intermediateField_tower_alg {K : Type} [Field K] [Algebra K Ω] (A : IntermediateField k Ω)
    (hA : ∀ a ∈ A, IsSeparable K a) {x : Ω} (hx : IsSeparable A x) : IsSeparable K x := by
  let φ : A →+* separableClosure K Ω := (algebraMap A Ω).codRestrict (separableClosure K Ω)
    (fun a => mem_separableClosure_iff.2 (hA a a.2))
  have h0 : Polynomial.aeval x ((minpoly A x).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap (separableClosure K Ω) Ω).comp φ = algebraMap A Ω :=
      RingHom.ext fun _ => rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  have hE : IsSeparable (separableClosure K Ω) x :=
    (Polynomial.Separable.map hx (f := φ)).of_dvd (minpoly.dvd _ x h0)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K hE

include hS
theorem coord_isSeparable_iterate {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) (i) : IsSeparable (S.kerFixedField (S.map_mem2^[l] y)) (y i) ∧
    (minpoly (S.kerFixedField (S.map_mem2 y)) (y i)).natDegree ≤ S.d ^ S.n := by
  refine ⟨?_, (S.coord_isIntegral_base h i).2⟩
  induction l generalizing y i with
  | zero =>
    show IsSeparable (S.kerFixedField y) (y i)
    exact isSeparable_algebraMap (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : S.kerFixedField y)
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine intermediateField_tower_alg (S.kerFixedField (S.map_mem2 y)) (fun a ha => ?_) (S.shiftChain_on_bound hS h i)
    have hle : S.kerFixedField (S.map_mem2 y) ≤
        (separableClosure (S.kerFixedField (S.map_mem2^[l] (S.map_mem2 y))) Ω).restrictScalars k := by
      rw [kerFixedField, adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2 (ih h.map_mem2 j)
    exact mem_separableClosure_iff.1 (hle ha)
omit [IsAlgClosed k] hS in
theorem iterate_comp_algHom2 {Ω' : Type} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (y : S.ι → Ω) (l : ℕ) :
    S.map_mem2^[l] (φ ∘ y) = φ ∘ S.map_mem2^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval y φ).symm (S.F i)

omit [IsAlgClosed k] hS in
theorem adjoinRange_iterate_le (y : S.ι → Ω) (l : ℕ) : S.kerFixedField (S.map_mem2^[l] y) ≤ S.kerFixedField y := by
  induction l generalizing y with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (S.map_mem2 y)).trans ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm : S.map_mem2 y i ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨S.F i, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hm

theorem ncard_separable_orbit_eq_finrank [IsAlgClosed Ω] {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) :
    {y' | defectIdeal k y' = defectIdeal k y ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y}.ncard = (S.kerFixedField (S.map_mem2^[l] y)).relfinrank (S.kerFixedField y) := by
  classical
  have hK := S.adjoinRange_iterate_le y l
  set K := S.kerFixedField (S.map_mem2^[l] y) with hKEq
  have hsep : ∀ i, IsSeparable K (y i) := fun i => (S.coord_isSeparable_iterate hS h l i).1
  have key := BoundContext.D.ncard_separable_orbit_eq_finrank (k := K) (Ω := Ω) y hsep
  have hSetEq14 : {y' | defectIdeal k y' = defectIdeal k y ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y} =
      {y' | ∃ τ : Ω ≃ₐ[K] Ω, y' = τ ∘ y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real h1.symm
      have e : (⇑(τ : Ω →ₐ[k] Ω) ∘ y) = y' := hτ
      have h3 := S.iterate_comp_algHom2 (τ : Ω →ₐ[k] Ω) y l
      rw [e, h2] at h3
      have hz : ∀ i, τ (S.map_mem2^[l] y i) = S.map_mem2^[l] y i := fun i => (congrFun h3 i).symm
      let M : IntermediateField k Ω :=
        (AlgHom.equalizer (τ : Ω →ₐ[k] Ω) (AlgHom.id k Ω)).toIntermediateField
          (fun x hx => by
            have hx' : τ x = x := hx
            show τ x⁻¹ = x⁻¹
            rw [map_inv₀, hx'])
      have hKM : K ≤ M := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hz i
      refine ⟨{ τ with commutes' := fun c => hKM c.2 }, ?_⟩
      rw [← hτ]
      rfl
    · rintro ⟨τ, rfl⟩
      let tauAlg : Ω →ₐ[k] Ω := ((τ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω)
      have ev : ∀ P : S.R, aeval (⇑tauAlg ∘ y) P = tauAlg (aeval y P) := fun P =>
        DFunLike.congr_fun (MvPolynomial.comp_aeval y tauAlg).symm P
      refine ⟨?_, ?_⟩
      · ext P
        change aeval (⇑tauAlg ∘ y) P = 0 ↔ aeval y P = 0
        rw [ev]
        exact map_eq_zero_iff tauAlg (RingHom.injective (tauAlg : Ω →+* Ω))
      · change S.map_mem2^[l] (⇑tauAlg ∘ y) = S.map_mem2^[l] y
        rw [S.iterate_comp_algHom2 tauAlg y l]
        funext i
        exact τ.commutes ⟨S.map_mem2^[l] y i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  rw [hSetEq14, key, IntermediateField.relfinrank_eq_finrank_of_le hK,
    ← IntermediateField.extendScalars_adjoin (S := Set.range y) hK]
  rfl
theorem d_pow_char_ne (p : ℕ) (hp : p.Prime) (h0 : (p : k) = 0) : S.d ^ S.n < p := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.exists_restricted_action
  have ht := hS p hp h0 Ω' y hy
  set A := adjoin k (Set.range fun i => y (.inl i)) with hA
  have hle : A ≤ S.kerFixedField y :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact subset_adjoin _ _ ⟨_, rfl⟩)
  have heq : extendScalars hle = adjoin A (Set.range fun j => y (.inr j)) := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, adjoin_adjoin_left, PolarizedDynamicalSystem.kerFixedField]
    congr 1
    ext x
    simp [Sum.exists]
  have hint : ∀ x ∈ Set.range (fun j => y (.inr j)), IsIntegral A x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨χ, hχ, hmem⟩ := S.integral j
    rw [← hy] at hmem
    let φ : MvPolynomial (Fin S.n) k →+* A :=
      (aeval fun i => (⟨y (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
    refine ⟨χ.map φ, hχ.map φ, ?_⟩
    have h1 : (aeval y : S.R →ₐ[k] Ω').toRingHom
        (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 :=
      RingHom.mem_ker.1 hmem
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.eval₂_map]
    convert h1 using 2
    · apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ]
      · intro i
        simp [φ]
    · simp
  have : FiniteDimensional A (extendScalars hle) := by
    rw [heq]
    exact finiteDimensional_adjoin hint
  have hpos : 0 < A.relfinrank (S.kerFixedField y) := by
    rw [relfinrank_eq_finrank_of_le hle]
    exact Module.finrank_pos
  calc S.d ^ S.n ≤ A.relfinrank (S.kerFixedField y) * S.d ^ S.n := Nat.le_mul_of_pos_left _ hpos
    _ < p := ht

theorem intermediateField_restrict {K : IntermediateField k Ω} (E : IntermediateField k Ω)
    (G : IntermediateField K Ω) (hle : ∀ a ∈ E, a ∈ G) {x : Ω} (hx : IsIntegral E x) :
    (minpoly G x).natDegree ≤ (minpoly E x).natDegree := by
  let f : E →+* G :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm := minpoly.monic hx
  have hf : (algebraMap G Ω).comp f = algebraMap E Ω := RingHom.ext fun _ => rfl
  have hq : Polynomial.aeval x ((minpoly E x).map f) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf]
    exact minpoly.aeval E x
  have hIntegral : IsIntegral G x := ⟨_, hm.map f, hq⟩
  calc (minpoly G x).natDegree ≤ ((minpoly E x).map f).natDegree :=
        Polynomial.Monic.natDegree_le_of_dvd (minpoly.monic hIntegral) (hm.map f).ne_zero
          (minpoly.dvd G x hq)
    _ = (minpoly E x).natDegree := hm.natDegree_map f

theorem iterate_algHom_comm (σ : Ω →ₐ[k] Ω) (y : S.ι → Ω) (j : ℕ) :
    S.map_mem2^[j] (fun a => σ (y a)) = fun a => σ (S.map_mem2^[j] y a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext a
    show aeval (fun b => σ (S.map_mem2^[j] y b)) (S.F a) = σ (aeval (S.map_mem2^[j] y) (S.F a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem exists_iterate_conj [IsAlgClosed Ω] (j : ℕ) {z w : S.ι → Ω} (hw : S.On2 w)
    (hwz : S.map_mem2^[j] w = z) (i : S.ι) {x : Ω}
    (hx : Polynomial.aeval x (minpoly (S.kerFixedField z) (w i)) = 0) :
    ∃ w', S.On2 w' ∧ S.map_mem2^[j] w' = z ∧ w' i = x := by
  have hsep := (S.coord_isSeparable_iterate hS hw j i).1
  rw [hwz] at hsep
  have hint := hsep.isIntegral
  have hBelowFind : minpoly (S.kerFixedField z) x = minpoly (S.kerFixedField z) (w i) :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)).symm
  have key : ∀ (a : Ω) (P : MvPolynomial Unit (S.kerFixedField z)), aeval (fun _ => a) P =
      Polynomial.aeval a (aeval (fun _ => (Polynomial.X : Polynomial (S.kerFixedField z))) P) := by
    intro a P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hidl : defectIdeal (S.kerFixedField z) (fun _ : Unit => w i) = defectIdeal (S.kerFixedField z) (fun _ : Unit => x) := by
    ext P
    simp only [defectIdeal, RingHom.mem_ker]
    rw [key, key, ← minpoly.dvd_iff, ← minpoly.dvd_iff, hBelowFind]
  obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real hidl
  let σ : Ω →ₐ[k] Ω := τ.toAlgHom.restrictScalars k
  refine ⟨fun a => σ (w a), ?_, ?_, congrFun hτ ()⟩
  · intro P hP
    have h1 : aeval w P = 0 := RingHom.mem_ker.1 (hw hP)
    show aeval (fun a => σ (w a)) P = 0
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, h1, map_zero]
  · rw [S.iterate_algHom_comm hS σ w j, hwz]
    funext a
    exact τ.commutes ⟨z a, subset_adjoin _ _ ⟨a, rfl⟩⟩

theorem exists_field_iterate [IsAlgClosed Ω] {z : S.ι → Ω} (j : ℕ) :
    ∃ G : IntermediateField (S.kerFixedField z) Ω, FiniteDimensional (S.kerFixedField z) G ∧
      IsGalois (S.kerFixedField z) G ∧ ((Module.finrank (S.kerFixedField z) G : ℕ) : S.kerFixedField z) ≠ 0 ∧
        ∀ w, S.On2 w → S.map_mem2^[j] w = z → ∀ i, w i ∈ G := by
  induction j with
  | zero =>
    refine ⟨⊥, inferInstance, inferInstance, by simp, ?_⟩
    intro w _ hwz i
    have hNePrime : w = z := hwz
    exact IntermediateField.mem_bot.2
      ⟨⟨w i, by rw [hNePrime]; exact subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  | succ j ih =>
    obtain ⟨G, hfin, hContains8, hIndexWeightEq, hmem⟩ := ih
    have := hfin
    have := hContains8
    have hT := S.finite_iterate_fiber2 (j + 1) z
    set s : Set Ω := ⋃ w ∈ {y | S.On2 y ∧ S.map_mem2^[j + 1] y = z}, Set.range w with hs
    have hFinite2 : s.Finite := hT.biUnion fun w _ => Set.finite_range w
    have hMemS2 : ∀ x, x ∈ s ↔ ∃ w, (S.On2 w ∧ S.map_mem2^[j + 1] w = z) ∧ ∃ i, w i = x := by
      intro x
      simp [hs]
    have hsep : ∀ x ∈ s, IsSeparable (S.kerFixedField z) x := by
      intro x hx
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (hMemS2 x).1 hx
      have := (S.coord_isSeparable_iterate hS hw (j + 1) i).1
      rwa [hwz] at this
    set P : Polynomial (S.kerFixedField z) := ∏ x ∈ hFinite2.toFinset, minpoly (S.kerFixedField z) x with hPEq
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
      minpoly.ne_zero (hsep x (hFinite2.mem_toFinset.1 hx)).isIntegral
    set H := adjoin (S.kerFixedField z) (P.rootSet Ω) with hH
    have : Polynomial.IsSplittingField (S.kerFixedField z) H P :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : FiniteDimensional (S.kerFixedField z) H := Polynomial.IsSplittingField.finiteDimensional H P
    have hAnnihilated : ∀ y ∈ P.rootSet Ω, ∃ x ∈ s, Polynomial.aeval y (minpoly (S.kerFixedField z) x) = 0 := by
      intro y hy
      rw [Polynomial.mem_rootSet, hPEq, map_prod] at hy
      obtain ⟨x, hx, h⟩ := Finset.prod_eq_zero_iff.1 hy.2
      exact ⟨x, hFinite2.mem_toFinset.1 hx, h⟩
    have : Algebra.IsSeparable (S.kerFixedField z) H :=
      (isSeparable_adjoin_iff_isSeparable (S.kerFixedField z) _).2 fun y hy => by
        obtain ⟨x, hx, hyx⟩ := hAnnihilated y hy
        have hi := (hsep x hx).isIntegral
        have : minpoly (S.kerFixedField z) y = minpoly (S.kerFixedField z) x :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hyx (minpoly.monic hi)).symm
        unfold IsSeparable
        rw [this]
        exact hsep x hx
    have : Normal (S.kerFixedField z) H := Normal.of_isSplittingField P
    have : IsGalois (S.kerFixedField z) H := ⟨⟩
    have hCharCond : ∀ p : ℕ, p.Prime → (p : S.kerFixedField z) = 0 → ∀ x ∈ P.rootSet Ω,
        (minpoly G x).natDegree < p := by
      intro p hp hp0 y hy
      have hpk : (p : k) = 0 := by
        apply (algebraMap k (S.kerFixedField z)).injective
        rw [map_natCast, hp0, map_zero]
      obtain ⟨x, hx, hyx⟩ := hAnnihilated y hy
      obtain ⟨w, ⟨hw, hwz⟩, i, rfl⟩ := (hMemS2 x).1 hx
      obtain ⟨w', hw', hNePrime, rfl⟩ := S.exists_iterate_conj hS (j + 1) hw hwz i hyx
      have happ : S.On2 (S.map_mem2 w') := hw'.map_mem2
      have hE : ∀ a ∈ S.kerFixedField (S.map_mem2 w'), a ∈ G := by
        intro a ha
        refine (adjoin_le_iff.2 ?_ : S.kerFixedField (S.map_mem2 w') ≤ G.restrictScalars k) ha
        rintro _ ⟨b, rfl⟩
        exact hmem _ happ (by rw [← Function.iterate_succ_apply]; exact hNePrime) b
      have hs1 := S.coord_isSeparable_iterate hS hw' 1 i
      have hint : IsIntegral (S.kerFixedField (S.map_mem2 w')) (w' i) := hs1.1.isIntegral
      calc (minpoly G (w' i)).natDegree
          ≤ (minpoly (S.kerFixedField (S.map_mem2 w')) (w' i)).natDegree := S.intermediateField_restrict hS _ G hE hint
        _ ≤ S.d ^ S.n := hs1.2
        _ < p := S.d_pow_char_ne hS p hp hpk
    refine ⟨G ⊔ H, inferInstance, inferInstance,
      BoundContext.D.finrank_cast_ne_zero_of_small_degrees G (G ⊔ H) (P.rootSet Ω) rfl hIndexWeightEq hCharCond, ?_⟩
    intro w hw hwz i
    apply (le_sup_right : H ≤ G ⊔ H)
    apply subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hP0, ?_⟩
    rw [hPEq, map_prod]
    exact Finset.prod_eq_zero (hFinite2.mem_toFinset.2 ((hMemS2 _).2 ⟨w, ⟨hw, hwz⟩, i, rfl⟩))
      (minpoly.aeval _ _)


theorem twoVarietyResultProof [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.On2 z) : ∃ (M : IntermediateField k Ω) (h : S.kerFixedField z ≤ M),
    IsGalois (S.kerFixedField z) (extendScalars h) ∧ (((S.kerFixedField z).relfinrank M : ℕ) : k) ≠ 0 ∧
      ∀ w, S.On2 w → S.map_mem2^[l] w = z → S.kerFixedField w ≤ M := by
  obtain ⟨G, hfin, hContains8, hIndexWeightEq, hmem⟩ := S.exists_field_iterate hS (z := z) l
  have h : S.kerFixedField z ≤ G.restrictScalars k := fun a ha => G.algebraMap_mem ⟨a, ha⟩
  have he : extendScalars h = G :=
    restrictScalars_injective k (extendScalars_restrictScalars h)
  refine ⟨G.restrictScalars k, h, by rw [he]; exact hContains8, ?_, ?_⟩
  · rw [relfinrank_eq_finrank_of_le h, he]
    intro h0
    apply hIndexWeightEq
    rw [← map_natCast (algebraMap k (S.kerFixedField z)), h0, map_zero]
  · intro w hw hwz
    exact adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem w hw hwz i)
theorem field_map_le_field (y : S.ι → Ω) : S.kerFixedField (S.map_mem2 y) ≤ S.kerFixedField y := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  have hm : aeval y (S.F i) ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨S.F i, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ hm
theorem on_iterate_of_on (l : ℕ) {y : S.ι → Ω} (h : S.On2 y) :
    S.On2 (S.map_mem2^[l] y) ∧ (S.GeneralPosition2 (S.map_mem2^[l] y) ↔ S.GeneralPosition2 y) := by
  induction l generalizing y with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih h.map_mem2
    exact ⟨h1, h2.trans (S.generalPosition_map h)⟩
theorem adjoin_iterate_eq_of_gp (l : ℕ) {y : S.ι → Ω} (h : S.GeneralPosition2 y) :
    S.kerFixedField (S.map_mem2^[l] y) ≤ S.kerFixedField y ∧
      (S.kerFixedField (S.map_mem2^[l] y)).relfinrank (S.kerFixedField y) = S.d ^ (l * S.n) := by
  induction l generalizing y with
  | zero => simp [IntermediateField.relfinrank_self]
  | succ l ih =>
    have hon : S.On2 y := le_of_eq (show defectIdeal k y = S.I from h).symm
    have hg : S.GeneralPosition2 (S.map_mem2 y) := (S.generalPosition_map hon).mpr h
    obtain ⟨h1, h2⟩ := ih hg
    have h3 := S.field_map_le_field hS y
    rw [Function.iterate_succ_apply]
    refine ⟨h1.trans h3, ?_⟩
    rw [← IntermediateField.relfinrank_mul_relfinrank h1 h3, h2, S.adjoin_map_finiteDimensional h]
    ring
theorem exists_gp_iterate_preimage [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.On2 z) :
    ∃ y, S.On2 y ∧ S.map_mem2^[l] y = z := by
  induction l generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ l ih =>
    obtain ⟨w, hw, rfl⟩ := S.jet_block_map_eq_top hz
    obtain ⟨y, hy, rfl⟩ := ih hw
    exact ⟨y, hy, Function.iterate_succ_apply' _ _ _⟩
theorem iterate_preimage_count [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition2 z) :
    {y | S.On2 y ∧ S.map_mem2^[l] y = z}.ncard = S.d ^ (l * S.n) := by
  obtain ⟨y, hy, rfl⟩ := S.exists_gp_iterate_preimage hS l (le_of_eq (show defectIdeal k z = S.I from hz).symm)
  have hg : S.GeneralPosition2 y := (S.on_iterate_of_on hS l hy).2.mp hz
  have hSetEq14 : {y' | S.On2 y' ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y} =
      {y' | defectIdeal k y' = defectIdeal k y ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y} := by
    ext y'
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hz' : S.GeneralPosition2 (S.map_mem2^[l] y') := by rw [h2]; exact hz
      have hg' : S.GeneralPosition2 y' := (S.on_iterate_of_on hS l h1).2.mp hz'
      exact (show defectIdeal k y' = S.I from hg').trans (show defectIdeal k y = S.I from hg).symm
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eq (h1.trans (show defectIdeal k y = S.I from hg)).symm, h2⟩
  rw [hSetEq14, S.ncard_separable_orbit_eq_finrank hS hy l, (S.adjoin_iterate_eq_of_gp hS l hg).2]
omit hS in
theorem valuationSubring_mem_or_inv {K : Type} [Field K] (O : ValuationSubring K) (a : K) :
    O.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
    simp only [ha, false_or]
    rw [← O.valuation_le_one_iff a⁻¹, not_le, O.valuation.one_lt_val_iff ha', inv_inv]
omit hS in
theorem valuationSubring_comap {K L : Type} [Field K] [Field L] (f : K →+* L) {O₁ : ValuationSubring K}
    {O₂ : ValuationSubring L} (hO : O₂.comap f = O₁) (a : K) :
    O₂.valuation (f a) < 1 ↔ O₁.valuation a < 1 := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  rw [valuationSubring_mem_or_inv, valuationSubring_mem_or_inv, ← map_inv₀, hm, map_eq_zero_iff f f.injective]
omit hS in
theorem embedding_aeval_comp {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) (P : S.R) : aeval (f ∘ y) P = f (aeval y P) := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
omit hS in
theorem embedding_on {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (y : S.ι → Ω₁) : defectIdeal k (f ∘ y) = defectIdeal k y := by
  ext P
  simp only [defectIdeal, RingHom.mem_ker]
  rw [S.embedding_aeval_comp f y P]
  exact map_eq_zero_iff f f.toRingHom.injective
omit hS in
theorem embedding_generalPosition {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) (l : ℕ) (y : S.ι → Ω₁) : S.map_mem2^[l] (f ∘ y) = f ∘ S.map_mem2^[l] y := by
  have h1 : ∀ y : S.ι → Ω₁, S.map_mem2 (f ∘ y) = f ∘ S.map_mem2 y := fun y => by
    funext i; exact S.embedding_aeval_comp f y (S.F i)
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
omit hS in
theorem embedding_degree {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂]
    (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂}
    (hO : O₂.comap f.toRingHom = O₁) {y : S.ι → Ω₁} {D : Ideal S.R} (h : IsValuationCenter O₁ y D) :
    IsValuationCenter O₂ (f ∘ y) D := by
  have hm : ∀ b, f b ∈ O₂ ↔ b ∈ O₁ := fun b => by rw [← hO]; rfl
  refine ⟨fun c => ?_, fun i => (hm _).2 (h.2.1 i), fun P => ?_⟩
  · rw [← f.commutes]; exact (hm _).2 (h.1 c)
  · rw [h.2.2 P, S.embedding_aeval_comp f y P]
    exact (valuationSubring_comap f.toRingHom hO _).symm
omit hS in
theorem gp_iterate (l : ℕ) {y : S.ι → Ω} (hy : S.GeneralPosition2 y) : S.GeneralPosition2 (S.map_mem2^[l] y) := by
  induction l generalizing y with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((S.generalPosition_map hy.ge).2 hy)
theorem embedding_ncard_nearby_iterate_preimage_eq {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] [Field Ω₂]
    [Algebra k Ω₂] [IsAlgClosed Ω₂] (f : Ω₁ →ₐ[k] Ω₂) {O₁ : ValuationSubring Ω₁}
    {O₂ : ValuationSubring Ω₂} (hO : O₂.comap f.toRingHom = O₁) (l : ℕ) {y : S.ι → Ω₁}
    (hy : S.GeneralPosition2 y) : (S.localIterateFiber O₂ l (f ∘ y)).ncard = (S.localIterateFiber O₁ l y).ncard := by
  have hinj : Function.Injective fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂) :=
    fun a b hab => funext fun i => f.toRingHom.injective (congrFun hab i)
  have hz : S.GeneralPosition2 (S.map_mem2^[l] y) := S.gp_iterate l hy
  have hz' : S.GeneralPosition2 (f ∘ S.map_mem2^[l] y) := (S.embedding_on f _).trans hz
  have c₁ := S.iterate_preimage_count hS l hz
  have c₂ := S.iterate_preimage_count hS l hz'
  have hsub : (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) ''
      {y' | S.On2 y' ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y} ⊆
        {y' | S.On2 y' ∧ S.map_mem2^[l] y' = f ∘ S.map_mem2^[l] y} := by
    rintro _ ⟨y', ⟨h1, h2⟩, rfl⟩
    exact ⟨by unfold On2; rw [S.embedding_on]; exact h1, by rw [S.embedding_generalPosition, h2]⟩
  have hFinitePreimage := S.finite_iterate_fiber2 l (f ∘ S.map_mem2^[l] y)
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [Set.ncard_image_of_injective _ hinj, c₁, c₂]) hFinitePreimage
  have hCardEq22 : S.localIterateFiber O₂ l (f ∘ y) =
      (fun y' : S.ι → Ω₁ => (f ∘ y' : S.ι → Ω₂)) '' S.localIterateFiber O₁ l y := by
    ext w
    constructor
    · rintro ⟨hOn2, hIter, hRest⟩
      have : w ∈ {y' | S.On2 y' ∧ S.map_mem2^[l] y' = f ∘ S.map_mem2^[l] y} :=
        ⟨hOn2, by rw [hIter, S.embedding_generalPosition]⟩
      rw [← heq] at this
      obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := this
      refine ⟨y', ⟨h1, h2, fun i => ?_⟩, rfl⟩
      have := hRest i
      simp only [Function.comp_apply] at this
      rw [← map_sub] at this
      exact (valuationSubring_comap f.toRingHom hO _).1 this
    · rintro ⟨y', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by unfold On2; rw [S.embedding_on]; exact h1,
        by rw [S.embedding_generalPosition, S.embedding_generalPosition, h2], fun i => ?_⟩
      simp only [Function.comp_apply]
      rw [← map_sub]
      exact (valuationSubring_comap f.toRingHom hO _).2 (h3 i)
  rw [hCardEq22, Set.ncard_image_of_injective _ hinj]
omit hS in
theorem subalgebra_embedding {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (P : S.R) : aeval w P ∈ T := by
  induction P using MvPolynomial.induction_on
  next c => simp
  next p q hp hq => simpa using T.add_mem hp hq
  next p i hp => simpa using T.mul_mem hp (hw i)
omit hS in
theorem subalgebra_embedding_unique {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (T : Subalgebra k Ω₁) (l : ℕ)
    (w : S.ι → Ω₁) (hw : ∀ i, w i ∈ T) (i : S.ι) : S.map_mem2^[l] w i ∈ T := by
  induction l generalizing w with
  | zero => exact hw i
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ fun j => S.subalgebra_embedding T w hw (S.F j)
omit hS in
theorem valuationSubring_map {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] (O : ValuationSubring Ω₁)
    (hO : Over k O) (l : ℕ) {w : S.ι → Ω₁} (hw : S.On2 w) (h : ∀ i, S.map_mem2^[l] w i ∈ O) (i : S.ι) :
    w i ∈ O := by
  let T : Subalgebra k Ω₁ := { O.toSubring with algebraMap_mem' := hO }
  induction l generalizing w i with
  | zero => exact h i
  | succ l ih =>
    have h1 : ∀ j, S.map_mem2 w j ∈ O := fun j =>
      ih (w := S.map_mem2 w) (i := j) hw.map_mem2 (by simpa [Function.iterate_succ_apply] using h)
    refine (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ _).1 (S.coord_isIntegral_on hw i) O fun a ha => ?_
    have hle : Algebra.adjoin k (Set.range (S.map_mem2 w)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact hle ha
theorem ncard_nearby_iterate_preimage_le_of_same_center {Ω₁ : Type} [Field Ω₁] [Algebra k Ω₁] [IsAlgClosed Ω₁] (l : ℕ)
    {y : S.ι → Ω₁} (hy : S.GeneralPosition2 y) {D : Ideal S.R} {O O' : ValuationSubring Ω₁} (hO : IsValuationCenter O y D)
    (hOver11 : IsValuationCenter O' y D) : (S.localIterateFiber O' l y).ncard ≤ (S.localIterateFiber O l y).ncard := by
  classical
  let aevalRange : Subalgebra k Ω₁ := (aeval y : S.R →ₐ[k] Ω₁).range
  let R : Subring Ω₁ := aevalRange.toSubring
  have hyR : ∀ i, y i ∈ aevalRange := fun i => ⟨X i, by simp⟩
  have : IsIntegrallyClosed R := by
    have := S.normal
    have e : (S.R ⧸ S.I) ≃+* (aeval y : S.R →ₐ[k] Ω₁).toRingHom.range :=
      (Ideal.quotEquivOfEq (show S.I = RingHom.ker (aeval y : S.R →ₐ[k] Ω₁) from hy.symm)).trans
        (RingHom.quotientKerEquivRange _)
    have := IsIntegrallyClosed.of_equiv e
    exact this
  have hMemV : ∀ (V : ValuationSubring Ω₁), IsValuationCenter V y D → ∀ b ∈ aevalRange, b ∈ V := by
    intro V hV b hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
    exact S.subalgebra_embedding ({ V.toSubring with algebraMap_mem' := hV.1 } : Subalgebra k Ω₁)
      y hV.2.1 P
  let A := integralClosure R Ω₁
  have hAMemV : ∀ (V : ValuationSubring Ω₁), IsValuationCenter V y D → ∀ a : A, (a : Ω₁) ∈ V := by
    intro V hV a
    exact (BoundContext.D.is_integral_iff_mem_all_valuation_rings aevalRange a).1 a.2 V (hMemV V hV)
  obtain ⟨K, _, _, ρ, -, -, hRhoEq2, hKSpec⟩ := BoundContext.D.exists_residue_field_map O hO.1
  have := hKSpec ‹_›
  obtain ⟨K', _, _, ρ', -, -, hRhoOther, -⟩ := BoundContext.D.exists_residue_field_map O' hOver11.1
  let ι : A →+* O :=
    { toFun := fun a => ⟨a, hAMemV O hO a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι' : A →+* O' :=
    { toFun := fun a => ⟨a, hAMemV O' hOver11 a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ξ : A →+* K := ρ.comp ι
  let compositeMap : A →+* K' := ρ'.comp ι'
  have hξ : ∀ a b : A, ξ a = ξ b ↔ O.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact hRhoEq2 (ι (a - b))
  have hCombinedEqIff : ∀ a b : A, compositeMap a = compositeMap b ↔ O'.valuation ((a : Ω₁) - b) < 1 := by
    intro a b
    rw [← sub_eq_zero, ← map_sub]
    exact hRhoOther (ι' (a - b))
  have hKerLe7 : ∀ r : R, ξ (algebraMap R A r) = 0 ↔ compositeMap (algebraMap R A r) = 0 := by
    intro r
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 r.2
    have e1 := hRhoEq2 (ι (algebraMap R A r))
    have e2 := hRhoOther (ι' (algebraMap R A r))
    have c1 := (hO.2.2 P).symm
    have c2 := (hOver11.2.2 P)
    rw [hP] at c1 c2
    exact e1.trans (c1.trans (c2.trans e2.symm))
  let Q' : Ideal A := RingHom.ker compositeMap
  have hQ' : Q'.IsPrime := RingHom.ker_isPrime compositeMap
  let p : Ideal R := Q'.comap (algebraMap R A)
  let compMap2 : R →+* K := ξ.comp (algebraMap R A)
  have hp : ∀ r, r ∈ p ↔ compMap2 r = 0 := fun r => by
    show compositeMap (algebraMap R A r) = 0 ↔ _
    exact (hKerLe7 r).symm
  let quotLift : (R ⧸ p) →+* K := Ideal.Quotient.lift p compMap2 fun r hr => (hp r).1 hr
  let : Algebra (R ⧸ p) K := quotLift.toAlgebra
  have : FaithfulSMul (R ⧸ p) K := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero quotLift).2 fun c hc => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp r).2 hc)
  have : FaithfulSMul (R ⧸ p) (A ⧸ Q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.quotient
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (A ⧸ Q') := Ideal.Quotient.isDomain Q'
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ Q') := FaithfulSMul.to_isTorsionFree (R ⧸ p) (A ⧸ Q')
  have : Module.IsTorsionFree (R ⧸ p) K := FaithfulSMul.to_isTorsionFree (R ⧸ p) K
  have : Algebra.IsAlgebraic (R ⧸ p) (A ⧸ Q') := Algebra.IsIntegral.isAlgebraic
  let θ := IsAlgClosed.lift (M := K) (R := R ⧸ p) (S := A ⧸ Q')
  let quotHom : A →+* K := θ.toRingHom.comp (Ideal.Quotient.mk Q')
  have h'' : ∀ r : R, ξ (algebraMap R A r) = quotHom (algebraMap R A r) := by
    intro r
    have := θ.commutes (Ideal.Quotient.mk p r)
    exact this.symm
  have heq : ∀ a b : A, compositeMap a = compositeMap b → quotHom a = quotHom b := by
    intro a b hab
    show θ (Ideal.Quotient.mk Q' a) = θ (Ideal.Quotient.mk Q' b)
    congr 1
    refine Ideal.Quotient.eq.2 ?_
    show compositeMap (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨τ, hτ⟩ := BoundContext.D.integralClosure_maps_conjugate R ξ quotHom h''
  let tauAlg : Ω₁ →ₐ[k] Ω₁ := { τ.toRingHom with
    commutes' := fun c => τ.commutes (⟨algebraMap k Ω₁ c, aevalRange.algebraMap_mem c⟩ : R) }
  have hFixes6 : ∀ x ∈ aevalRange, τ x = x := fun x hx => τ.commutes (⟨x, hx⟩ : R)
  have hyA : ∀ i, y i ∈ A := fun i => A.algebraMap_mem (⟨y i, hyR i⟩ : R)
  have hint : ∀ y' : S.ι → Ω₁, S.On2 y' → S.map_mem2^[l] y' = S.map_mem2^[l] y → ∀ i, y' i ∈ A := by
    intro y' hy' h i
    refine (BoundContext.D.is_integral_iff_mem_all_valuation_rings aevalRange (y' i)).2 fun V hV => ?_
    refine S.valuationSubring_map V (fun c => hV _ (aevalRange.algebraMap_mem c)) l hy' (fun j => ?_) i
    rw [h]
    exact hV _ (S.subalgebra_embedding_unique aevalRange l y hyR j)
  have hfin : (S.localIterateFiber O l y).Finite :=
    (S.finite_iterate_fiber2 l (S.map_mem2^[l] y)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  refine Set.ncard_le_ncard_of_injOn (fun y' => tauAlg ∘ y') ?_ ?_ hfin
  · intro y' hy'
    obtain ⟨hOn, hap, hWitness⟩ := hy'
    have hA := hint y' hOn hap
    refine ⟨?_, ?_, ?_⟩
    · show S.I ≤ defectIdeal k (tauAlg ∘ y')
      rw [S.embedding_on tauAlg y']
      exact hOn
    · show S.map_mem2^[l] (tauAlg ∘ y') = S.map_mem2^[l] y
      rw [S.embedding_generalPosition tauAlg l y', hap]
      funext i
      exact hFixes6 _ (S.subalgebra_embedding_unique aevalRange l y hyR i)
    · intro i
      let a : A := ⟨y' i, hA i⟩
      let elemA : A := ⟨y i, hyA i⟩
      let elemTauA : A := ⟨τ (y' i), (hA i).map τ.toAlgHom⟩
      have e1 : compositeMap a = compositeMap elemA := (hCombinedEqIff a elemA).2 (hWitness i)
      have e2 : quotHom a = quotHom elemA := heq a elemA e1
      have hMulLe63 : quotHom a = ξ elemTauA := hτ a elemTauA rfl
      have hEvalEq58 : quotHom elemA = ξ elemA := hτ elemA elemA (hFixes6 _ (hyR i)).symm
      exact (hξ elemTauA elemA).1 (hMulLe63.symm.trans (e2.trans hEvalEq58))
  · intro a _ b _ hab
    funext i
    exact τ.injective (congrFun hab i)
omit hS in
theorem transfer_between_fields (Ω₁ Ω₂ : Type) [Field Ω₁] [Algebra k Ω₁] [Field Ω₂] [Algebra k Ω₂] :
    ∃ (commonClosure : Type) (_ : Field commonClosure) (_ : Algebra k commonClosure) (_ : IsAlgClosed commonClosure) (_ : Ω₁ →ₐ[k] commonClosure),
      Nonempty (Ω₂ →ₐ[k] commonClosure) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct k Ω₁ Ω₂)
  let _ : Field (TensorProduct k Ω₁ Ω₂ ⧸ M) := Ideal.Quotient.field M
  let q : TensorProduct k Ω₁ Ω₂ →ₐ[k] TensorProduct k Ω₁ Ω₂ ⧸ M := Ideal.Quotient.mkₐ k M
  let j := (IsScalarTower.toAlgHom k (TensorProduct k Ω₁ Ω₂ ⧸ M)
    (AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M))).comp q
  exact ⟨AlgebraicClosure (TensorProduct k Ω₁ Ω₂ ⧸ M), inferInstance, inferInstance, inferInstance,
    j.comp Algebra.TensorProduct.includeLeft, ⟨j.comp Algebra.TensorProduct.includeRight⟩⟩
omit hS in
theorem ringHom_valuation {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (f : Ω₁ →+* Ω₂)
    (O : ValuationSubring Ω₁) : ∃ O₂ : ValuationSubring Ω₂, O₂.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, le_antisymm ?_ fun a ha => hA ⟨a, ha⟩⟩
  intro a ha
  rw [ValuationSubring.mem_comap] at ha
  by_contra hna
  have ha0 : a ≠ 0 := fun e => hna (e ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hna
  have hu : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨a⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (b := ⟨f a, ha⟩) ?_
    apply Subtype.ext
    simp [ha0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
  have hb' : a⁻¹ * (b : Ω₁) = 1 := congrArg Subtype.val hb
  rw [inv_mul_eq_one₀ ha0] at hb'
  exact hna (hb' ▸ b.2)
omit hS in
theorem exists_point_divisor {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra k Ω₁) (_ : IsAlgClosed Ω₁) (y : S.ι → Ω₁)
      (O : ValuationSubring Ω₁), S.GeneralPosition2 y ∧ IsValuationCenter O y D := by
  obtain ⟨K, _, _, hK, z, hz⟩ := BoundContext.D.trivialAbelianVariety (k := k) S.prime
  obtain ⟨O, hO⟩ := BoundContext.D.center2 z h (hz ▸ h')
  exact ⟨K, _, _, hK, z, O, hz, hO⟩
theorem iterate_divisor_transfer (l : ℕ) {D : Ideal S.R} {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁]
    [IsAlgClosed Ω₁] [Field Ω₂] [Algebra k Ω₂] [IsAlgClosed Ω₂] {y₁ : S.ι → Ω₁} {y₂ : S.ι → Ω₂}
    {O₁ : ValuationSubring Ω₁} {O₂ : ValuationSubring Ω₂} (h₁ : S.GeneralPosition2 y₁) (h₂ : S.GeneralPosition2 y₂)
    (c₁ : IsValuationCenter O₁ y₁ D) (c₂ : IsValuationCenter O₂ y₂ D) :
    (S.localIterateFiber O₁ l y₁).ncard = (S.localIterateFiber O₂ l y₂).ncard := by
  obtain ⟨commonClosure, _, _, _, f₁, ⟨f₂⟩⟩ := transfer_between_fields (k := k) Ω₁ Ω₂
  obtain ⟨P₁, hP₁⟩ := ringHom_valuation f₁.toRingHom O₁
  obtain ⟨P₂, hP₂⟩ := ringHom_valuation f₂.toRingHom O₂
  have g₁ : S.GeneralPosition2 (f₁ ∘ y₁) := (S.embedding_on f₁ y₁).trans h₁
  have g₂ : S.GeneralPosition2 (f₂ ∘ y₂) := (S.embedding_on f₂ y₂).trans h₂
  obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real (g₁.trans g₂.symm)
  have e₁ := S.embedding_ncard_nearby_iterate_preimage_eq hS f₁ hP₁ l h₁
  have e₂ := S.embedding_ncard_nearby_iterate_preimage_eq hS f₂ hP₂ l h₂
  have hc : (P₁.comap τ.symm.toAlgHom.toRingHom).comap τ.toAlgHom.toRingHom = P₁ := by
    ext a; simp [ValuationSubring.mem_comap]
  have e₃ := S.embedding_ncard_nearby_iterate_preimage_eq hS τ.toAlgHom hc l g₁
  have d₁ := S.embedding_degree τ.toAlgHom hc (S.embedding_degree f₁ hP₁ c₁)
  have d₂ := S.embedding_degree f₂ hP₂ c₂
  have hτ' : (τ.toAlgHom : commonClosure → commonClosure) ∘ (f₁ ∘ y₁) = f₂ ∘ y₂ := hτ
  rw [hτ'] at e₃ d₁
  rw [← e₁, ← e₂, ← e₃]
  exact le_antisymm (S.ncard_nearby_iterate_preimage_le_of_same_center hS l g₂ d₂ d₁) (S.ncard_nearby_iterate_preimage_le_of_same_center hS l g₂ d₁ d₂)
theorem exists_unique_bounded_local_degree (l : ℕ) {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l D e ∧ ∀ e', S.Loc l D e' → e' = e := by
  obtain ⟨Ω₀, _, _, _, y₀, hY0Spec, hg₀, hc₀⟩ := S.exists_point_divisor h h'
  have hfin : (S.localIterateFiber hY0Spec l y₀).Finite :=
    (S.finite_iterate_fiber2 l (S.map_mem2^[l] y₀)).subset fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩
  have hmem : y₀ ∈ S.localIterateFiber hY0Spec l y₀ := ⟨hg₀.ge, rfl, fun i => by simp⟩
  refine ⟨(S.localIterateFiber hY0Spec l y₀).ncard, (Set.ncard_pos hfin).2 ⟨_, hmem⟩, ?_, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (fun y' hy' => by exact ⟨hy'.1, hy'.2.1⟩) (S.finite_iterate_fiber2 l _)).trans
      (S.fiber_card_le_degree2 l _)
  · intro Ω _ _ _ y O hy hO
    exact S.iterate_divisor_transfer hS l hy hg₀ hO hc₀
  · intro e' hOneLeE4
    exact (hOneLeE4 Ω₀ y₀ hY0Spec hg₀ hc₀).symm
omit hS in
theorem subring_prod_mem {T : Type} (B : Subring Ω) (s : Finset T) (f : T → Ω) (h : ∀ y ∈ s, f y ∈ B) (n : ℕ) :
    (∏ y ∈ s, (Polynomial.X - Polynomial.C (f y))).coeff n ∈ B := by
  have : ∏ y ∈ s, (Polynomial.X - Polynomial.C (f y)) ∈ Polynomial.lifts B.subtype := prod_mem fun y hy =>
    (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨f y, h y hy⟩, by simp⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 this
  rw [← hq, Polynomial.coeff_map]; exact (q.coeff n).2

theorem gp_iterate_preimage_card [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.GeneralPosition2 z) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧
    χ.natDegree = S.d ^ (l * S.n) ∧ χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
      ∏ y ∈ (S.finite_iterate_fiber2 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ y ∈ (S.finite_iterate_fiber2 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) := ⟨_, rfl⟩
  have hT : ∀ {y}, y ∈ (S.finite_iterate_fiber2 l z).toFinset ↔ S.On2 y ∧ S.map_mem2^[l] y = z := (S.finite_iterate_fiber2 l z).mem_toFinset
  have hst : ∀ (τ : Ω ≃ₐ[S.kerFixedField z] Ω), ∀ y ∈ (S.finite_iterate_fiber2 l z).toFinset, τ ∘ y ∈ (S.finite_iterate_fiber2 l z).toFinset :=
    fun τ y hy => hT.2 ⟨(hT.1 hy).1.trans (exists_common_evaluation_bases.defect_ideal_le_comp (τ.restrictScalars k).toAlgHom y).ge,
      (exists_common_evaluation_bases.iterate_map_comp_alg_hom S (τ.restrictScalars k).toAlgHom y l).trans (by
        rw [(hT.1 hy).2]; exact funext fun i => τ.commutes (exists_common_evaluation_bases.dropUnit k z i))⟩
  have hfix : ∀ (τ : Ω ≃ₐ[S.kerFixedField z] Ω) n, τ (p.coeff n) = p.coeff n := fun τ n => by
    have : p.map (τ : Ω →+* Ω) = p := by
      rw [hp, Polynomial.map_prod]
      refine Finset.prod_bij (fun y _ => τ ∘ y) (hst τ) (fun a _ b _ h => τ.injective.comp_left h)
        (fun b hb => ⟨τ.symm ∘ b, hst τ.symm b hb, funext fun i => τ.apply_symm_apply _⟩) fun a _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun c => Polynomial.X - Polynomial.C c) (exists_common_evaluation_bases.aeval_comp_alg_hom (τ.restrictScalars k).toAlgHom a θ).symm
    exact (Polynomial.coeff_map (τ : Ω →+* Ω) n).symm.trans (congrArg (·.coeff n) this)
  have hF : ∀ n, p.coeff n ∈ S.kerFixedField z := fun n => by
    have hs : p.coeff n ∈ separableClosure (S.kerFixedField z) Ω := by
      rw [hp]
      refine subring_prod_mem (separableClosure (S.kerFixedField z) Ω).toSubring _ _ (fun y hy => ?_) n
      have : aeval y θ ∈ Algebra.adjoin k (Set.range y) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨θ, rfl⟩
      refine Algebra.adjoin_le (S := ((separableClosure (S.kerFixedField z) Ω).restrictScalars k).toSubalgebra) ?_ this
      rintro _ ⟨i, rfl⟩
      have := (S.coord_isSeparable_iterate hS (hT.1 hy).1 l i).1
      rwa [(hT.1 hy).2] at this
    have h1 := D.ncard_separable_orbit_eq_finrank (k := S.kerFixedField z) (fun _ : Unit => p.coeff n) fun _ => hs
    replace h1 := h1.symm.trans (Set.ncard_eq_one.2 ⟨fun _ => p.coeff n, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, rfl⟩, by
      rintro _ ⟨τ, rfl⟩; exact funext fun _ => hfix τ n⟩⟩)
    have h2 : p.coeff n ∈ adjoin (S.kerFixedField z) (Set.range fun _ : Unit => p.coeff n) := subset_adjoin _ _ ⟨(), rfl⟩
    rw [finrank_eq_one_iff.1 h1] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact hc ▸ c.2
  have hl : p ∈ Polynomial.lifts (aeval z : S.R →ₐ[k] Ω).toRingHom := (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := exists_common_evaluation_bases.exists_aeval_eq_of_is_integral2 (y := exists_common_evaluation_bases.dropUnit k z) (a := ⟨p.coeff n, hF n⟩)
      (by rw [exists_common_evaluation_bases.vanishing_ideal_to_adjoin, hz]; exact S.normal) (exists_common_evaluation_bases.adjoin_range_drop_unit_eq_top z) ((D.is_integral_iff_mem_all_valuation_rings _ _).2 fun O' hOver11 => by
        obtain ⟨O, rfl, -⟩ := exists_valuation_extension_sup_coeff O' (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
        have o : Over k O := fun c => hOver11 _ (Subalgebra.algebraMap_mem _ c)
        change p.coeff n ∈ O.toSubring
        rw [hp]
        exact subring_prod_mem _ _ _ (fun y hy => exists_common_evaluation_bases.aeval_mem o (S.maxVal_iterate_pow l (hT.1 hy).1 O o (by
          rw [(hT.1 hy).2]; exact fun i => hOver11 _ (Algebra.subset_adjoin ⟨i, rfl⟩))) θ) n)
    exact ⟨P, (exists_common_evaluation_bases.aeval_comp_alg_hom (adjoin k (Set.range z)).val (exists_common_evaluation_bases.dropUnit k z) P).trans (congrArg Subtype.val hP)⟩
  obtain ⟨χ, h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (hp ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨χ, h3, ?_, h1.trans hp⟩
  rw [h2, hp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ← S.iterate_preimage_count hS l hz,
    Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 l z)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem exists_monic_annihilator2 (l : ℕ) (θ : S.R) : ∃ χ : Polynomial S.R, χ.Monic ∧ χ.natDegree = S.d ^ (l * S.n) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω) (e : (S.ι → Ω) → ℕ), S.On2 z →
      (∀ y, S.On2 y → S.map_mem2^[l] y = z → S.Loc l (defectIdeal k y) (e y)) → χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.finite_iterate_fiber2 l z).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
  classical
  obtain ⟨L, _, _, _, z₀, hz₀⟩ := D.trivialAbelianVariety S.prime
  obtain ⟨χ, h1, h2, h3⟩ := S.gp_iterate_preimage_card hS l hz₀ θ
  refine ⟨χ, h1, h2, fun Ω _ _ _ z e hz he => ?_⟩
  have hT : ∀ {y}, y ∈ (S.finite_iterate_fiber2 l z₀).toFinset ↔ S.On2 y ∧ S.map_mem2^[l] y = z₀ := (S.finite_iterate_fiber2 l z₀).mem_toFinset
  have hT' : ∀ {y}, y ∈ (S.finite_iterate_fiber2 l z).toFinset ↔ S.On2 y ∧ S.map_mem2^[l] y = z := (S.finite_iterate_fiber2 l z).mem_toFinset
  let f := (aeval z₀ : S.R →ₐ[k] L).toRingHom
  let ξ : f.range →+* Ω := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨(aeval z : S.R →ₐ[k] Ω).toRingHom, fun P hP => hz (hz₀.le (congrArg Subtype.val hP))⟩
  have hξ : ∀ P, ξ (f.rangeRestrict P) = aeval z P := fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P
  obtain ⟨O, hle, ρ, r1, r2⟩ := exists_valuationSubring_extending_hom f.range ξ
  have o : Over k O := fun c => hle ⟨C c, aeval_C _ c⟩
  have hρ : ∀ c, ρ ⟨_, o c⟩ = algebraMap k Ω c := fun c => by
    have := (r1 (f.rangeRestrict (C c))).trans (hξ _)
    rw [aeval_C] at this
    rw [← this]; congr 1; exact Subtype.ext (aeval_C _ c).symm
  have hZ0MemO : ∀ i, z₀ i ∈ O := fun i => hle ⟨X i, aeval_X _ i⟩
  let r : L → Ω := fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0
  have hr : ∀ {a} (h : a ∈ O), r a = ρ ⟨a, h⟩ := fun h => dif_pos h
  have homogeneousEvaluation : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → ∀ P : S.R, aeval (r ∘ y) P = r (aeval y P) := fun {y} hy P => by
    rw [hr (exists_common_evaluation_bases.aeval_mem o hy P), valuation_coords_over_field O o ρ hρ y hy P _ _ rfl]
    congr 2; exact funext fun i => hr (hy i)
  have hReduceZ0 : r ∘ z₀ = z := funext fun i => by
    have := (r1 (f.rangeRestrict (X i))).trans (hξ _)
    rw [aeval_X] at this
    rw [← this, Function.comp, hr (hZ0MemO i)]; congr 1; exact Subtype.ext (aeval_X _ i).symm
  have hO : ∀ {y}, y ∈ (S.finite_iterate_fiber2 l z₀).toFinset → ∀ i, y i ∈ O := fun hy =>
    S.maxVal_iterate_pow l (hT.1 hy).1 O o ((hT.1 hy).2.symm ▸ hZ0MemO)
  have hc : ∀ {y : S.ι → L}, (∀ i, y i ∈ O) → IsValuationCenter O y (defectIdeal k (r ∘ y)) := fun hy => ⟨o, hy, fun P => by
    change aeval _ P = 0 ↔ _
    rw [homogeneousEvaluation hy, hr (exists_common_evaluation_bases.aeval_mem o hy P), r2]⟩
  obtain ⟨G, hG⟩ := exists_common_evaluation_bases.exists_iterate_polys S l
  have hm : ∀ y ∈ (S.finite_iterate_fiber2 l z₀).toFinset, r ∘ y ∈ (S.finite_iterate_fiber2 l z).toFinset := fun y hy => hT'.2
    ⟨fun P hP => ((hc (hO hy)).2.2 P).2 (by rw [show aeval y P = 0 from (hT.1 hy).1 hP, map_zero]; exact zero_lt_one), by
      rw [← hG, ← hReduceZ0, ← (hT.1 hy).2, ← hG]; exact funext fun i => homogeneousEvaluation (hO hy) _⟩
  have hDecompEq4 : ∀ (θ : S.R) (χ : Polynomial S.R), χ.map f =
      ∏ y ∈ (S.finite_iterate_fiber2 l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval y θ)) →
      χ.map (aeval z : S.R →ₐ[k] Ω).toRingHom =
        ∏ y ∈ (S.finite_iterate_fiber2 l z₀).toFinset, (Polynomial.X - Polynomial.C (aeval (r ∘ y) θ)) := fun θ χ h => by
    let g : S.R →+* O := f.codRestrict O fun P => exists_common_evaluation_bases.aeval_mem o hZ0MemO P
    have e1 : χ.map g = ∏ y ∈ (S.finite_iterate_fiber2 l z₀).toFinset.attach,
        (Polynomial.X - Polynomial.C (⟨aeval y.1 θ, exists_common_evaluation_bases.aeval_mem o (hO y.2) θ⟩ : O)) := by
      apply Polynomial.map_injective O.subtype O.subtype_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      refine h.trans ((Finset.prod_attach _ _).symm.trans (Finset.prod_congr rfl fun y _ => ?_))
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have e2 : (aeval z : S.R →ₐ[k] Ω).toRingHom = ρ.comp g :=
      RingHom.ext fun P => ((r1 (f.rangeRestrict P)).trans (hξ P)).symm
    rw [e2, ← Polynomial.map_map, e1, Polynomial.map_prod, ← Finset.prod_attach (S.finite_iterate_fiber2 l z₀).toFinset]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, homogeneousEvaluation (hO y.2), hr]
  have hsur : ∀ w ∈ (S.finite_iterate_fiber2 l z).toFinset, ∃ y ∈ (S.finite_iterate_fiber2 l z₀).toFinset, r ∘ y = w := fun w hw => by
    obtain ⟨c, hc⟩ := D.exists_inj_on_linear_combination (k := k) _ (S.finite_iterate_fiber2 l z)
    obtain ⟨ψ, -, -, hψ⟩ := S.gp_iterate_preimage_card hS l hz₀ (∑ i, c i • X i)
    obtain ⟨y₁, a1, a2⟩ := S.exists_preimage_iterate l (y := z₀) hz₀.ge
    have key : ∀ (K : Type) [Field K] [Algebra k K] (y : S.ι → K), aeval y (ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom
        (∑ i, c i • X i)) = (ψ.map (aeval (S.map_mem2^[l] y) : S.R →ₐ[k] K).toRingHom).eval (aeval y (∑ i, c i • X i : S.R)) := by
      intro K _ _ y
      refine (Polynomial.hom_eval₂ ψ _ (aeval y : S.R →ₐ[k] K).toRingHom _).trans ?_
      rw [Polynomial.eval_map, ← hG]
      congr 1
      exact RingHom.ext fun P => comp_aeval_apply G (aeval y) P
    have b1 : ψ.eval₂ (aeval G : S.R →ₐ[k] S.R).toRingHom (∑ i, c i • X i) ∈ S.I :=
      ((S.generalPosition_iterate_iff l a1).1 (a2.symm ▸ hz₀)).le ((key L y₁).trans (by
        rw [a2, hψ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hT.2 ⟨a1, a2⟩) (by
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])))
    have b2 := (key Ω w).symm.trans ((hT'.1 hw).1 b1)
    rw [(hT'.1 hw).2, hDecompEq4 _ ψ hψ, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at b2
    obtain ⟨y, hy, hEval⟩ := b2
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hEval
    simp only [map_sum, map_smul, aeval_X] at hEval
    exact ⟨y, hy, hc (hT'.1 (hm y hy)) (hT'.1 hw) hEval.symm⟩
  rw [hDecompEq4 θ χ h3, ← Finset.prod_fiberwise_of_maps_to hm]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [Finset.prod_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.prod_const]
  congr 1
  obtain ⟨y, hy, rfl⟩ := hsur w hw
  rw [← he _ (hT'.1 hw).1 (hT'.1 hw).2 L y O ((S.generalPosition_iterate_iff l (hT.1 hy).1).1 ((hT.1 hy).2.symm ▸ hz₀)) (hc (hO hy)),
    ← Set.ncard_coe_finset]
  congr 1
  ext y'
  rw [Finset.mem_coe, Finset.mem_filter, localIterateFiber, Set.mem_setOf_eq, (hT.1 hy).2, ← and_assoc, ← hT]
  refine and_congr_right fun hy' => funext_iff.trans (forall_congr' fun i => ?_)
  rw [Function.comp, Function.comp, hr (hO hy' i), hr (hO hy i), ← sub_eq_zero, ← map_sub, r2]; rfl

omit hS in
theorem finset_sum_lemma {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K) (e : T → ℕ)
    (b : K) : (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b =
      ∑ a ∈ s, if f a = b then e a else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul, ih, Finset.sum_insert ha]
    · congr 1
      split_ifs with h
      · subst h; exact Polynomial.rootMultiplicity_X_sub_C_pow _ _
      · apply Polynomial.rootMultiplicity_eq_zero
        rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact fun h' => h (sub_eq_zero.mp (pow_eq_zero_iff'.mp h').1).symm
    · exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))

omit hS in
theorem finset_prod_lemma {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (Λ : ℕ) (hf : Set.InjOn f s) (he : ∀ a ∈ s, e a ≤ Λ) (b : K) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b ≤ Λ := by
  rw [finset_sum_lemma]
  by_cases hb : ∃ a ∈ s, f a = b
  · obtain ⟨a, ha, hab⟩ := hb
    rw [Finset.sum_eq_single a]
    · rw [if_pos hab]; exact he a ha
    · intro c hc hca
      rw [if_neg]
      intro hcb
      exact hca (hf hc ha (hcb.trans hab.symm))
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro a ha; rw [if_neg]; exact fun h => hb ⟨a, ha, h⟩

omit hS in
theorem finset_max_lemma {T K : Type} [Field K] [DecidableEq K] (s : Finset T) (f : T → K)
    (e : T → ℕ) (he : ∀ a ∈ s, 0 < e a) (b : K) (t : Set T)
    (ht : ∀ a ∈ t, a ∈ s ∧ f a = b) :
    t.ncard ≤ (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a)) ^ e a).rootMultiplicity b := by
  classical
  rw [finset_sum_lemma, ← Finset.sum_filter]
  calc t.ncard ≤ (s.filter fun a => f a = b).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun a ha => by simpa using ht a ha) (Finset.finite_toSet _)
    _ = ∑ a ∈ s.filter (fun a => f a = b), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha => he a (Finset.mem_filter.mp ha).1

omit hS in
theorem defectIdeal_eq {T L : Type} [Field L] [Algebra k L] (y : T → L) : (defectIdeal k y).IsPrime :=
  RingHom.ker_isPrime _

omit hS in
theorem defectIdeal_iterate_eq (l : ℕ) (y : S.ι → Ω) :
    defectIdeal k (S.map_mem2^[l] y) = S.push^[l] (defectIdeal k y) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' S.map_mem2, Function.iterate_succ_apply' S.push, S.defectIdeal_map_eq_push, ih]

omit hS in
theorem iterate_on (l : ℕ) {y : S.ι → Ω} (h : S.On2 y) : S.On2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [Function.iterate_succ_apply' S.map_mem2]; exact ih.map_mem2

omit hS in
theorem mem_push_iterate_iff (l : ℕ) (P : Ideal S.R) (ρ : S.R) :
    ρ ∈ S.push^[l] P ↔ (⇑(bind₁ S.F))^[l] ρ ∈ P := by
  induction l generalizing P with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply S.push, ih, Function.iterate_succ_apply' (⇑(bind₁ S.F))]
    exact Iff.rfl

omit hS in
theorem aeval_bind_iterate_eq (l : ℕ) (y : S.ι → Ω) (ρ : S.R) :
    aeval y ((⇑(bind₁ S.F))^[l] ρ) = aeval (S.map_mem2^[l] y) ρ := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply' (⇑(bind₁ S.F)), aeval_bind₁]
    exact ih (S.map_mem2 y)

omit hS in
theorem algHom_iterate_map_comp {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L) (l : ℕ)
    (y : S.ι → Ω) : S.map_mem2^[l] (φ ∘ y) = φ ∘ S.map_mem2^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    have h1 : S.map_mem2 (φ ∘ y) = φ ∘ S.map_mem2 y := by
      funext i
      exact (MvPolynomial.comp_aeval_apply y φ (S.F i)).symm
    rw [Function.iterate_succ_apply, h1, ih]
    rfl

omit hS in
theorem algHom_adjoin_map {L : Type} [Field L] [Algebra k L] (φ : Ω →ₐ[k] L)
    (y : S.ι → Ω) :
    defectIdeal k (φ ∘ y) = defectIdeal k y := by
  ext P
  show aeval (fun i => φ (y i)) P = 0 ↔ aeval y P = 0
  rw [← MvPolynomial.comp_aeval_apply]
  exact map_eq_zero_iff φ (RingHom.injective φ.toRingHom)

omit hS in
theorem valuation_family_map {T L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : T → L) (hy : ∀ i, y i ∈ O) (Q : MvPolynomial T k) :
    aeval y Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (hy i)

omit hS in
theorem valuationSubring_algHom {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (s : Set L) (hs : s ⊆ O) : ∀ a ∈ Algebra.adjoin k s, a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap r => exact hO r
  | add _ _ _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul _ _ _ _ hx hy => exact O.mul_mem _ _ hx hy

omit hS in
theorem valuation_compare_ext {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L)
    (hA : Over k A) (j : ℕ) (w : S.ι → L) (hw : S.On2 w) (h : ∀ i, S.map_mem2^[j] w i ∈ A)
    (i : S.ι) : w i ∈ A := by
  induction j generalizing w i with
  | zero => exact h i
  | succ j ih =>
    have h1 : ∀ i, S.map_mem2 w i ∈ A := fun i => ih (S.map_mem2 w) hw.map_mem2 h i
    exact (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ (w i)).mp (S.coord_isIntegral_on hw i) A
      (valuationSubring_algHom A hA _ (by rintro _ ⟨i, rfl⟩; exact h1 i))

omit hS in
theorem valuation_mem_ext {L : Type} [Field L] [Algebra k L] (A : ValuationSubring L) (hA : Over k A)
    (c : S.ι → k) (w u : S.ι → L) (h : ∀ i, A.valuation (w i - u i) < 1) :
    A.valuation (∑ i, c i • w i - ∑ i, c i • u i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [← smul_sub, Algebra.smul_def, Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (A.valuation_le_one ⟨_, hA (c i)⟩)) (h i)

omit hS in
theorem valuation_restrict {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ A : ValuationSubring L, (∀ x ∈ O, algebraMap K L x ∈ A) ∧
      ∀ x ∈ O, O.valuation x < 1 → A.valuation (algebraMap K L x) < 1 := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp O.subtype)
  refine ⟨A, fun x hx => hA ⟨x, hx⟩, fun x hx hWitness => ?_⟩
  have h1 : ¬ IsUnit (⟨x, hx⟩ : O) := by
    rw [O.valuation_eq_one_iff]; exact ne_of_lt hWitness
  rcases A.valuation_lt_one_or_eq_one ⟨algebraMap K L x, hA ⟨x, hx⟩⟩ with h3 | h3
  · exact h3
  · exact absurd (hloc.map_nonunit _ ((A.valuation_eq_one_iff _).mpr h3)) h1

theorem loc_iterate_bound {l Λ : ℕ} {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) (hΛ : ∀ D' e, D'.IsPrime → S.I ≤ D' →
    S.push^[l] D' = D → S.Loc l D' e → e ≤ Λ) : ∃ ρ ∉ D, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
      (O : ValuationSubring Ω) (P), S.On2 y → IsValuationCenter O y P → ρ ∉ S.push^[l] P → (S.localIterateFiber O l y).ncard ≤ Λ := by
  classical
  obtain ⟨K, _, _, _, z, hz⟩ := BoundContext.D.trivialAbelianVariety h
  have hfin := S.finite_iterate_fiber2 l z
  obtain ⟨c, hc⟩ := BoundContext.D.exists_inj_on_linear_combination (k := k) _ hfin
  obtain ⟨θ, hTheta⟩ : ∃ θ : S.R, ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L),
      aeval w θ = ∑ i, c i • w i :=
    ⟨∑ i, MvPolynomial.C (c i) * X i, fun L _ _ w => by simp [Algebra.smul_def]⟩
  obtain ⟨χ, hChiMonic, -, hχ⟩ := S.exists_monic_annihilator2 hS l θ
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (w : S.ι → L), S.On2 w →
      ∃ e, S.Loc l (defectIdeal k w) e ∧ 0 < e := by
    intro L _ _ w hw
    obtain ⟨e, he, -, hl, -⟩ := S.exists_unique_bounded_local_degree hS l (defectIdeal_eq w) hw
    exact ⟨e, hl, he⟩
  let E : (S.ι → K) → ℕ := fun w => if hw : S.On2 w then Classical.choose (hE K w hw) else 0
  have hLocal : ∀ w, S.On2 w → S.map_mem2^[l] w = z → S.Loc l (defectIdeal k w) (E w) := by
    intro w hw _
    simp only [E, dif_pos hw]
    exact (Classical.choose_spec (hE K w hw)).1
  have hOnZ : S.On2 z := by show S.I ≤ defectIdeal k z; rw [hz]; exact h'
  have hChiInst := hχ K z E hOnZ hLocal
  obtain ⟨ρ, hρ, hRhoBound⟩ := BoundContext.D.exists_open_rootMultiplicity_bound (aeval z : S.R →ₐ[k] K).toRingHom χ hChiMonic Λ (by
    intro a
    rw [hChiInst]
    refine finset_prod_lemma _ _ _ Λ ?_ ?_ a
    · intro w hw w' hw' heq
      have hw1 := (S.finite_iterate_fiber2 l z).mem_toFinset.mp hw
      have hMem123 := (S.finite_iterate_fiber2 l z).mem_toFinset.mp hw'
      apply hc hw1 hMem123
      have e1 := hTheta K w
      have e2 := hTheta K w'
      simp only at heq ⊢
      rw [← e1, ← e2]
      exact heq
    · intro w hw
      have hw := (S.finite_iterate_fiber2 l z).mem_toFinset.mp hw
      exact hΛ _ _ (defectIdeal_eq w) hw.1 (by rw [← defectIdeal_iterate_eq, hw.2, hz])
        (hLocal w hw.1 hw.2))
  refine ⟨ρ, fun hmem => hρ ?_, ?_⟩
  · rw [← hz] at hmem
    simpa [defectIdeal] using hmem
  intro Ω' _ _ y O P hy hP hE2
  obtain ⟨A, hAContains, hAv⟩ := valuation_restrict (L := AlgebraicClosure Ω') O
  let ι' : Ω' →ₐ[k] AlgebraicClosure Ω' :=
    IsScalarTower.toAlgHom k Ω' (AlgebraicClosure Ω')
  have hι' : ∀ x, ι' x = algebraMap Ω' (AlgebraicClosure Ω') x := fun x => rfl
  have hOver10 : Over k O := hP.1
  have hMemO15 : ∀ i, y i ∈ O := hP.2.1
  have hOverK : Over k A := fun r => by
    have := hAContains _ (hOver10 r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hyb : S.On2 (ι' ∘ y) := by
    show S.I ≤ defectIdeal k (ι' ∘ y)
    rw [algHom_adjoin_map]
    exact hy
  have hYMem7 : ∀ i, (ι' ∘ y) i ∈ A := fun i => hAContains _ (hMemO15 i)
  have hOnIter : S.On2 (S.map_mem2^[l] (ι' ∘ y)) := iterate_on S l hyb
  have hIterMem3 : ∀ i, S.map_mem2^[l] (ι' ∘ y) i ∈ A := fun i => by
    have := valuation_family_map A hOverK _ hYMem7 ((⇑(bind₁ S.F))^[l] (X i))
    rwa [aeval_bind_iterate_eq, aeval_X] at this
  have hFiberMem3 : ∀ w, S.On2 w → S.map_mem2^[l] w = S.map_mem2^[l] (ι' ∘ y) → ∀ i, w i ∈ A :=
    fun w hw hMem123 i => valuation_compare_ext S A hOverK l w hw (by rw [hMem123]; exact hIterMem3) i
  let E' : (S.ι → AlgebraicClosure Ω') → ℕ := fun w =>
    if hw : S.On2 w then Classical.choose (hE _ w hw) else 0
  have hFiber4 : ∀ w, S.On2 w → S.map_mem2^[l] w = S.map_mem2^[l] (ι' ∘ y) →
      S.Loc l (defectIdeal k w) (E' w) := by
    intro w hw _
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).1
  have hEPos2 : ∀ w, S.On2 w → 0 < E' w := by
    intro w hw
    simp only [E', dif_pos hw]
    exact (Classical.choose_spec (hE _ w hw)).2
  have hChiApply := hχ (AlgebraicClosure Ω') (S.map_mem2^[l] (ι' ∘ y)) E' hOnIter hFiber4
  have hMemAlgebra : ∀ Q : S.R, aeval (S.map_mem2^[l] (ι' ∘ y)) Q ∈ A :=
    valuation_family_map A hOverK _ hIterMem3
  obtain ⟨K2, _, _, red, -, -, hDecompEq4, -⟩ := BoundContext.D.exists_residue_field_map A hOverK
  let ev : S.R →+* A :=
    { toFun := fun Q => ⟨aeval (S.map_mem2^[l] (ι' ∘ y)) Q, hMemAlgebra Q⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let g : (S.ι → AlgebraicClosure Ω') → A := fun w =>
    if hw : aeval w θ ∈ A then ⟨aeval w θ, hw⟩ else 0
  have hg : ∀ w, (∀ i, w i ∈ A) → (g w : AlgebraicClosure Ω') = aeval w θ := by
    intro w hw
    simp only [g, dif_pos (valuation_family_map A hOverK w hw θ)]
  have homogeneousEvaluation : χ.map ev = ∏ w ∈ (S.finite_iterate_fiber2 l (S.map_mem2^[l] (ι' ∘ y))).toFinset,
      (Polynomial.X - Polynomial.C (g w)) ^ (E' w) := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A.subtype.comp ev = (aeval (S.map_mem2^[l] (ι' ∘ y)) : S.R →ₐ[k] _).toRingHom :=
      RingHom.ext fun Q => rfl
    rw [h1, hChiApply]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw' := (S.finite_iterate_fiber2 l _).mem_toFinset.mp hw
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      ValuationSubring.coe_subtype, hg w (hFiberMem3 w hw'.1 hw'.2)]
  have hx : aeval (S.map_mem2^[l] (ι' ∘ y)) ρ = ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) := by
    rw [algHom_iterate_map_comp, aeval_bind_iterate_eq]
    exact (MvPolynomial.comp_aeval_apply (S.map_mem2^[l] y) ι' ρ).symm
  have hRedNe : (red.comp ev) ρ ≠ 0 := by
    intro h0
    have hlt : A.valuation (aeval (S.map_mem2^[l] (ι' ∘ y)) ρ) < 1 := (hDecompEq4 (ev ρ)).mp h0
    rw [hx] at hlt
    have hnot : ¬ O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) < 1 := by
      rw [← hP.2.2]
      exact fun hm => hE2 ((mem_push_iterate_iff S l P ρ).mpr hm)
    have hLocalApp := valuation_family_map O hOver10 y hMemO15 ((⇑(bind₁ S.F))^[l] ρ)
    have hx1 : O.valuation (aeval y ((⇑(bind₁ S.F))^[l] ρ)) = 1 :=
      le_antisymm (O.valuation_le_one ⟨_, hLocalApp⟩) (not_lt.mp hnot)
    have hx0 : aeval y ((⇑(bind₁ S.F))^[l] ρ) ≠ 0 := by
      intro hEvalZero59
      rw [hEvalZero59, Valuation.map_zero] at hx1
      exact zero_ne_one hx1
    have hxi : (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹ ∈ O :=
      O.mem_of_valuation_le_one _ (by rw [map_inv₀, hx1, inv_one])
    have h1 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) ≤ 1 :=
      A.valuation_le_one ⟨_, hAContains _ hxi⟩
    have h2 : A.valuation (ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ)) *
        ι' (aeval y ((⇑(bind₁ S.F))^[l] ρ))⁻¹) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one, Valuation.map_one] at h2
    exact lt_irrefl _ h2
  have hbound := hRhoBound K2 (red.comp ev) hRedNe (red (g (ι' ∘ y)))
  rw [← Polynomial.map_map, homogeneousEvaluation, Polynomial.map_prod] at hbound
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hbound
  refine le_trans ?_ hbound
  have hinj : Function.Injective (fun w : S.ι → Ω' => ι' ∘ w) := fun a b hab =>
    funext fun i => (ι' : Ω' →+* AlgebraicClosure Ω').injective (congrFun hab i)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine finset_max_lemma _ (fun w => red (g w)) E' (fun w hw => hEPos2 w
    ((S.finite_iterate_fiber2 l _).mem_toFinset.mp hw).1) _ _ ?_
  rintro _ ⟨y', ⟨hOnY3, hYOn, hYClose⟩, rfl⟩
  have hOn : S.On2 (ι' ∘ y') := by
    show S.I ≤ defectIdeal k (ι' ∘ y')
    rw [algHom_adjoin_map]
    exact hOnY3
  have happ : S.map_mem2^[l] (ι' ∘ y') = S.map_mem2^[l] (ι' ∘ y) := by
    rw [algHom_iterate_map_comp, algHom_iterate_map_comp, hYOn]
  refine ⟨(S.finite_iterate_fiber2 l _).mem_toFinset.mpr ⟨hOn, happ⟩, ?_⟩
  show red (g (ι' ∘ y')) = red (g (ι' ∘ y))
  rw [← sub_eq_zero, ← map_sub, hDecompEq4]
  have hc1 : ((g (ι' ∘ y') - g (ι' ∘ y) : A) : AlgebraicClosure Ω') =
      aeval (ι' ∘ y') θ - aeval (ι' ∘ y) θ := by
    rw [← hg _ (hFiberMem3 _ hOn happ), ← hg _ hYMem7]
    rfl
  rw [hc1, hTheta, hTheta]
  refine valuation_mem_ext S A hOverK c _ _ fun i => ?_
  have hYClose2 := hYClose i
  have hmi : y' i - y i ∈ O := O.mem_of_valuation_le_one _ (le_of_lt hYClose2)
  have := hAv _ hmi hYClose2
  rwa [map_sub] at this
omit hS [IsAlgClosed k] in
theorem root_valuation_le {K : Type} [Field K] {f : Polynomial K} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree = N) :
    f.resultant (Polynomial.derivative f) N (N - 1) ≠ 0 ↔ f.Separable := by
  have hg : (Polynomial.derivative f).natDegree ≤ N - 1 :=
    hN ▸ Polynomial.natDegree_derivative_le f
  obtain ⟨j, hj⟩ : ∃ j, N - 1 = (Polynomial.derivative f).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' hg).symm⟩
  rw [hj, Polynomial.resultant_add_right_deg _ _ _ _ j le_rfl]
  have h1 : f.coeff N = 1 := hN ▸ hf.coeff_natDegree
  rw [h1, one_pow, one_mul, ← hN, ← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime hf]
  rfl

omit hS [IsAlgClosed k] in
theorem valuation_family_bound {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem exists_generic_fiber_control : ∃ Δ ∉ S.I, (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : S.ι → Ω), S.On2 z →
    aeval z Δ ≠ 0 → {y | S.On2 y ∧ S.map_mem2 y = z}.ncard = S.d ^ S.n) ∧
    (∀ D : Ideal S.R, D.IsPrime → S.I ≤ D → S.IsRamified2 D → Δ ∈ S.push D) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (D) (E : IntermediateField k Ω)
      (v : IndexSet k E), O.comap (algebraMap E Ω) = placeRing v → S.GeneralPosition2 y → IsValuationCenter O y D → Δ ∉ S.push D → S.kerFixedField (S.map_mem2 y) ≤ E → valuesCoveredBy O (E ⊔ S.kerFixedField y : IntermediateField k Ω) E := by
  classical
  obtain ⟨K0, _, _, _, hyPos, hy0⟩ := BoundContext.D.trivialAbelianVariety (k := k) S.prime
  have hOnGen : S.On2 hyPos := hy0.ge
  have hGenPosImage2 : S.GeneralPosition2 (S.map_mem2 hyPos) := (S.generalPosition_map hOnGen).2 hy0
  have hFinPreimage := S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)
  obtain ⟨c, hc⟩ := BoundContext.D.exists_inj_on_linear_combination (k := k) _ hFinPreimage
  set θ : S.R := ∑ i, C (c i) * X i with hThetaDef
  have hθ : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω'),
      aeval y θ = ∑ i, c i • y i := by
    intro Ω' _ _ y
    simp [hThetaDef, Algebra.smul_def]
  obtain ⟨χ, hMonic54, hIndexWeightEq, hLocProduct⟩ := S.exists_monic_annihilator2 hS 1 θ
  have hChiDeg : χ.natDegree = S.d ^ S.n := by simpa using hIndexWeightEq
  have hDegPos : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have hloc : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (_ : S.On2 y),
      ∃ e, 0 < e ∧ S.Loc 1 (defectIdeal k y) e := by
    intro Ω' _ _ y h
    have hp : (defectIdeal k y).IsPrime := RingHom.ker_isPrime _
    obtain ⟨e, he, -, hl, -⟩ := S.exists_unique_bounded_local_degree hS 1 hp h
    exact ⟨e, he, hl⟩
  have hP : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (z : S.ι → Ω'), S.On2 z →
      ∃ e : (S.ι → Ω') → ℕ, (∀ y, S.On2 y → 0 < e y ∧ S.Loc 1 (defectIdeal k y) (e y)) ∧
        χ.map (aeval z).toRingHom = ∏ y ∈ (S.finite_iterate_fiber2 1 z).toFinset,
          (Polynomial.X - Polynomial.C (aeval y θ)) ^ e y := by
    intro Ω' _ _ _ z hz
    refine ⟨fun y => if h : S.On2 y then (hloc Ω' y h).choose else 0, fun y hy => ?_, ?_⟩
    · simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec
    · refine hLocProduct Ω' z _ hz fun y hy _ => ?_
      simp only [hy, ↓reduceDIte]; exact (hloc Ω' y hy).choose_spec.2
  have hsep : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : S.ι → Ω'),
      aeval z (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) ≠ 0 ↔
        (χ.map (aeval z).toRingHom).Separable := by
    intro Ω' _ _ z
    rw [← root_valuation_le (hMonic54.map _) ((hMonic54.natDegree_map _).trans hChiDeg),
      Polynomial.derivative_map, Polynomial.resultant_map_map]
    rfl
  have hinj : ∀ a ∈ (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset,
      ∀ b ∈ (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset, aeval a θ = aeval b θ → a = b := by
    intro a ha b hb hab
    refine hc ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb) ?_
    simpa [hθ] using hab
  have hcard0 : (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset.card = S.d ^ S.n := by
    have := S.iterate_preimage_count hS 1 hGenPosImage2
    rw [Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos))] at this
    simpa using this
  refine ⟨χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1), ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hOnMap : S.On2 (S.map_mem2 hyPos) := hGenPosImage2.ge
    obtain ⟨e, he, hMapEq12⟩ := hP K0 (S.map_mem2 hyPos) hOnMap
    have hOnMem : ∀ y ∈ (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset, S.On2 y :=
      fun y hy => ((Set.Finite.mem_toFinset _).1 hy).1
    have hsum : ∑ y ∈ (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset, e y = S.d ^ S.n := by
      have := congrArg Polynomial.natDegree hMapEq12
      rw [hMonic54.natDegree_map, hChiDeg, Polynomial.natDegree_prod_of_monic _ _
        (fun y _ => (Polynomial.monic_X_sub_C _).pow _)] at this
      rw [Finset.sum_congr rfl fun y _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
      exact this.symm
    have h1 : ∀ y ∈ (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset, e y = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (f := fun _ => 1) (g := e)
        (s := (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset)
        fun y hy => (he y (hOnMem y hy)).1).1
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard0, hsum])
      exact fun y hy => (this y hy).symm
    have hSeparable8 : (χ.map (aeval (S.map_mem2 hyPos)).toRingHom).Separable := by
      rw [hMapEq12, Finset.prod_congr rfl fun y hy => by rw [h1 y hy, pow_one]]
      exact Polynomial.separable_prod_X_sub_C_iff'.2 hinj
    refine (hsep K0 (S.map_mem2 hyPos)).2 hSeparable8 ?_
    exact (RingHom.mem_ker).1 (hOnMap hmem)
  · intro Ω' _ _ _ z hz hΔ
    obtain ⟨e, he, hMapEq12⟩ := hP Ω' z hz
    have hSeparable8 := (hsep Ω' z).1 hΔ
    have hle := S.fiber_card_le_degree2 1 z
    rw [Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 1 z), one_mul] at hle
    show {y | S.On2 y ∧ S.map_mem2^[1] y = z}.ncard = S.d ^ S.n
    rw [Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 1 z)]
    refine le_antisymm hle ?_
    have hFormNe : χ.map (aeval z).toRingHom ≠ 0 := (hMonic54.map _).ne_zero
    have hroots : (χ.map (aeval z).toRingHom).roots.toFinset ⊆
        (S.finite_iterate_fiber2 1 z).toFinset.image fun y => aeval y θ := by
      intro a ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hFormNe, Polynomial.IsRoot, hMapEq12,
        Polynomial.eval_prod, Finset.prod_eq_zero_iff] at ha
      obtain ⟨y, hy, hy0⟩ := ha
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
      exact Finset.mem_image.2 ⟨y, hy, (sub_eq_zero.1 (pow_eq_zero_iff'.1 hy0).1).symm⟩
    calc S.d ^ S.n = (χ.map (aeval z).toRingHom).roots.card := by
          rw [IsAlgClosed.card_roots_eq_natDegree, hMonic54.natDegree_map, hChiDeg]
      _ = (χ.map (aeval z).toRingHom).roots.toFinset.card :=
          (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSeparable8)).symm
      _ ≤ _ := Finset.card_le_card hroots
      _ ≤ _ := Finset.card_image_le
  · intro D hD hID hIntegral77
    by_contra hnot
    simp only [PolarizedDynamicalSystem.IsRamified2] at hIntegral77
    apply hIntegral77
    obtain ⟨K1, _, _, _, w, hw⟩ := BoundContext.D.trivialAbelianVariety (k := k) hD
    have hOnW : S.On2 w := by show S.I ≤ defectIdeal k w; rw [hw]; exact hID
    have hOnMap : S.On2 (S.map_mem2 w) := hOnW.map_mem2
    obtain ⟨e, he, hMapEq12⟩ := hP K1 (S.map_mem2 w) hOnMap
    have hResultant : aeval (S.map_mem2 w) (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n)
        (S.d ^ S.n - 1)) ≠ 0 := by
      intro h0
      apply hnot
      show _ ∈ Ideal.comap _ D
      rw [Ideal.mem_comap, ← hw]
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, MvPolynomial.aeval_bind₁]
      exact h0
    have hSeparable8 := (hsep K1 (S.map_mem2 w)).1 hResultant
    have hWMem5 : w ∈ (S.finite_iterate_fiber2 1 (S.map_mem2 w)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨hOnW, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (aeval w θ)) ^ e w ∣
        χ.map (aeval (S.map_mem2 w)).toRingHom := by
      rw [hMapEq12]; exact Finset.dvd_prod_of_mem _ hWMem5
    have hle : e w ≤ 1 := ((Polynomial.le_rootMultiplicity_iff (hMonic54.map _).ne_zero).2 hdvd).trans
      (Polynomial.rootMultiplicity_le_one_of_separable hSeparable8 _)
    have h1 : e w = 1 := le_antisymm hle (he w hOnW).1
    have := (he w hOnW).2
    rwa [h1, hw] at this
  · intro Ω' _ _ y O D E v hWitness hy hD3 hΔ hE
    let G : S.ι ⊕ Unit → S.R := Sum.elim S.F fun _ => θ
    have hAevalMem2 : ∀ P : S.R, aeval hyPos P ∈ S.kerFixedField hyPos := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have hFixedLe : S.kerFixedField (S.map_mem2 hyPos) ≤ S.kerFixedField hyPos := by
      rw [PolarizedDynamicalSystem.kerFixedField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact hAevalMem2 (S.F j)
    have hrank : Module.finrank (S.kerFixedField (S.map_mem2 hyPos)) (IntermediateField.extendScalars hFixedLe) =
        S.d ^ S.n := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le hFixedLe]; exact S.adjoin_map_finiteDimensional hy0
    have : FiniteDimensional (S.kerFixedField (S.map_mem2 hyPos)) (IntermediateField.extendScalars hFixedLe) :=
      Module.finite_of_finrank_pos (hrank ▸ hDegPos)
    have hEvalMem6 : aeval hyPos θ ∈ IntermediateField.extendScalars hFixedLe :=
      (IntermediateField.mem_extendScalars hFixedLe).2 (hAevalMem2 θ)
    have hint : IsIntegral (S.kerFixedField (S.map_mem2 hyPos)) (aeval hyPos θ) :=
      IntermediateField.isIntegral_iff.1
        (IsIntegral.of_finite (S.kerFixedField (S.map_mem2 hyPos)) (⟨_, hEvalMem6⟩ : IntermediateField.extendScalars hFixedLe))
    have hroots : (S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset.image (fun y => aeval y θ) ⊆
        ((minpoly (S.kerFixedField (S.map_mem2 hyPos)) (aeval hyPos θ)).map
          (algebraMap (S.kerFixedField (S.map_mem2 hyPos)) K0)).roots.toFinset := by
      intro a ha
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hOnY4, hIterEq2⟩ := (Set.Finite.mem_toFinset _).1 hy'
      have happ : S.map_mem2 y' = S.map_mem2 hyPos := hIterEq2
      have hG' : S.GeneralPosition2 y' := (S.generalPosition_map hOnY4).1 (happ ▸ hGenPosImage2)
      obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real (hy0.trans hG'.symm)
      have hTauAeval : ∀ P : S.R, τ (aeval hyPos P) = aeval y' P := by
        intro P
        rw [← hτ]
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hfix : ∀ x ∈ S.kerFixedField (S.map_mem2 hyPos), τ x = x := by
        intro x hx
        simp only [PolarizedDynamicalSystem.kerFixedField] at hx
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          show τ (aeval hyPos (S.F j)) = aeval hyPos (S.F j)
          rw [hTauAeval]; exact congrFun happ j
        | algebraMap x => exact τ.commutes x
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | inv x _ hx => rw [map_inv₀, hx]
        | mul x y _ _ hx hy => rw [map_mul, hx, hy]
      let tauAlg2 : K0 →ₐ[S.kerFixedField (S.map_mem2 hyPos)] K0 :=
        { τ.toAlgHom.toRingHom with commutes' := fun x => hfix x x.2 }
      have hTauEval3 : tauAlg2 (aeval hyPos θ) = aeval y' θ := hTauAeval θ
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, ← hTauEval3,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hA : IntermediateField.adjoin (S.kerFixedField (S.map_mem2 hyPos)) {aeval hyPos θ} =
        IntermediateField.extendScalars hFixedLe := by
      refine IntermediateField.eq_of_le_of_finrank_le
        ((IntermediateField.adjoin_simple_le_iff).2 hEvalMem6) ?_
      rw [hrank, IntermediateField.adjoin.finrank hint]
      calc S.d ^ S.n
          = ((S.finite_iterate_fiber2 1 (S.map_mem2 hyPos)).toFinset.image (fun y => aeval y θ)).card := by
            rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), hcard0]
        _ ≤ _ := Finset.card_le_card hroots
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := Polynomial.card_roots' _
        _ = _ := Polynomial.natDegree_map _
    have hMemAdjoin : ∀ i, hyPos i ∈ IntermediateField.adjoin k (Set.range fun j => aeval hyPos (G j)) := by
      intro i
      have h1 : hyPos i ∈
          (IntermediateField.adjoin (S.kerFixedField (S.map_mem2 hyPos)) {aeval hyPos θ}).restrictScalars k := by
        show hyPos i ∈ IntermediateField.adjoin (S.kerFixedField (S.map_mem2 hyPos)) {aeval hyPos θ}
        rw [hA, IntermediateField.mem_extendScalars]
        exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [IntermediateField.restrictScalars_adjoin] at h1
      refine (IntermediateField.adjoin_le_iff.2 ?_) h1
      rintro x (hx | hx)
      · have hL : S.kerFixedField (S.map_mem2 hyPos) ≤
            IntermediateField.adjoin k (Set.range fun j => aeval hyPos (G j)) := by
          rw [PolarizedDynamicalSystem.kerFixedField, IntermediateField.adjoin_le_iff]
          rintro _ ⟨j, rfl⟩
          exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        exact hL hx
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (), rfl⟩
    have hMemIff : ∀ P : S.R, P ∈ S.I ↔ aeval hyPos P = 0 := fun P => by
      rw [← hy0]; exact RingHom.mem_ker
    have hIdealIff : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := fun P => by
      rw [← hy]; exact RingHom.mem_ker
    have hprim : ∀ i, ∃ P Q : MvPolynomial (S.ι ⊕ Unit) k, bind₁ G Q ∉ S.I ∧
        bind₁ G Q * X i - bind₁ G P ∈ S.I := by
      intro i
      obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hMemAdjoin i)
      rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
      obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hs
      by_cases hQ : aeval (fun j => aeval hyPos (G j)) Q = 0
      · refine ⟨0, 1, ?_, ?_⟩
        · rw [hMemIff]; simp
        · rw [hMemIff]; simp [hrs, hQ]
      · refine ⟨P, Q, ?_, ?_⟩
        · rw [hMemIff, MvPolynomial.aeval_bind₁]; exact hQ
        · rw [hMemIff, map_sub, map_mul, MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
            aeval_X, hrs]
          field_simp
          ring
    obtain ⟨hO, hMemO15, hDefect⟩ := hD3
    have hAevalMem : ∀ P : S.R, aeval y P ∈ O := valuation_family_bound O hO hMemO15
    have homogeneousEvaluation : ∀ (Ω'' : Type) [Field Ω''] [Algebra k Ω''] (y : S.ι → Ω'') (p : Polynomial S.R),
        p.eval₂ (aeval (S.map_mem2 y)).toRingHom (aeval y θ) =
          aeval y (p.eval₂ (bind₁ S.F).toRingHom θ) := by
      intro Ω'' _ _ y p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [Polynomial.eval₂_add, hp, hq, map_add]
      | monomial n a =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_bind₁]
        rfl
    have hChiMem : χ.eval₂ (bind₁ S.F).toRingHom θ ∈ S.I := by
      rw [hMemIff, ← homogeneousEvaluation K0 hyPos χ]
      obtain ⟨e, he, hMapEq12⟩ := hP K0 (S.map_mem2 hyPos) hGenPosImage2.ge
      rw [← Polynomial.eval_map, hMapEq12, Polynomial.eval_prod]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hOnGen, rfl⟩)
        (by rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow (he hyPos hOnGen).1.ne'])
    have hAnnihilated : χ.eval₂ (aeval (S.map_mem2 y)).toRingHom (aeval y θ) = 0 := by
      rw [homogeneousEvaluation]; exact (hIdealIff _).1 hChiMem
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      (m := S.d ^ S.n) (n := S.d ^ S.n - 1) χ (Polynomial.derivative χ) hChiDeg.le
      ((Polynomial.natDegree_derivative_le χ).trans (by rw [hChiDeg])) (Or.inl hDegPos.ne')
    have h2 := congrArg (Polynomial.eval₂ (aeval (S.map_mem2 y)).toRingHom (aeval y θ)) hpq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hAnnihilated, zero_mul, zero_add] at h2
    have hResultantVal : O.valuation ((aeval (S.map_mem2 y)).toRingHom
        (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) = 1 := by
      have h3 : (aeval (S.map_mem2 y)).toRingHom
          (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1)) =
          aeval y (bind₁ S.F
            (χ.resultant (Polynomial.derivative χ) (S.d ^ S.n) (S.d ^ S.n - 1))) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]
      refine le_antisymm ((O.valuation_le_one_iff _).2 (hAevalMem _)) ?_
      rw [← not_lt, ← hDefect]
      exact hΔ
    have hDerivVal : O.valuation ((Polynomial.derivative χ).eval₂ (aeval (S.map_mem2 y)).toRingHom
        (aeval y θ)) = 1 := by
      have ha : (Polynomial.derivative χ).eval₂ (aeval (S.map_mem2 y)).toRingHom (aeval y θ) ∈ O := by
        rw [homogeneousEvaluation]; exact hAevalMem _
      have hb : q.eval₂ (aeval (S.map_mem2 y)).toRingHom (aeval y θ) ∈ O := by
        rw [homogeneousEvaluation]; exact hAevalMem _
      have hab := congrArg O.valuation h2
      rw [map_mul, hResultantVal] at hab
      refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
      calc (1 : _) = _ := hab.symm
        _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hb)
    have hV := place_extend_spec O E v hWitness (χ.map (aeval (S.map_mem2 y)).toRingHom) (hMonic54.map _)
      (fun i => ⟨?_, ?_⟩) (θ := aeval y θ) (by rw [Polynomial.eval_map]; exact hAnnihilated)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hDerivVal)
    rotate_left
    · rw [Polynomial.coeff_map]
      exact hE (IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩))
    · rw [Polynomial.coeff_map]
      have h3 : (aeval (S.map_mem2 y)).toRingHom (χ.coeff i) = aeval y (bind₁ S.F (χ.coeff i)) := by
        rw [MvPolynomial.aeval_bind₁]; rfl
      rw [h3]; exact hAevalMem _
    have hfy : S.kerFixedField y ≤ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
      rw [PolarizedDynamicalSystem.kerFixedField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨P, Q, hQ, hPQ⟩ := hprim i
      have hAevalNeZero : aeval y (bind₁ G Q) ≠ 0 := fun h0 => hQ ((hIdealIff _).2 h0)
      have hEvalEq21 := (hIdealIff _).1 hPQ
      rw [map_sub, map_mul, aeval_X, sub_eq_zero] at hEvalEq21
      have hMemAlgebra : ∀ R : MvPolynomial (S.ι ⊕ Unit) k,
          aeval y (bind₁ G R) ∈ E ⊔ IntermediateField.adjoin k {aeval y θ} := by
        intro R
        rw [MvPolynomial.aeval_bind₁]
        have hsub : Algebra.adjoin k (Set.range fun j => aeval y (G j)) ≤
            (E ⊔ IntermediateField.adjoin k {aeval y θ}).toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨j, rfl⟩
          rcases j with j | u
          · exact (le_sup_left : E ≤ _) (hE (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩))
          · exact (le_sup_right : IntermediateField.adjoin k {aeval y θ} ≤ _)
              (IntermediateField.mem_adjoin_simple_self k _)
        exact hsub (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
      have : y i = aeval y (bind₁ G P) / aeval y (bind₁ G Q) := by
        rw [eq_div_iff hAevalNeZero, mul_comm]; exact hEvalEq21
      rw [this]
      exact div_mem (hMemAlgebra P) (hMemAlgebra Q)
    intro a ha
    exact hV a (sup_le le_sup_left hfy ha)

theorem exists_iterate_bound_poly (l : ℕ) (θ : S.R) : ∃ g' : S.R, ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.On2 z →
      (aeval z g' ≠ 0 ↔ ∀ y, S.On2 y → S.map_mem2^[l] y = z → aeval y θ ≠ 0) := by
  classical
  obtain ⟨χ, -, -, hχ⟩ := S.exists_monic_annihilator2 hS l θ
  refine ⟨χ.coeff 0, fun Ω _ _ _ z hz => ?_⟩
  have hex : ∀ y : S.ι → Ω, S.On2 y → ∃ e, 0 < e ∧ e ≤ S.d ^ (l * S.n) ∧ S.Loc l (defectIdeal k y) e ∧
      ∀ e', S.Loc l (defectIdeal k y) e' → e' = e := fun y hy =>
    S.exists_unique_bounded_local_degree hS l (RingHom.ker_isPrime (aeval y : S.R →ₐ[k] Ω)) hy
  let e : (S.ι → Ω) → ℕ := fun y => if h : S.On2 y then Classical.choose (hex y h) else 0
  have he : ∀ y, S.On2 y → 0 < e y ∧ S.Loc l (defectIdeal k y) (e y) := by
    intro y hy
    simp only [e, dif_pos hy]
    exact ⟨(Classical.choose_spec (hex y hy)).1, (Classical.choose_spec (hex y hy)).2.2.1⟩
  have h1 := hχ Ω z e hz fun y hy _ => (he y hy).2
  have h2 : aeval z (χ.coeff 0) = ∏ y ∈ (S.finite_iterate_fiber2 l z).toFinset, (0 - aeval y θ) ^ e y := by
    have h3 := congrArg (fun p => Polynomial.coeff p 0) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h3
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h3
    exact h3
  rw [h2, Finset.prod_ne_zero_iff]
  constructor
  · intro h y hy hyz h0
    have hm : y ∈ (S.finite_iterate_fiber2 l z).toFinset := by simp [hy, hyz]
    exact h y hm (by rw [h0, sub_zero, zero_pow (he y hy).1.ne'])
  · intro h y hm
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hm
    exact pow_ne_zero _ (by rw [zero_sub, neg_ne_zero]; exact h y hm.1 hm.2)

theorem gp_iterate_of_on {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) :
    S.GeneralPosition2 (S.map_mem2^[l] y) ↔ S.GeneralPosition2 y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih h.map_mem2, S.generalPosition_map h]

theorem valuation_bound_of_delta [IsAlgClosed Ω] {Δ : S.R} (hExtension26 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (z : S.ι → Ω), S.On2 z → aeval z Δ ≠ 0 →
      {y | S.On2 y ∧ S.map_mem2 y = z}.ncard = S.d ^ S.n)
    (z : S.ι → Ω) (j : ℕ) :
    S.d ^ S.n * {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y Δ ≠ 0}.ncard ≤
      {y | S.On2 y ∧ S.map_mem2^[j + 1] y = z}.ncard := by
  classical
  have hT : {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y Δ ≠ 0}.Finite :=
    (S.finite_iterate_fiber2 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hT, Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 (j + 1) z)]
  have hcard : ∀ w ∈ hT.toFinset, ((S.finite_iterate_fiber2 1 w).toFinset).card = S.d ^ S.n := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rw [← Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 1 w)]
    exact hExtension26 Ω w hw.1 hw.2.2
  calc S.d ^ S.n * hT.toFinset.card
      = ∑ w ∈ hT.toFinset, ((S.finite_iterate_fiber2 1 w).toFinset).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (hT.toFinset.biUnion fun w => (S.finite_iterate_fiber2 1 w).toFinset).card := by
        rw [Finset.card_biUnion]
        intro w _ w' _ hNonzero
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy hy'
        exact hNonzero (hy.2.symm.trans hy'.2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hy ⊢
        obtain ⟨w, hw, hy1, hy2⟩ := hy
        refine ⟨hy1, ?_⟩
        rw [Function.iterate_one] at hy2
        rw [Function.iterate_succ_apply, hy2]
        exact hw.2.1

theorem finite_iterate_fiber (P : S.R) (z : S.ι → Ω) (j : ℕ) :
    {y | S.On2 y ∧ S.map_mem2^[j] y = z}.ncard =
    {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P ≠ 0}.ncard +
      {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P = 0}.ncard := by
  have hd : Disjoint {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P ≠ 0}
      {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P = 0} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact h1.2.2 h2.2.2
  rw [← Set.ncard_union_eq hd ((S.finite_iterate_fiber2 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)
    ((S.finite_iterate_fiber2 j z).subset fun y hy => ⟨hy.1, hy.2.1⟩)]
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq]
  by_cases h : aeval y P = 0 <;> simp [h]

theorem exists_bounding_element {g : S.R} (hg : g ∉ S.I) : ∃ g' ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : S.ι → Ω) (i : ℕ), S.On2 z → aeval z g' ≠ 0 →
      S.d ^ (i * S.n) ≤ 2 * {y | S.On2 y ∧ S.map_mem2^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
  classical
  obtain ⟨Δ, hΔ, hExtension26, -, -⟩ := S.exists_generic_fiber_control hS
  obtain ⟨C1, hDeltaBound⟩ := S.exists_valuation_bound hΔ
  obtain ⟨boundC, hBound2⟩ := S.exists_valuation_bound hg
  have hθ : Δ * g ∉ S.I := fun h => (S.prime.mem_or_mem h).elim hΔ hg
  choose G hG using fun l => S.exists_iterate_bound_poly hS l (Δ * g)
  set m := 2 * C1 + boundC + 1 with hm
  refine ⟨∏ l ∈ Finset.range m, G l, ?_, ?_⟩
  · intro hI
    obtain ⟨integralRing, _, _, hyPos, hy0, -⟩ := S.exists_restricted_action
    let z : S.ι → AlgebraicClosure integralRing := algebraMap integralRing (AlgebraicClosure integralRing) ∘ hyPos
    have hz : defectIdeal k z = S.I := by
      have hDefectEq : defectIdeal k hyPos = S.I := hy0
      rw [← hDefectEq]
      ext P
      simp only [defectIdeal, RingHom.mem_ker, z]
      exact (MvPolynomial.aeval_algebraMap_eq_zero_iff_of_injective (R := k) (A := integralRing)
        (B := AlgebraicClosure integralRing) (h := (algebraMap integralRing (AlgebraicClosure integralRing)).injective))
    have h0 : aeval z (∏ l ∈ Finset.range m, G l) = 0 := by
      have : (∏ l ∈ Finset.range m, G l) ∈ defectIdeal k z := by rw [hz]; exact hI
      exact RingHom.mem_ker.mp this
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, -, hl⟩ := h0
    refine ((hG l (AlgebraicClosure integralRing) z hz.ge).mpr fun y hy hyz => ?_) hl
    have hgy : defectIdeal k y = S.I := (S.gp_iterate_of_on hS hy l).mp (by rw [hyz]; exact hz)
    intro h
    have hmem : Δ * g ∈ defectIdeal k y := RingHom.mem_ker.mpr h
    rw [hgy] at hmem
    exact hθ hmem
  · intro Ω _ _ _ z i hz hg'
    rw [map_prod, Finset.prod_ne_zero_iff] at hg'
    have hNonvanishing15 : ∀ j < m, ∀ y, S.On2 y → S.map_mem2^[j] y = z → aeval y Δ ≠ 0 ∧ aeval y g ≠ 0 := by
      intro j hj y hy hyz
      have := (hG j Ω z hz).mp (hg' j (Finset.mem_range.mpr hj)) y hy hyz
      rw [map_mul] at this
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
    have imported_bound_spec : ∀ (P : S.R) j, (∀ y, S.On2 y → S.map_mem2^[j] y = z → aeval y P ≠ 0) →
        {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P ≠ 0} = {y | S.On2 y ∧ S.map_mem2^[j] y = z} := by
      intro P j h
      ext y
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, h y h'.1 h'.2⟩⟩
    have hTwoLeD : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
    have hDPos14 : (0 : ℝ) < S.d := by linarith
    set r : ℝ := (S.d : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr hDPos14.le
    have hTwoRLe : 2 * r ≤ 1 := by
      rw [hr, ← div_eq_mul_inv, div_le_one hDPos14]
      exact hTwoLeD
    have hPowMul : ∀ j : ℕ, (S.d : ℝ) ^ j * r ^ j = 1 := fun j => by
      rw [← mul_pow, hr, mul_inv_cancel₀ hDPos14.ne', one_pow]
    have hX : ∀ j : ℕ, (S.d : ℝ) ^ ((j + 1) * S.n) = (S.d : ℝ) ^ S.n * (S.d : ℝ) ^ (j * S.n) := by
      intro j
      rw [add_mul, one_mul, pow_add, mul_comm]
    have hCountBound : ∀ (P : S.R) (C : ℕ),
        (∀ (u : ℕ), {y | S.On2 y ∧ S.map_mem2^[u] y = z ∧ aeval y P = 0}.ncard * S.d ^ u ≤
          C * S.d ^ (u * S.n)) → ∀ j : ℕ,
        ({y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) ≤
          C * (S.d : ℝ) ^ (j * S.n) * r ^ j := by
      intro P C hC j
      have h1 : ({y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y P = 0}.ncard : ℝ) * (S.d : ℝ) ^ j ≤
          C * (S.d : ℝ) ^ (j * S.n) := by exact_mod_cast hC j
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 j)
      rw [mul_assoc, hPowMul, mul_one] at h2
      exact h2
    have hb1 := hCountBound Δ C1 fun u => hDeltaBound Ω u z
    have hb2 := hCountBound g boundC fun u => hBound2 Ω u z
    have hCountRec : ∀ j : ℕ, (S.d : ℝ) ^ S.n * ({y | S.On2 y ∧ S.map_mem2^[j] y = z}.ncard -
        {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y Δ = 0}.ncard : ℝ) ≤
          {y | S.On2 y ∧ S.map_mem2^[j + 1] y = z}.ncard := by
      intro j
      have h1 := S.valuation_bound_of_delta hS hExtension26 z j
      have h2 := S.finite_iterate_fiber hS Δ z j
      have h3 : (S.d : ℝ) ^ S.n * ({y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y Δ ≠ 0}.ncard : ℝ) ≤
          {y | S.On2 y ∧ S.map_mem2^[j + 1] y = z}.ncard := by exact_mod_cast h1
      have h4 : ({y | S.On2 y ∧ S.map_mem2^[j] y = z}.ncard : ℝ) =
          {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y Δ ≠ 0}.ncard +
            {y | S.On2 y ∧ S.map_mem2^[j] y = z ∧ aeval y Δ = 0}.ncard := by exact_mod_cast h2
      rw [h4, add_sub_cancel_right]
      exact h3
    have hLowerBound : ∀ j ≤ m, S.d ^ (j * S.n) ≤ {y | S.On2 y ∧ S.map_mem2^[j] y = z}.ncard := by
      intro j
      induction j with
      | zero =>
        intro _
        have : {y | S.On2 y ∧ S.map_mem2^[0] y = z} = {z} := by
          ext y
          simp only [Function.iterate_zero, id, Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
        rw [this, Set.ncard_singleton, zero_mul, pow_zero]
      | succ j ih =>
        intro hj
        have h1 := S.valuation_bound_of_delta hS hExtension26 z j
        rw [imported_bound_spec Δ j fun y hy hyz => (hNonvanishing15 j (by omega) y hy hyz).1] at h1
        calc S.d ^ ((j + 1) * S.n) = S.d ^ S.n * S.d ^ (j * S.n) := by
              rw [add_mul, one_mul, pow_add, mul_comm]
          _ ≤ S.d ^ S.n * {y | S.On2 y ∧ S.map_mem2^[j] y = z}.ncard :=
              Nat.mul_le_mul_left _ (ih (by omega))
          _ ≤ _ := h1
    have hInduct : ∀ t : ℕ,
        (S.d : ℝ) ^ ((m + t) * S.n) * (1 - 2 * C1 * r ^ m + 2 * C1 * r ^ (m + t)) ≤
        {y | S.On2 y ∧ S.map_mem2^[m + t] y = z}.ncard := by
      intro t
      induction t with
      | zero =>
        have := hLowerBound m le_rfl
        rw [add_zero]
        have h' : ((S.d ^ (m * S.n) : ℕ) : ℝ) ≤ {y | S.On2 y ∧ S.map_mem2^[m] y = z}.ncard := by
          exact_mod_cast this
        push_cast at h'
        linarith
      | succ t ih =>
        have hs := hCountRec (m + t)
        have hb := hb1 (m + t)
        rw [← add_assoc, hX, pow_succ r (m + t)]
        have hPowNonneg2 : (0 : ℝ) ≤ (S.d : ℝ) ^ S.n := pow_nonneg hDPos14.le _
        have hPowNonneg18 : (0 : ℝ) ≤ (S.d : ℝ) ^ ((m + t) * S.n) := pow_nonneg hDPos14.le _
        have e1 := mul_le_mul_of_nonneg_left ih hPowNonneg2
        have e2 := mul_le_mul_of_nonneg_left hb hPowNonneg2
        have hMulLe63 := mul_le_mul_of_nonneg_left hTwoRLe
          (mul_nonneg (mul_nonneg (mul_nonneg hPowNonneg2 hPowNonneg18) (Nat.cast_nonneg C1))
            (pow_nonneg hr0 (m + t)))
        nlinarith [e1, e2, hMulLe63, hs]
    have hCountBound8 : (S.d : ℝ) ^ (i * S.n) ≤
        2 * {y | S.On2 y ∧ S.map_mem2^[i] y = z ∧ aeval y g ≠ 0}.ncard := by
      have hSeparable8 : ({y | S.On2 y ∧ S.map_mem2^[i] y = z}.ncard : ℝ) =
          {y | S.On2 y ∧ S.map_mem2^[i] y = z ∧ aeval y g ≠ 0}.ncard +
            {y | S.On2 y ∧ S.map_mem2^[i] y = z ∧ aeval y g = 0}.ncard := by
        exact_mod_cast S.finite_iterate_fiber hS g z i
      have hPowNonneg18 : (0 : ℝ) ≤ (S.d : ℝ) ^ (i * S.n) := pow_nonneg hDPos14.le _
      rcases lt_or_ge i m with hi | hi
      · rw [imported_bound_spec g i fun y hy hyz => (hNonvanishing15 i hi y hy hyz).2]
        have : ((S.d ^ (i * S.n) : ℕ) : ℝ) ≤ {y | S.On2 y ∧ S.map_mem2^[i] y = z}.ncard := by
          exact_mod_cast hLowerBound i hi.le
        push_cast at this
        linarith
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
        have h1 := hInduct t
        have h2 := hb2 (m + t)
        have hrm : r ^ (m + t) ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) (by omega)
        have hRPowNonneg : 0 ≤ r ^ (m + t) := pow_nonneg hr0 _
        have hK : (2 * (2 * C1 + boundC) : ℝ) ≤ (S.d : ℝ) ^ m := by
          have hTwoPowLe : (2 : ℝ) ^ m ≤ (S.d : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hTwoLeD m
          have hlt : (2 * C1 + boundC : ℕ) < 2 ^ (2 * C1 + boundC) := Nat.lt_two_pow_self
          have hlt' : ((2 * C1 + boundC : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * C1 + boundC) := by exact_mod_cast hlt
          have : (2 : ℝ) ^ m = 2 * 2 ^ (2 * C1 + boundC) := by rw [hm, pow_succ, mul_comm]
          push_cast at hlt'
          nlinarith
        have hKr := mul_le_mul_of_nonneg_right hK (pow_nonneg hr0 m)
        rw [hPowMul] at hKr
        have f1 := mul_le_mul_of_nonneg_left hrm (mul_nonneg (Nat.cast_nonneg boundC) hPowNonneg18)
        have f2 := mul_le_mul_of_nonneg_left hKr hPowNonneg18
        have hCombined3 := mul_nonneg (mul_nonneg hPowNonneg18 (Nat.cast_nonneg C1)) hRPowNonneg
        nlinarith [f1, f2, hCombined3, h1, h2, hSeparable8]
    exact_mod_cast hCountBound8
theorem valuation_on_bound {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O)
    (P : S.R) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

theorem valuation_ultrametric_aux {O : ValuationSubring Ω} {a b c : Ω} (h₁ : O.valuation (a - b) < 1)
    (h₂ : O.valuation (c - b) < 1) : O.valuation (a - c) < 1 := by
  have : a - c = (a - b) - (c - b) := by ring
  rw [this]
  exact Valuation.map_sub_lt _ h₁ h₂

theorem valuation_compare_points {O : ValuationSubring Ω} (hO : Over k O) {y y' : S.ι → Ω}
    (hy : ∀ i, y i ∈ O) (hc : ∀ i, O.valuation (y' i - y i) < 1) (P : S.R) :
    O.valuation (aeval y' P - aeval y P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : aeval y' (p + q) - aeval y (p + q) =
        (aeval y' p - aeval y p) + (aeval y' q - aeval y q) := by
      simp only [map_add]; ring
    rw [this]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p i hp =>
    have hy' : O.valuation (y' i) ≤ 1 := by
      have : y' i = (y' i - y i) + y i := by ring
      rw [this]
      exact (O.valuation_le_one_iff _).2 (add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i))
    have hp1 : O.valuation (aeval y p) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (S.valuation_on_bound hS hO hy p)
    have : aeval y' (p * X i) - aeval y (p * X i) =
        (aeval y' p - aeval y p) * y' i + aeval y p * (y' i - y i) := by
      simp only [map_mul, aeval_X]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy') hp
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp1) (hc i)

theorem divisor_valuation_compare {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) : IsValuationCenter O y' D := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => ?_, fun P => ?_⟩
  · have : y' i = (y' i - y i) + y i := by ring
    rw [this]
    exact add_mem (O.mem_of_valuation_le_one _ (hc i).le) (hy i)
  · have hd := S.valuation_compare_points hS hO hy hc P
    rw [hD P]
    constructor
    · intro h1
      have : aeval y' P = (aeval y' P - aeval y P) + aeval y P := by ring
      rw [this]
      exact Valuation.map_add_lt _ hd h1
    · intro h1
      have : aeval y P = aeval y' P - (aeval y' P - aeval y P) := by ring
      rw [this]
      exact Valuation.map_sub_lt _ h1 hd

theorem divisor_valuation_le {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D) :
    IsValuationCenter O (S.map_mem2 y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.valuation_on_bound hS hO hy (S.F i), fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

theorem divisor_valuation_pos {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D)
    (n : ℕ) : IsValuationCenter O (S.map_mem2^[n] y) (S.push^[n] D) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.divisor_valuation_le hS ih

theorem valuation_iterate_map_sub_lt_one {O : ValuationSubring Ω} {y y' : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D)
    (hc : ∀ i, O.valuation (y' i - y i) < 1) (n : ℕ) :
    ∀ i, O.valuation (S.map_mem2^[n] y' i - S.map_mem2^[n] y i) < 1 := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hO, hy, -⟩ := S.divisor_valuation_pos hS h n
    exact S.valuation_compare_points hS hO hy ih (S.F i)

theorem on_iterate_n {y : S.ι → Ω} (h : S.On2 y) (n : ℕ) : S.On2 (S.map_mem2^[n] y) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.map_mem2

theorem gp_iterate_n {y : S.ι → Ω} (h : S.On2 y) (n : ℕ) : S.GeneralPosition2 (S.map_mem2^[n] y) ↔ S.GeneralPosition2 y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S.generalPosition_map (S.on_iterate_n hS h n), ih]

theorem loc_mono {l l' e e' : ℕ} {D : Ideal S.R} (h : S.Loc l D e) (h' : S.Loc l' (S.push^[l] D) e') :
    S.Loc (l + l') D (e * e') := by
  intro Ω _ _ _ y O hy hc
  have hOnY : S.On2 y := hy.ge
  have hGenPos : S.GeneralPosition2 (S.map_mem2^[l] y) := (S.gp_iterate_n hS hOnY l).2 hy
  have hLocalIter : IsValuationCenter O (S.map_mem2^[l] y) (S.push^[l] D) := S.divisor_valuation_pos hS hc l
  have hB := h' Ω (S.map_mem2^[l] y) O hGenPos hLocalIter
  obtain ⟨hO, hMemO15, hD⟩ := hc
  have hFinite : (S.localIterateFiber O (l + l') y).Finite := by
    refine (S.finite_iterate_fiber2 (l + l') (S.map_mem2^[l + l'] y)).subset fun y' hy' => ?_
    simp only [localIterateFiber, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have hFinite6 : (S.localIterateFiber O l' (S.map_mem2^[l] y)).Finite := by
    refine (S.finite_iterate_fiber2 l' (S.map_mem2^[l'] (S.map_mem2^[l] y))).subset fun y' hy' => ?_
    simp only [localIterateFiber, Set.mem_ofPred_eq] at hy' ⊢
    exact ⟨hy'.1, hy'.2.1⟩
  have hIterAdd : ∀ x : S.ι → Ω, S.map_mem2^[l + l'] x = S.map_mem2^[l'] (S.map_mem2^[l] x) := fun x => by
    rw [add_comm, Function.iterate_add_apply]
  classical
  rw [Set.ncard_eq_toFinset_card _ hFinite,
    Finset.card_eq_sum_card_fiberwise (f := S.map_mem2^[l]) (t := hFinite6.toFinset)]
  · rw [Finset.sum_const_nat (m := e), ← Set.ncard_eq_toFinset_card _ hFinite6, hB, mul_comm]
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [localIterateFiber, Set.mem_ofPred_eq] at hw
    obtain ⟨hw1, hMem123, hWSpec⟩ := hw
    have hGenW : S.GeneralPosition2 w := by
      rw [← S.gp_iterate_n hS hw1 l', hMem123]
      exact (S.gp_iterate_n hS (S.on_iterate_n hS hOnY l) l').2 hGenPos
    obtain ⟨y'', hOnYDoublePrime, hIterEq, hY2Spec⟩ := S.exists_gp_preimage_iterate l hGenW O hO y hMemO15
      (fun P hP => by
        have : aeval y P = 0 := by
          have hP' : P ∈ defectIdeal k y := hy.ge hP
          exact hP'
        rw [this, map_zero]; exact zero_lt_one)
      (fun i => by rw [Valuation.map_sub_swap]; exact hWSpec i)
    have hGenYDoublePrime : S.GeneralPosition2 y'' := (S.gp_iterate_n hS hOnYDoublePrime l).1 (hIterEq ▸ hGenW)
    have hGoodYDoublePrime : IsValuationCenter O y'' D := S.divisor_valuation_compare hS ⟨hO, hMemO15, hD⟩ hY2Spec
    have hL := h Ω y'' O hGenYDoublePrime hGoodYDoublePrime
    rw [← hL, ← Set.ncard_coe_finset]
    congr 1
    ext y'
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, localIterateFiber, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩
      exact ⟨h1, h4.trans hIterEq.symm, fun i => S.valuation_ultrametric_aux hS (h3 i) (hY2Spec i)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_, fun i => ?_⟩, h2.trans hIterEq⟩
      · rw [hIterAdd, hIterAdd, h2, hIterEq, hMem123]
      · have : y' i - y i = (y' i - y'' i) + (y'' i - y i) := by ring
        rw [this]
        exact Valuation.map_add_lt _ (h3 i) (hY2Spec i)
  · intro y' hy'
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hy' ⊢
    simp only [localIterateFiber, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨S.on_iterate_n hS h1 l, ?_, S.valuation_iterate_map_sub_lt_one hS ⟨hO, hMemO15, hD⟩ h3 l⟩
    rw [← hIterAdd, ← hIterAdd, h2]
omit hS in
theorem valuationSubring_mem_iff {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
    simp [hx]

omit hS in
theorem valuation_algHom_comp (O : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (valSubring2 : ValuationSubring K) :
    ∃ O' : ValuationSubring Ω, O' ≤ O ∧ ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ valSubring2) := by
  have hmem : ∀ a : O, ((a : Ω) ∈ (valSubring2.toSubring.comap ρ).map O.subtype ↔ ρ a ∈ valSubring2) := by
    intro a
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      subst this
      exact hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have hRhoZero : ∀ a : O, (a : Ω)⁻¹ ∉ O → ρ a = 0 := fun a ha =>
    (hρ a).2 ((valuationSubring_mem_iff O a).2 (Or.inr ha))
  refine ⟨{ toSubring := (valSubring2.toSubring.comap ρ).map O.subtype, mem_or_inv_mem' := ?_ }, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · by_cases hx' : x⁻¹ ∈ O
      · by_cases h0 : x = 0
        · left
          subst h0
          exact (valSubring2.toSubring.comap ρ).map O.subtype |>.zero_mem
        · rcases valSubring2.mem_or_inv_mem (ρ ⟨x, hx⟩) with h | h
          · left
            exact (hmem ⟨x, hx⟩).2 h
          · right
            refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
            have hm : ρ ⟨x, hx⟩ * ρ ⟨x⁻¹, hx'⟩ = 1 := by
              rw [← map_mul, ← map_one ρ]
              congr 1
              exact Subtype.ext (mul_inv_cancel₀ h0)
            rwa [eq_inv_of_mul_eq_one_right hm]
      · left
        refine (hmem ⟨x, hx⟩).2 ?_
        rw [hRhoZero ⟨x, hx⟩ hx']
        exact valSubring2.zero_mem
    · right
      have hx' : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine (hmem ⟨x⁻¹, hx'⟩).2 ?_
      rw [hRhoZero ⟨x⁻¹, hx'⟩ (by simpa using hx)]
      exact valSubring2.zero_mem
  · rintro x ⟨b, -, rfl⟩
    exact b.2
  · exact hmem

omit hS in
theorem valuationSubring_eq_of (O O' : ValuationSubring Ω) {K : Type} [Field K] (ρ : O →+* K)
    (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation (a : Ω) < 1) (valSubring2 : ValuationSubring K) (hle : O' ≤ O)
    (hmem : ∀ a : O, ((a : Ω) ∈ O' ↔ ρ a ∈ valSubring2)) (a : O) :
    O'.valuation (a : Ω) < 1 ↔ valSubring2.valuation (ρ a) < 1 := by
  rw [valuationSubring_mem_iff, valuationSubring_mem_iff]
  by_cases hb : (a : Ω)⁻¹ ∈ O
  · by_cases h0 : (a : Ω) = 0
    · have : a = 0 := Subtype.ext h0
      simp [this]
    · have hm : ρ a * ρ ⟨_, hb⟩ = 1 := by
        rw [← map_mul, ← map_one ρ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h0)
      have hNonzero : ρ a ≠ 0 := left_ne_zero_of_mul_eq_one hm
      rw [← eq_inv_of_mul_eq_one_right hm, ← hmem ⟨_, hb⟩]
      simp [h0, hNonzero]
  · have h1 : ρ a = 0 := (hρ a).2 ((valuationSubring_mem_iff O a).2 (Or.inr hb))
    simp only [h1, true_or, iff_true]
    exact Or.inr fun h => hb (hle h)


theorem loc_trans {l e e' : ℕ} {D D' : Ideal S.R} (hD : D.IsPrime) (hD' : D'.IsPrime) (hI : S.I ≤ D) (hle : D ≤ D')
    (h : S.Loc l D e) (h' : S.Loc l D' e') : e ≤ e' := by
  obtain ⟨Ω, _, _, _, y, hy⟩ := BoundContext.D.trivialAbelianVariety (k := k) S.prime
  have hgen : S.GeneralPosition2 y := hy
  obtain ⟨O, hO⟩ := BoundContext.D.center2 y hD (hy ▸ hI)
  obtain ⟨K, _, _, ρ, -, hc, hz, hac⟩ := BoundContext.D.exists_residue_field_map O hO.1
  have : IsAlgClosed K := hac ‹_›
  let c : k →+* O := (algebraMap k Ω).codRestrict O hO.1
  let ψ : S.R →+* O := MvPolynomial.eval₂Hom c fun i => ⟨y i, hO.2.1 i⟩
  let yb : S.ι → K := fun i => ρ ⟨y i, hO.2.1 i⟩
  have hψ : ∀ P : S.R, ((ψ P : O) : Ω) = aeval y P := by
    intro P
    have : O.subtype.comp ψ = (aeval y : S.R →ₐ[k] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    exact congrArg (fun f : S.R →+* Ω => f P) this
  have hRhoPsi : ∀ P : S.R, ρ (ψ P) = aeval yb P := by
    intro P
    have : ρ.comp ψ = (aeval yb : S.R →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact hc r
      · intro i
        simp [ψ, yb]
    exact congrArg (fun f : S.R →+* K => f P) this
  have hyb : defectIdeal k yb = D := by
    ext P
    simp only [defectIdeal, RingHom.mem_ker]
    rw [← hRhoPsi, hz, hψ]
    exact ((hO.2.2 P)).symm
  obtain ⟨valSubring2, hCentered⟩ := BoundContext.D.center2 yb hD' (hyb ▸ hle)
  obtain ⟨O', hOSpec, hOExt⟩ := valuation_algHom_comp O ρ hz valSubring2
  have hOver11 : IsValuationCenter O' y D' := by
    refine ⟨fun r => (hOExt ⟨_, hO.1 r⟩).2 ?_, fun i => (hOExt ⟨_, hO.2.1 i⟩).2 (hCentered.2.1 i), ?_⟩
    · have := hc r
      rw [this]
      exact hCentered.1 r
    · intro P
      rw [← hψ, valuationSubring_eq_of O O' ρ hz valSubring2 hOSpec hOExt, hRhoPsi]
      exact hCentered.2.2 P
  rw [← h Ω y O hgen hO, ← h' Ω y O' hgen hOver11]
  refine Set.ncard_le_ncard ?_ ((S.finite_iterate_fiber2 l (S.map_mem2^[l] y)).subset ?_)
  · rintro y' ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 := (valuationSubring_mem_iff O _).1 (h3 i)
    exact (valuationSubring_mem_iff O' _).2 (h4.imp id fun h hm => h (hOSpec hm))
  · rintro y' ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
theorem iterate_preimage_on [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.On2 z) : ∃ y e, S.On2 y ∧ S.map_mem2^[l] y = z ∧
    S.Loc l (defectIdeal k y) e ∧ S.d ^ (l * S.n) ≤ e * {y | S.On2 y ∧ S.map_mem2^[l] y = z}.ncard := by
  classical
  set s := (S.finite_iterate_fiber2 l z).toFinset with hs
  let indexChoice2 : (S.ι → Ω) → ℕ := fun y => if h : S.On2 y then
    Classical.choose (S.exists_unique_bounded_local_degree hS l (RingHom.ker_isPrime _) h) else 0
  have hLocAll : ∀ y, S.On2 y → S.Loc l (defectIdeal k y) (indexChoice2 y) := by
    intro y hy
    have := Classical.choose_spec (S.exists_unique_bounded_local_degree hS l (RingHom.ker_isPrime _) hy)
    simp only [indexChoice2, hy, ↓reduceDIte]
    exact this.2.2.1
  obtain ⟨χ, hChiMonic, hChiDeg2, hχ⟩ := S.exists_monic_annihilator2 hS l 0
  have hMapEq12 := hχ Ω z indexChoice2 hz (fun y hy _ => hLocAll y hy)
  have hsum : ∑ y ∈ s, indexChoice2 y = S.d ^ (l * S.n) := by
    have h1 := congrArg Polynomial.natDegree hMapEq12
    rw [hChiMonic.natDegree_map, hChiDeg2] at h1
    simp only [map_zero, sub_zero, Finset.prod_pow_eq_pow_sum,
      Polynomial.natDegree_X_pow] at h1
    rw [← hs] at h1
    exact h1.symm
  have hpos : 0 < S.d ^ (l * S.n) := pow_pos (by have := S.two_le; omega) _
  have hNonzero : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image s indexChoice2 hNonzero
  have hy' : S.On2 y ∧ S.map_mem2^[l] y = z := by simpa [hs] using hy
  refine ⟨y, indexChoice2 y, hy'.1, hy'.2, hLocAll y hy'.1, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (S.finite_iterate_fiber2 l z), ← hs, ← hsum, mul_comm]
  calc ∑ y ∈ s, indexChoice2 y ≤ ∑ _y ∈ s, indexChoice2 y := Finset.sum_le_sum hmax
    _ = s.card * indexChoice2 y := by rw [Finset.sum_const, smul_eq_mul]
omit hS in
theorem on_map_iterate {y : S.ι → Ω} (h : S.On2 y) (l : ℕ) : S.On2 (S.map_mem2^[l] y) ∧ (S.GeneralPosition2 (S.map_mem2^[l] y) ↔ S.GeneralPosition2 y) := by
  induction l with
  | zero => exact ⟨h, Iff.rfl⟩
  | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.map_mem2, (S.generalPosition_map ih.1).trans ih.2⟩
theorem loc_of_prime {l e : ℕ} {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (h : S.Loc l D e) :
    ∃ ρ ∉ D, ∀ D' : Ideal S.R, D'.IsPrime → D ≤ D' → ρ ∉ D' → S.Loc l D' e := by
  classical
  obtain ⟨K, _, _, _, z₀, rfl⟩ := BoundContext.D.trivialAbelianVariety hD
  obtain ⟨c, hc⟩ := BoundContext.D.exists_inj_on_linear_combination (k := k) _ (S.finite_iterate_fiber2 l (S.map_mem2^[l] z₀))
  obtain ⟨χ, -, -, hχ⟩ := S.exists_monic_annihilator2 hS l (∑ i, C (c i) * X i)
  obtain ⟨G, hG⟩ := exists_common_evaluation_bases.exists_iterate_polys S l
  have hθ : ∀ y : S.ι → K, aeval y (∑ i, C (c i) * X i : S.R) = ∑ i, c i • y i := fun y => by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : S.R) = θ at hχ hθ
  have key : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (e' : ℕ), S.On2 y →
      S.Loc l (defectIdeal k y) e' → ∃ ν : Polynomial Ω, aeval y (((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp
        (Polynomial.X + Polynomial.C θ)).coeff e) = (Polynomial.X ^ e' * ν).coeff e ∧
        ((∀ y', S.On2 y' → S.map_mem2^[l] y' = S.map_mem2^[l] y → aeval y θ = aeval y' θ → y' = y) → ν.coeff 0 ≠ 0) := by
    intro Ω _ _ _ y e' hy h'
    choose! e₁ he₁ using fun (y' : S.ι → Ω) (h : S.On2 y') => S.exists_unique_bounded_local_degree hS l (D := defectIdeal k y') (RingHom.ker_isPrime _) h
    obtain rfl := (he₁ y hy).2.2.2 e' h'
    have h1 := hχ Ω _ e₁ (S.on_map_iterate hy l).1 fun y' h _ => (he₁ y' h).2.2.1
    have h2 : (aeval y : S.R →ₐ[k] Ω).toRingHom.comp (aeval G : S.R →ₐ[k] S.R).toRingHom =
        (aeval (S.map_mem2^[l] y) : S.R →ₐ[k] Ω).toRingHom := RingHom.ext fun P => by
      rw [← hG Ω y]
      exact comp_aeval_apply (f := G) (aeval y : S.R →ₐ[k] Ω) P
    refine ⟨∏ y' ∈ (S.finite_iterate_fiber2 l (S.map_mem2^[l] y)).toFinset.erase y,
      ((Polynomial.X - Polynomial.C (aeval y' θ)) ^ e₁ y').comp (Polynomial.X + Polynomial.C (aeval y θ)), ?_, fun hs => ?_⟩
    · refine (Polynomial.coeff_map (aeval y : S.R →ₐ[k] Ω).toRingHom e).symm.trans (congrArg (fun p : Polynomial Ω => p.coeff e) ?_)
      have h3 : (Polynomial.X + Polynomial.C θ).map (aeval y : S.R →ₐ[k] Ω).toRingHom =
          Polynomial.X + Polynomial.C (aeval y θ) := by rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
      rw [Polynomial.map_comp, Polynomial.map_map, h2, h1, h3, Polynomial.prod_comp,
        ← Finset.mul_prod_erase _ _ (((S.finite_iterate_fiber2 l (S.map_mem2^[l] y)).mem_toFinset (a := y)).2 ⟨hy, rfl⟩),
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun y' hy' e => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hy'
      obtain ⟨a3, hModLt4⟩ := (Set.Finite.mem_toFinset _).1 a2
      rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add] at e
      exact a1 (hs y' a3 hModLt4 (sub_eq_zero.1 (pow_eq_zero_iff'.1 e).1))
  refine ⟨((χ.map (aeval G : S.R →ₐ[k] S.R).toRingHom).comp (Polynomial.X + Polynomial.C θ)).coeff e, fun hm => ?_,
    fun D' hD' hle hρ => ?_⟩
  · obtain ⟨ν, n1, hNuSpec⟩ := key K z₀ e hI h
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at n1
    exact hNuSpec (fun y' a b c => hc ⟨a, b⟩ ⟨hI, rfl⟩ ((hθ y').symm.trans (c.symm.trans (hθ z₀)))) (n1.symm.trans hm)
  · obtain ⟨K', _, _, _, z, rfl⟩ := BoundContext.D.trivialAbelianVariety hD'
    obtain ⟨e', -, -, hOneLeE4, -⟩ := S.exists_unique_bounded_local_degree hS l hD' (hI.trans hle)
    obtain ⟨ν, n1, -⟩ := key K' z e' (hI.trans hle) hOneLeE4
    rw [le_antisymm (S.loc_trans hS hD hD' hI hle h hOneLeE4) (not_lt.1 fun hlt => hρ (n1.trans ?_))]
    · exact hOneLeE4
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt.not_ge]

omit hS in
theorem gp_field_eq {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (ht : S.kerFixedField y = ⊤) {D} (hD : S.IsPrimeDivisor D) {O : ValuationSubring Ω}
    (hc : IsValuationCenter O y D) : (∃ w : IndexSet k Ω, placeRing w = O) ∧ ∀ a, a ∈ O ↔ ∃ P Q : S.R, Q ∉ D ∧ a = aeval y P / aeval y Q := by
  refine exists_common_evaluation_bases.place_and_mem_iff_of_codim_one (by rw [show defectIdeal k y = S.I from hy]; exact S.normal) ht hc (hD.2.2.trans ?_)
  rw [← (S.generalPosition_iff hy.ge).1 hy, translateWitt, show adjoin k (Set.range y) = ⊤ from ht]
  exact topEquiv.trdeg_eq
omit hS [IsAlgClosed k] in
theorem algHom_on {E : Type} [Field E] [Algebra k E] (φ : E →ₐ[k] Ω) (y : S.ι → E) : S.kerFixedField (φ ∘ y) = (S.kerFixedField y).map φ := by
  rw [kerFixedField, kerFixedField, adjoin_map, Set.range_comp]
omit hS in
theorem isDivisor_push_iterate {D} (hD : S.IsPrimeDivisor D) (l : ℕ) : S.IsPrimeDivisor (S.push^[l] D) := by
  induction l with
  | zero => exact hD
  | succ l ih => rw [Function.iterate_succ_apply']; exact (S.push_isPrime ih.1 ih.2.1).2 ih
theorem on_field_eq {y : S.ι → Ω} (hy : S.On2 y) (ht : S.kerFixedField y = ⊤) (l : ℕ) :
    FiniteDimensional (S.kerFixedField (S.map_mem2^[l] y)) Ω ∧ Algebra.IsSeparable (S.kerFixedField (S.map_mem2^[l] y)) Ω := by
  have h1 : ∀ a ∈ Set.range y, IsSeparable (S.kerFixedField (S.map_mem2^[l] y)) a := by
    rintro _ ⟨i, rfl⟩; exact (S.coord_isSeparable_iterate hS hy l i).1
  have h2 : adjoin (S.kerFixedField (S.map_mem2^[l] y)) (Set.range y) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have h3 := finiteDimensional_adjoin fun a ha => (h1 a ha).isIntegral
  rw [h2] at h3
  exact ⟨topEquiv.toLinearEquiv.finiteDimensional, ⟨fun a => mem_separableClosure_iff.1
    ((h2.ge.trans (adjoin_le_iff.2 fun a ha => mem_separableClosure_iff.2 (h1 a ha))) (mem_top (x := a)))⟩⟩
theorem loc_gp_algClosed [IsAlgClosed Ω] {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition2 y) {D} (hI : S.I ≤ D) {O : ValuationSubring Ω}
    (hc : IsValuationCenter O y D) (h : S.Loc l D e) {K : Type} [Field K] [Algebra k K] [IsAlgClosed K] {r : Ω → K}
    (hr : exists_common_evaluation_bases.IsResidueMap k O r) (hs : ∀ b, ∃ a ∈ O, r a = b) : 0 < (S.kerFixedField (S.map_mem2^[l] (r ∘ y))).relfinrank (S.kerFixedField (r ∘ y)) ∧
    {y' | S.On2 y' ∧ S.map_mem2^[l] y' = S.map_mem2^[l] y ∧ IsValuationCenter O y' D}.ncard =
      e * (S.kerFixedField (S.map_mem2^[l] (r ∘ y))).relfinrank (S.kerFixedField (r ∘ y)) := by
  have h0 := hr.ker_eq_of_centered hc
  have hY : {b | defectIdeal k b = defectIdeal k (r ∘ y) ∧ S.map_mem2^[l] b = S.map_mem2^[l] (r ∘ y)}.Finite :=
    (S.finite_iterate_fiber2 l _).subset fun b hb => ⟨hI.trans (hb.1.trans h0).ge, hb.2⟩
  have hg := (S.on_map_iterate hy.ge l).2.2 hy
  rw [← S.ncard_separable_orbit_eq_finrank hS (hI.trans h0.ge) l]
  refine ⟨(Set.ncard_pos hY).2 ⟨_, rfl, rfl⟩, exists_common_evaluation_bases.ncard_eq_mul_of_fiber_ncard ((S.finite_iterate_fiber2 l _).subset fun b hb => ⟨hb.1, hb.2.1⟩) hY
    (fun y' => r ∘ y') (fun y' hy' => ⟨(hr.ker_eq_of_centered hy'.2.2).trans h0.symm, ?_⟩) e fun b hb => ?_⟩
  · rw [(hr.map_mem2 hc.1 S hy'.2.2.2.1 l).1, (hr.map_mem2 hc.1 S hc.2.1 l).1, hy'.2.1]
  choose ζ hRoot26 topGram using fun i => hs (b i)
  obtain rfl : r ∘ ζ = b := funext topGram
  have controlled_approx_of_same_point : ∀ {a b : S.ι → Ω}, (∀ i, b i ∈ O) → (∀ i, O.valuation (a i - b i) < 1) → (∀ i, a i ∈ O) ∧ r ∘ a = r ∘ b :=
    fun {a b} hb hab => by
      have ha : ∀ i, a i ∈ O := fun i => by simpa using add_mem ((O.valuation_le_one_iff _).1 (hab i).le) (hb i)
      exact ⟨ha, funext fun i => (hr.eq_iff2 (ha i) (hb i)).2 (hab i)⟩
  obtain ⟨y', a1, a2, a3⟩ := S.exists_gp_preimage_iterate l hg O hc.1 ζ hRoot26
    (fun P hP => ((hr.center2 hc.1 hRoot26).2.2 P).1 ((hb.1.trans h0).ge (hI hP))) fun i =>
      (hr.eq_iff2 ((hr.map_mem2 hc.1 S hRoot26 l).2 i) ((hr.map_mem2 hc.1 S hc.2.1 l).2 i)).1
        (congrFun ((hr.map_mem2 hc.1 S hRoot26 l).1.symm.trans (hb.2.trans (hr.map_mem2 hc.1 S hc.2.1 l).1)) i)
  obtain ⟨hModLt4, hApprox⟩ := controlled_approx_of_same_point hRoot26 a3
  have center2 : ∀ {a : S.ι → Ω}, (∀ i, a i ∈ O) → r ∘ a = r ∘ ζ → IsValuationCenter O a D := fun {a} ha e => by
    have := hr.center2 hc.1 ha
    rwa [e, hb.1, h0] at this
  refine Eq.trans (congrArg Set.ncard ?_) (h Ω y' O ((S.on_map_iterate a1 l).2.1 (by rw [a2]; exact hg)) (center2 hModLt4 hApprox))
  refine Set.ext fun a => ⟨fun ha => ⟨ha.1.1, ha.1.2.1.trans a2.symm, fun i => ?_⟩, fun ha => ?_⟩
  · exact (hr.eq_iff2 (ha.1.2.2.2.1 i) (hModLt4 i)).1 (congrFun (ha.2.trans hApprox.symm) i)
  · obtain ⟨b1, b2⟩ := controlled_approx_of_same_point hModLt4 ha.2.2
    exact ⟨⟨ha.1, ha.2.1.trans a2, center2 b1 (b2.trans hApprox)⟩, b2.trans hApprox⟩
theorem loc_gp_iterate {l e e₀ : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (ht : S.kerFixedField y = ⊤) {D} (hD : S.IsPrimeDivisor D) {w : IndexSet k Ω}
    (hc : IsValuationCenter (placeRing w) y D) (h : S.Loc l D e) {v : IndexSet k (S.kerFixedField (S.map_mem2^[l] y))}
    (hl : liesOverWithRamification (S.kerFixedField (S.map_mem2^[l] y)).val w v e₀) : e₀ = e := by
  classical
  obtain ⟨_, _⟩ := S.on_field_eq hS hy.ge ht l
  have hvw : (placeRing w).comap (algebraMap (S.kerFixedField (S.map_mem2^[l] y)) Ω) = placeRing v := by
    ext a
    refine (w.ordGe_zero_iff (u := (S.kerFixedField (S.map_mem2^[l] y)).val a)).symm.trans (Iff.trans ?_ v.ordGe_zero_iff)
    rw [w.ordGe_iff, v.ordGe_iff, map_eq_zero, hl.2]
    exact or_congr_right (mul_nonneg_iff_of_pos_left (by exact_mod_cast hl.1))
  have hLocalReduce : IsValuationCenter (placeRing v) (exists_common_evaluation_bases.dropUnit k (S.map_mem2^[l] y)) (S.push^[l] D) := by
    rw [← hvw]
    exact (exists_common_evaluation_bases.centered_comap_iff (S.kerFixedField (S.map_mem2^[l] y)).val (exists_common_evaluation_bases.dropUnit k (S.map_mem2^[l] y)) _).2 (exists_common_evaluation_bases.centered_iterate_push S hc l)
  have hReduce := (exists_common_evaluation_bases.is_reduction_residue_map v).top (exists_common_evaluation_bases.exists_mem_place_ring_residue_eq v) hLocalReduce (S.gp_field_eq ((exists_common_evaluation_bases.vanishing_ideal_to_adjoin _).trans ((S.on_map_iterate hy.ge l).2.2 hy)) (exists_common_evaluation_bases.adjoin_range_drop_unit_eq_top (S.map_mem2^[l] y))
    (S.isDivisor_push_iterate hD l) hLocalReduce).2
  have lw := (S.gp_field_eq hy ht hD hc).2
  have hReduceW := (exists_common_evaluation_bases.is_reduction_residue_map w).top (exists_common_evaluation_bases.exists_mem_place_ring_residue_eq w) hc lw
  obtain ⟨ψ, hψ⟩ := exists_residue_map_of_liesOver _ hl
  obtain ⟨O, hO, -⟩ := exists_valuation_extension_sup_coeff (L := AlgebraicClosure Ω) (placeRing w) (Empty.elim : Empty → AlgebraicClosure Ω)
    (algebraicIndependent_empty_type_iff.2 (algebraMap Ω (AlgebraicClosure Ω)).injective)
  let ι₀ := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have hOver11 : O.comap (ι₀ : Ω →+* AlgebraicClosure Ω) = placeRing w := hO
  have hc' : IsValuationCenter O (ι₀ ∘ y) D := (exists_common_evaluation_bases.centered_comap_iff ι₀ y D).1 (by rw [hOver11]; exact hc)
  obtain ⟨K, _, _, ρ, r1, r2, hRhoEq, hKSpec2⟩ := BoundContext.D.exists_residue_field_map O hc'.1
  have := hKSpec2 inferInstance
  obtain ⟨r, hr⟩ : ∃ r : AlgebraicClosure Ω → K, ∀ a (ha : a ∈ O), r a = ρ ⟨a, ha⟩ :=
    ⟨fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun a ha => dite_eq_left ha⟩
  have hm : ∀ a : placeRing w, ((ι₀ : Ω →+* AlgebraicClosure Ω).comp (placeRing w).subtype) a ∈ O := fun a => hOver11.ge a.2
  obtain ⟨j, hj⟩ : ∃ j : ControlData w →ₐ[k] K, j ∘ reduce2 w ∘ y = r ∘ ι₀ ∘ y := by
    let j₀ : ControlData w →+* K := Ideal.Quotient.lift (IsLocalRing.maximalIdeal (placeRing w)) (ρ.comp (RingHom.codRestrict _ O hm))
      fun a ha => (hRhoEq _).2 ((exists_common_evaluation_bases.comap_valuation_lt_one_iff2 (ι₀ : Ω →+* AlgebraicClosure Ω) (a : Ω)).1 (by
        rw [hOver11]; exact ((placeRing w).valuation_lt_one_iff a).1 ha))
    have hResidue : ∀ a (ha : a ∈ placeRing w), j₀ (IsLocalRing.residue (placeRing w) ⟨a, ha⟩) = r (ι₀ a) := fun a ha =>
      (hr (ι₀ a) (hm ⟨a, ha⟩)).symm
    refine ⟨⟨j₀, fun c => (hResidue _ (algebra_map_mem_place_ring w c)).trans ?_⟩, funext fun i => ?_⟩
    · rw [ι₀.commutes, hr _ (hc'.1 c), r2]
    · have e : reduce2 w (y i) = IsLocalRing.residue (placeRing w) ⟨y i, hc.2.1 i⟩ := dite_eq_left (hc.2.1 i)
      exact (congrArg j₀ e).trans (hResidue _ _)
  obtain ⟨c1, c2⟩ := S.loc_gp_algClosed hS ((exists_common_evaluation_bases.defect_ideal_le_comp ι₀ y).trans hy) hD.2.1 hc' h (exists_common_evaluation_bases.is_reduction_of_ring_hom hc'.1 ρ r2 hRhoEq hr)
    fun b => by obtain ⟨a, rfl⟩ := r1 b; exact ⟨a, a.2, hr a a.2⟩
  have hFixedRange : S.kerFixedField (S.map_mem2^[l] (reduce2 w ∘ y)) = ψ.fieldRange := by
    rw [((exists_common_evaluation_bases.is_reduction_residue_map w).map_mem2 hc.1 S hc.2.1 l).1, show reduce2 w ∘ S.map_mem2^[l] y = ψ ∘ reduce2 v ∘ exists_common_evaluation_bases.dropUnit k (S.map_mem2^[l] y) from
      funext fun i => (hψ (exists_common_evaluation_bases.dropUnit k (S.map_mem2^[l] y) i)).symm, S.algHom_on, AlgHom.fieldRange_eq_map]
    exact congrArg (IntermediateField.map ψ) hReduce
  rw [← hj, exists_common_evaluation_bases.iterate_map_comp_alg_hom S j, S.algHom_on j, S.algHom_on j, relfinrank_map_map, hFixedRange, show S.kerFixedField (reduce2 w ∘ y) = ⊤ from hReduceW,
    relfinrank_top_right] at c1 c2
  have hBoundCtx := BoundContext.D.ncard_embeddings_eq_ramification_mul_degree O v (by
    rw [IsScalarTower.algebraMap_eq _ Ω (AlgebraicClosure Ω), ← ValuationSubring.comap_comap, hO, hvw]) w e₀ hl ψ hψ
  refine Nat.eq_of_mul_eq_mul_right c1 (hBoundCtx.symm.trans (Eq.trans ?_ c2))
  refine Set.ncard_congr (fun σ _ => σ.restrictScalars k ∘ y) (fun σ hσ => ⟨((exists_common_evaluation_bases.defect_ideal_le_comp _ y).trans hy).ge, ?_, ?_⟩)
    (fun σ σ' _ _ e => AlgHom.ext fun a => exists_common_evaluation_bases.eq_on_approxClosure (σ.restrictScalars k) (σ'.restrictScalars k) e a (ht.ge mem_top))
    fun y' hy' => ?_
  · rw [exists_common_evaluation_bases.iterate_map_comp_alg_hom, exists_common_evaluation_bases.iterate_map_comp_alg_hom]
    exact funext fun i => (σ.commutes (exists_common_evaluation_bases.dropUnit k (S.map_mem2^[l] y) i)).trans (IsScalarTower.algebraMap_apply _ Ω _ _)
  · have e : O.comap (σ.restrictScalars k : Ω →+* AlgebraicClosure Ω) = placeRing w := hσ
    exact (exists_common_evaluation_bases.centered_comap_iff _ y D).1 (by rw [e]; exact hc)
  · have hGenPos2 : S.GeneralPosition2 (ι₀ ∘ y) := (exists_common_evaluation_bases.defect_ideal_le_comp ι₀ y).trans hy
    have g1 : S.GeneralPosition2 y' := (S.on_map_iterate hy'.1 l).2.1 (by rw [hy'.2.1]; exact (S.on_map_iterate hGenPos2.ge l).2.2 hGenPos2)
    obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real (k := k) (hGenPos2.trans g1.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[k] AlgebraicClosure Ω, φ ∘ y = y' := ⟨τ.toAlgHom.comp ι₀, hτ⟩
    have g2 : φ ∘ S.map_mem2^[l] y = ι₀ ∘ S.map_mem2^[l] y := by rw [← exists_common_evaluation_bases.iterate_map_comp_alg_hom, ← exists_common_evaluation_bases.iterate_map_comp_alg_hom, hφ, hy'.2.1]
    refine ⟨⟨(φ : Ω →+* AlgebraicClosure Ω), fun a => (exists_common_evaluation_bases.eq_on_approxClosure φ ι₀ g2 a a.2).trans
      (IsScalarTower.algebraMap_apply _ Ω _ a).symm⟩, ?_, hφ⟩
    have hFieldEq := (S.gp_field_eq hy ht hD ((exists_common_evaluation_bases.centered_comap_iff φ y D).2 (by rw [hφ]; exact hy'.2.2))).2
    exact SetLike.ext fun a => (hFieldEq a).trans (lw a).symm
theorem loc_gp_valuation {l e : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition2 y) {O : ValuationSubring Ω} {D} (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O y D)
    (h : S.Loc l D e) : ∃ u ∈ S.kerFixedField y, O.valuation u < 1 ∧ u ≠ 0 ∧
      (∀ a ∈ S.kerFixedField y, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ n) ∧
      (∀ a ∈ S.kerFixedField (S.map_mem2^[l] y), a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation u ^ (e * n)) ∧
      ∃ a ∈ S.kerFixedField (S.map_mem2^[l] y), O.valuation a = O.valuation u ^ e := by
  obtain ⟨L, _, _, φ, y, rfl, ht⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : L →ₐ[k] Ω) (y' : S.ι → L),
      y = φ ∘ y' ∧ S.kerFixedField y' = ⊤ := ⟨adjoin k (Set.range y), _, _, (adjoin k (Set.range y)).val, exists_common_evaluation_bases.dropUnit k y, rfl, exists_common_evaluation_bases.adjoin_range_drop_unit_eq_top y⟩
  replace hy : S.GeneralPosition2 y := (exists_common_evaluation_bases.defect_ideal_le_comp φ y).symm.trans hy
  replace hc := (exists_common_evaluation_bases.centered_comap_iff φ y D).2 hc
  obtain ⟨w, hw⟩ := (S.gp_field_eq hy ht hD hc).1
  have := (S.on_field_eq hS hy.ge ht l).1
  obtain ⟨⟨v, e₀⟩, hl, -⟩ := exists_range_eq_approxClosure (S.kerFixedField (S.map_mem2^[l] y)).val (by
    rw [growthRate, fieldRange_val]; exact Module.finrank_pos) w
  obtain rfl : e₀ = e := S.loc_gp_iterate hS hy ht hD (by rw [hw]; exact hc) h hl
  have le : ∀ a b, w.val a ≤ w.val b → O.valuation (φ a) ≤ O.valuation (φ b) := fun a b hab =>
    (exists_common_evaluation_bases.comap_valuation_le_iff16 (φ : L →+* Ω) a b).1 (by rw [← hw]; exact (w.val.isEquiv_valuation_valuationSubring a b).1 hab)
  have key : ∀ a, a ≠ 0 → O.valuation (φ a) = O.valuation (φ w.uniformizer) ^ w.ord2 a := fun a ha => by
    have e : w.val a = w.val (w.uniformizer ^ w.ord2 a) := by
      rw [w.val_eq_measure ha, w.val_eq_measure (zpow_ne_zero _ w.uniformizer_ne_zero3), w.order_zpow2, w.ord_uniformizer, mul_one]
    rw [← map_zpow₀, ← map_zpow₀]
    exact le_antisymm (le _ _ e.le) (le _ _ e.ge)
  rw [exists_common_evaluation_bases.iterate_map_comp_alg_hom, S.algHom_on, S.algHom_on, ht]
  refine ⟨φ w.uniformizer, ⟨_, mem_top, rfl⟩, (exists_common_evaluation_bases.comap_valuation_lt_one_iff2 (φ : L →+* Ω) _).1 (by
    rw [← hw]; exact (exists_common_evaluation_bases.place_ring_valuation_lt_one_iff w).2 (w.ordGe_one_iff.1 w.val_uniformizer.le)), (map_ne_zero φ).2 w.uniformizer_ne_zero3, ?_, ?_,
    φ v.uniformizer, ⟨_, v.uniformizer.2, rfl⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ ha
    exact ⟨_, key a ((map_ne_zero φ).1 ha)⟩
  · rintro _ ⟨a, ha', rfl⟩ ha
    exact ⟨v.ord2 ⟨a, ha'⟩, (key a ((map_ne_zero φ).1 ha)).trans (congrArg _ (hl.2 ⟨a, ha'⟩))⟩
  · have e1 : w.ord2 v.uniformizer = e₀ * v.ord2 v.uniformizer := hl.2 v.uniformizer
    rw [key _ fun e => v.uniformizer_ne_zero3 (Subtype.ext e), e1, v.ord_uniformizer, mul_one, zpow_natCast]

theorem finite_nonLocal_divisors : {D | S.IsPrimeDivisor D ∧ S.IsRamified2 D}.Finite := by
  obtain ⟨Δ, hΔ, -, hIntegral77, -⟩ := S.exists_generic_fiber_control hS
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.exists_restricted_action
  have hPushEq3 : S.push S.I = S.I := by
    have h1 := S.defectIdeal_map_eq_push y
    have h2 : S.GeneralPosition2 (S.map_mem2 y) := (S.generalPosition_map hy.ge).2 hy
    rw [hy] at h1
    rw [← h1]
    exact h2
  have hg : bind₁ S.F Δ ∉ S.I := by
    intro h
    have h' : Δ ∈ S.push S.I := Ideal.mem_comap.2 h
    rw [hPushEq3] at h'
    exact hΔ h'
  refine (S.finite_divisors_containing hg).subset ?_
  rintro D ⟨hD, hc⟩
  exact ⟨hD, Ideal.mem_comap.1 (hIntegral77 D hD.1 hD.2.1 hc)⟩
omit hS in
theorem isDivisor_pushIter {D : Ideal S.R} (h : S.IsPrimeDivisor D) (j : ℕ) : S.IsPrimeDivisor (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.push_isPrime ih.1 ih.2.1).2 ih

omit hS in
theorem exists_divisor_preimage {D : Ideal S.R} (h : S.IsPrimeDivisor D) : ∃ D', S.IsPrimeDivisor D' ∧ S.push D' = D := by
  obtain ⟨K, _, _, _, z, hz⟩ := BoundContext.D.trivialAbelianVariety (k := k) h.1
  have hOnZ : S.On2 z := by unfold On2; rw [hz]; exact h.2.1
  obtain ⟨y, hy, rfl⟩ := S.jet_block_map_eq_top hOnZ
  have hp : (defectIdeal k y).IsPrime := by unfold defectIdeal; exact RingHom.ker_isPrime _
  refine ⟨defectIdeal k y, ?_, ?_⟩
  · exact (S.push_isPrime hp hy).1 (by rw [← S.defectIdeal_map_eq_push y, hz]; exact h)
  · rw [← S.defectIdeal_map_eq_push y, hz]

omit hS in
theorem finitePreimages_iff {D : Ideal S.R} (h : S.IsPrimeDivisor D) :
    S.IsExceptional D ↔ ∃ π, 0 < π ∧ ∀ D', S.IsPrimeDivisor D' → (S.push^[π] D' = D ↔ D' = D) := by
  constructor
  · intro hE
    set B : Set (Ideal S.R) := {D' | S.IsPrimeDivisor D' ∧ ∃ j, S.push^[j] D' = D} with hB
    have hfin : B.Finite := hE
    have : Finite B := hfin.to_subtype
    have hpre : ∀ x : B, ∃ y : B, S.push y.1 = x.1 := by
      rintro ⟨x, hx, j, hj⟩
      obtain ⟨y, hy, hyx⟩ := S.exists_divisor_preimage hx
      exact ⟨⟨y, hy, j + 1, by rw [Function.iterate_succ_apply, hyx, hj]⟩, hyx⟩
    choose g hg using hpre
    have ginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hg a, ← hg b, hab])
    have hSurjG := Finite.injective_iff_surjective.1 ginj
    have hclosed : ∀ x : B, S.push x.1 ∈ B := by
      intro x
      obtain ⟨y, rfl⟩ := hSurjG x
      rw [hg]
      exact y.2
    obtain ⟨f, hf⟩ : ∃ f : B → B, ∀ x, (f x).1 = S.push x.1 :=
      ⟨fun x => ⟨_, hclosed x⟩, fun _ => rfl⟩
    have finj : Function.Injective f := by
      intro a b hab
      obtain ⟨a', rfl⟩ := hSurjG a
      obtain ⟨b', rfl⟩ := hSurjG b
      have h1 := congrArg Subtype.val hab
      rw [hf, hf, hg, hg] at h1
      rw [Subtype.ext h1]
    have hSurj := Finite.injective_iff_surjective.1 finj
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm B, ⇑σ = f := ⟨Equiv.ofBijective f ⟨finj, hSurj⟩, rfl⟩
    have hValEq14 : ∀ n (x : B), ((f^[n]) x).1 = S.push^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    have key : ∀ x : B, S.push^[orderOf σ] x.1 = x.1 := by
      intro x
      rw [← hValEq14, ← hσ, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨orderOf σ, orderOf_pos σ, fun D' hD' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · have h2 : S.push^[orderOf σ] D' = D' := key ⟨D', hD', _, h'⟩
      exact h2.symm.trans h'
    · rw [h']
      exact key ⟨D, h, 0, rfl⟩
  · rintro ⟨π, hπ, hD⟩
    have hper : Function.IsPeriodicPt S.push π D := (hD D h).2 rfl
    have h1 : ∀ q D', S.IsPrimeDivisor D' → S.push^[q * π] D' = D → D' = D := by
      intro q
      induction q with
      | zero => intro D' _ h'; simpa using h'
      | succ q ih =>
        intro D' hD' h'
        have h3 : S.push^[q * π] (S.push^[π] D') = D := by
          rw [← Function.iterate_add_apply]
          rw [show (q + 1) * π = q * π + π by ring] at h'
          exact h'
        exact (hD D' hD').1 (ih _ (S.isDivisor_pushIter hD' π) h3)
    have h2 : ∀ r D', S.IsPrimeDivisor D' → ∃ D'', S.IsPrimeDivisor D'' ∧ S.push^[r] D'' = D' := by
      intro r
      induction r with
      | zero => intro D' hD'; exact ⟨D', hD', rfl⟩
      | succ r ih =>
        intro D' hD'
        obtain ⟨E, hE, hRenamed⟩ := ih D' hD'
        obtain ⟨F, hF, rfl⟩ := S.exists_divisor_preimage hE
        exact ⟨F, hF, by rw [Function.iterate_succ_apply]; exact hRenamed⟩
    apply Set.Finite.subset (Set.finite_range (fun r : Fin π => S.push^[r] D))
    rintro D' ⟨hD', j, hj⟩
    obtain ⟨E, hE, hRenamed⟩ := h2 (j * π - j) D' hD'
    have hJLe : j ≤ j * π := Nat.le_mul_of_pos_right _ hπ
    have h4 : S.push^[j * π] E = D := by
      rw [show j * π = j + (j * π - j) by omega, Function.iterate_add_apply, hRenamed, hj]
    have hLeD2 : E = D := h1 j E hE h4
    refine ⟨⟨(j * π - j) % π, Nat.mod_lt _ hπ⟩, ?_⟩
    show S.push^[(j * π - j) % π] D = D'
    rw [hper.iterate_mod_apply, ← hLeD2, hRenamed]
omit [IsAlgClosed k] hS in
theorem trdeg_adjoin_bot_eq3 (s : Set Ω) : translateWitt (⊥ : IntermediateField k Ω) s = translateWitt k s := by
  unfold translateWitt
  have h0 : Algebra.trdeg k (⊥ : IntermediateField k Ω) = 0 := by
    rw [trdeg_eq_zero_iff]; infer_instance
  have : FaithfulSMul (⊥ : IntermediateField k Ω) (adjoin (⊥ : IntermediateField k Ω) s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq k (⊥ : IntermediateField k Ω) (A := adjoin (⊥ : IntermediateField k Ω) s)
  rw [h0, zero_add] at h1
  rw [h1]
  have h2 : (adjoin (⊥ : IntermediateField k Ω) s).restrictScalars k = adjoin k s := by
    rw [restrictScalars_adjoin]
    refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin k s)))
      (adjoin.mono _ _ _ Set.subset_union_right)
    intro x hx
    exact (bot_le : (⊥ : IntermediateField k Ω) ≤ adjoin k s) hx
  rw [← h2]
  rfl



omit hS in
theorem defectIdeal_iterate (l : ℕ) (y : S.ι → Ω) :
    defectIdeal k (S.map_mem2^[l] y) = S.push^[l] (defectIdeal k y) := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, ih, S.defectIdeal_map_eq_push, Function.iterate_succ_apply]

omit hS [IsAlgClosed k] in
theorem algEquiv_on {Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω') (l : ℕ)
    (y : S.ι → Ω) : S.map_mem2^[l] (τ ∘ y) = τ ∘ S.map_mem2^[l] y := by
  induction l generalizing y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    show aeval (τ ∘ y) (S.F i) = τ (aeval y (S.F i))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl

omit hS [IsAlgClosed k] in
theorem algEquiv_family {ι Ω' : Type} [Field Ω'] [Algebra k Ω'] (τ : Ω →ₐ[k] Ω')
    (y : ι → Ω) : defectIdeal k (τ ∘ y) = defectIdeal k y := by
  ext P
  simp only [defectIdeal, RingHom.mem_ker]
  rw [show aeval (⇑τ ∘ y) P = τ (aeval y P) by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl]
  exact map_eq_zero_iff τ τ.toRingHom.injective

omit hS in
theorem periodic_divisor_algClosed [IsAlgClosed Ω] {D : Ideal S.R} {π : ℕ} (hπ : S.push^[π] D = D)
    {z : S.ι → Ω} (hz : defectIdeal k z = D) : ∃ y, defectIdeal k y = D ∧ S.map_mem2^[π] y = z := by
  obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real (y := S.map_mem2^[π] z) (y' := z)
    (by rw [S.defectIdeal_iterate, hz, hπ])
  refine ⟨(τ : Ω →ₐ[k] Ω) ∘ z, ?_, ?_⟩
  · rw [algEquiv_family, hz]
  · rw [S.algEquiv_on]
    exact hτ

theorem divisor_algClosed_point [IsAlgClosed Ω] {D : Ideal S.R} (h : S.IsPrimeDivisor D) {π : ℕ}
    (hπ : S.push^[π] D = D) {z : S.ι → Ω} (hz : defectIdeal k z = D) :
    {y | defectIdeal k y = D ∧ S.map_mem2^[π] y = z}.ncard * S.d ^ π = S.d ^ (π * S.n) := by
  obtain ⟨hyPos, hGenSpec2, hGenEq2⟩ := S.periodic_divisor_algClosed hπ hz
  have hOn : S.On2 hyPos := by
    show S.I ≤ defectIdeal k hyPos
    rw [hGenSpec2]; exact h.2.1
  have hc := S.ncard_separable_orbit_eq_finrank hS hOn π
  rw [hGenSpec2, hGenEq2] at hc
  rw [hc]
  have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (by rw [h.2.2]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
  have hmn : m + 1 = S.n := by
    have := h.2.2
    rw [hm] at this
    exact_mod_cast this
  have hTransDegEq : translateWitt (⊥ : IntermediateField k Ω) (Set.range hyPos) = (m : Cardinal) := by
    rw [trdeg_adjoin_bot_eq3, BoundContext.D.trdeg_eq_of_generators, hGenSpec2, hm]
  have hIterBound := S.degree_pos_of_on ⊥ hOn hTransDegEq π
  rw [hGenEq2, bot_sup_eq, bot_sup_eq] at hIterBound
  have hDegreeEq12 : S.degree4 ⊥ z = S.degree4 ⊥ hyPos := S.degree_bot_eq_of_defect_ideal_eq (hz.trans hGenSpec2.symm)
  rw [hDegreeEq12] at hIterBound
  have hr := Nat.eq_of_mul_eq_mul_right (S.degree_iterate_le ⊥ hOn) hIterBound
  rw [hr, ← pow_add, ← hmn]
  ring_nf


omit hS [IsAlgClosed k] in
theorem aeval_mem_adjoin6 (x : S.ι → Ω) (P : S.R) : aeval x P ∈ S.kerFixedField x := by
  apply IntermediateField.algebra_adjoin_le_adjoin k (Set.range x)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

omit hS [IsAlgClosed k] in
theorem adjoin_mapIter_le (l : ℕ) (y : S.ι → Ω) : S.kerFixedField (S.map_mem2^[l] y) ≤ S.kerFixedField y := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    rw [kerFixedField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact aeval_mem_adjoin6 S _ _

omit hS in
theorem mapIter_on {y : S.ι → Ω} (hy : S.On2 y) (l : ℕ) : S.On2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.map_mem2

omit hS in
theorem gp_mapIter {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (l : ℕ) : S.GeneralPosition2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.generalPosition_map (mapIter_on S (le_of_eq hy.symm) l)).2 ih

omit hS in
theorem trdeg_quotient_eq_n : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω', _, _, y, hy, -⟩ := S.exists_restricted_action
  rw [← hy, ← BoundContext.D.trdeg_eq_of_generators]
  exact (S.generalPosition_iff (le_of_eq hy.symm)).1 hy

omit hS in
theorem on_divisor {y : S.ι → Ω} (hy : S.On2 y) {D : Ideal S.R} (h : S.IsPrimeDivisor D) {l : ℕ}
    (hl : defectIdeal k (S.map_mem2^[l] y) = D) : S.IsPrimeDivisor (defectIdeal k y) := by
  refine ⟨by unfold defectIdeal; exact RingHom.ker_isPrime _, hy, ?_⟩
  have hD := h.2.2
  rw [← hl, ← BoundContext.D.trdeg_eq_of_generators] at hD
  rw [← BoundContext.D.trdeg_eq_of_generators]
  have h1 : translateWitt k (Set.range (S.map_mem2^[l] y)) ≤ translateWitt k (Set.range y) :=
    trdeg_le_of_injective (IntermediateField.inclusion (adjoin_mapIter_le S l y))
      (IntermediateField.inclusion_injective _)
  have h2 : translateWitt k (Set.range y) ≤ S.n := by
    rw [BoundContext.D.trdeg_eq_of_generators, ← trdeg_quotient_eq_n S]
    refine trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hy) ?_
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : translateWitt k (Set.range y) ≠ S.n := by
    intro he
    have hg := gp_mapIter S ((S.generalPosition_iff hy).2 he) l
    rw [BoundContext.D.trdeg_eq_of_generators, hg, trdeg_quotient_eq_n S] at hD
    norm_cast at hD
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, translateWitt k (Set.range y) = m :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, translateWitt k (Set.range (S.map_mem2^[l] y)) = j :=
    Cardinal.lt_aleph0.1 (lt_of_le_of_lt (h1.trans h2) (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1 h2 h3 ⊢
  rw [hj] at h1 hD
  norm_cast at h1 h2 h3 hD ⊢
  omega

theorem iterate_preimage_exists [IsAlgClosed Ω] (l : ℕ) {z : S.ι → Ω} (hz : S.On2 z) :
    ∃ f : (S.ι → Ω) → ℕ, ∑ y ∈ (S.finite_iterate_fiber2 l z).toFinset, f y = S.d ^ (l * S.n) ∧
      ∀ y, S.On2 y → 0 < f y ∧ ∀ e', S.Loc l (defectIdeal k y) e' → e' = f y := by
  classical
  have hp : ∀ y : S.ι → Ω, (defectIdeal k y).IsPrime := fun y => RingHom.ker_isPrime _
  let f : (S.ι → Ω) → ℕ := fun y =>
    if hy : S.On2 y then (S.exists_unique_bounded_local_degree hS l (hp y) hy).choose else 0
  have hf : ∀ y (hy : S.On2 y), f y = (S.exists_unique_bounded_local_degree hS l (hp y) hy).choose := fun y hy => dif_pos hy
  obtain ⟨χ, hm, hd, hχ⟩ := S.exists_monic_annihilator2 hS l 0
  have hc := hχ Ω z f hz fun y hy _ => by
    rw [hf y hy]; exact (S.exists_unique_bounded_local_degree hS l (hp y) hy).choose_spec.2.2.1
  refine ⟨f, ?_, fun y hy => ?_⟩
  · have h2 := congrArg Polynomial.natDegree hc
    rw [hm.natDegree_map, hd, Polynomial.natDegree_prod_of_monic] at h2
    · rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    · intro y _
      exact (Polynomial.monic_X_sub_C _).pow _
  · rw [hf y hy]
    exact ⟨(S.exists_unique_bounded_local_degree hS l (hp y) hy).choose_spec.1,
      (S.exists_unique_bounded_local_degree hS l (hp y) hy).choose_spec.2.2.2⟩

theorem divisor_point_exists [IsAlgClosed Ω] {D : Ideal S.R} (h : S.IsPrimeDivisor D) {π e : ℕ}
    (hπ : S.push^[π] D = D) (he : S.Loc π D e) {z : S.ι → Ω} (hz : defectIdeal k z = D) :
    ∃ c r : ℕ, 0 < c ∧ c * S.d ^ π = S.d ^ (π * S.n) ∧ e * c + r = S.d ^ (π * S.n) ∧
      (r = 0 ↔ ∀ y, S.On2 y → S.map_mem2^[π] y = z → defectIdeal k y = D) := by
  classical
  have hOn : S.On2 z := show S.I ≤ defectIdeal k z by rw [hz]; exact h.2.1
  obtain ⟨f, hsum, hf⟩ := S.iterate_preimage_exists hS π hOn
  have hcard := S.divisor_algClosed_point hS h hπ hz
  set T := (S.finite_iterate_fiber2 π z).toFinset
  have hT : ∀ y, y ∈ T ↔ S.On2 y ∧ S.map_mem2^[π] y = z := fun y => Set.Finite.mem_toFinset _
  have hFilterEq : ((T.filter fun y => defectIdeal k y = D : Finset _) : Set (S.ι → Ω)) =
      {y | defectIdeal k y = D ∧ S.map_mem2^[π] y = z} := by
    ext y
    simp only [Finset.coe_filter, hT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨show S.I ≤ defectIdeal k y by rw [h3]; exact h.2.1, h2⟩, h3⟩
  have hpos : 0 < S.d ^ (π * S.n) := pow_pos (by have := S.two_le; omega) _
  refine ⟨(T.filter fun y => defectIdeal k y = D).card, ∑ y ∈ T.filter (fun y => ¬ defectIdeal k y = D), f y,
    ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, hFilterEq]
    rcases Nat.eq_zero_or_pos {y | defectIdeal k y = D ∧ S.map_mem2^[π] y = z}.ncard with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← Set.ncard_coe_finset, hFilterEq, hcard]
  · rw [← hsum, ← Finset.sum_filter_add_sum_filter_not T (fun y => defectIdeal k y = D)]
    congr 1
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter, hT] at hy
    exact (hf y hy.1.1).2 e (hy.2 ▸ he)
  · rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h0 y hy hyz
      by_contra hNonzero
      have := h0 y (by rw [Finset.mem_filter, hT]; exact ⟨⟨hy, hyz⟩, hNonzero⟩)
      have := (hf y hy).1
      omega
    · intro imported_bound_spec y hy
      rw [Finset.mem_filter, hT] at hy
      exact absurd (imported_bound_spec y hy.1.1 hy.1.2) hy.2

theorem periodic_divisor_loc {D : Ideal S.R} (h : S.IsPrimeDivisor D) {π e : ℕ} (hπ : S.push^[π] D = D) (he : S.Loc π D e) :
    e ≤ S.d ^ π ∧ (e = S.d ^ π ↔ ∀ D', S.IsPrimeDivisor D' → S.push^[π] D' = D → D' = D) := by
  obtain ⟨K, _, _, _, z, hz⟩ := BoundContext.D.trivialAbelianVariety (k := k) h.1
  obtain ⟨c, r, hc, hcd, hs, hr⟩ := S.divisor_point_exists hS h hπ he hz
  refine ⟨?_, ⟨fun hed D' hD' hPushEq3 => ?_, fun imported_bound_spec => ?_⟩⟩
  · refine Nat.le_of_mul_le_mul_right ?_ hc
    rw [mul_comm (S.d ^ π), hcd, ← hs]
    exact Nat.le_add_right _ _
  · by_contra hNonzero
    obtain ⟨K', _, _, _, w, hw⟩ := BoundContext.D.trivialAbelianVariety (k := k) hD'.1
    have hz' : defectIdeal k (S.map_mem2^[π] w) = D := by rw [S.defectIdeal_iterate, hw, hPushEq3]
    obtain ⟨c', r', hc', hRSpec, hs', hr'⟩ := S.divisor_point_exists hS h hπ he hz'
    have hr0 : r' ≠ 0 := fun h0 => hNonzero (hw ▸ hr'.1 h0 w
      (show S.I ≤ defectIdeal k w by rw [hw]; exact hD'.2.1) rfl)
    rw [hed] at hs'
    rw [mul_comm] at hRSpec
    omega
  · have : r = 0 := hr.2 fun y hy hyz => by
      have hl : defectIdeal k (S.map_mem2^[π] y) = D := by rw [hyz, hz]
      exact imported_bound_spec _ (S.on_divisor hy h hl) (by rw [← S.defectIdeal_iterate, hl])
    rw [this, add_zero, ← hcd] at hs
    exact Nat.eq_of_mul_eq_mul_right hc (hs.trans (mul_comm _ _))
theorem not_loc_iterate {D : Ideal S.R} (l : ℕ) (hc : ∀ j ≤ l, ¬ S.IsRamified2 (S.push^[j] D)) :
    S.Loc (l + 1) D 1 := by
  induction l with
  | zero => simpa [IsRamified2] using hc 0 le_rfl
  | succ l ih =>
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : S.Loc 1 (S.push^[l + 1] D) 1 := by
      have := hc (l + 1) le_rfl
      simpa [IsRamified2] using this
    simpa using S.loc_mono hS h1 h2

omit hS in
theorem isDivisor_iterate {D : Ideal S.R} (hD : S.IsPrimeDivisor D) (j : ℕ) : S.IsPrimeDivisor (S.push^[j] D) := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, -⟩ := id ih
    exact (S.push_isPrime h1 h2).2 ih

theorem finitePreimages_push {D : Ideal S.R} (hD : S.IsPrimeDivisor D) (hE : S.IsExceptional D) :
    ∃ π, 0 < π ∧ S.push^[π] D = D ∧ ∃ j < π, S.IsRamified2 (S.push^[j] D) := by
  obtain ⟨π, hπ, h⟩ := (S.finitePreimages_iff hD).1 hE
  have hper : S.push^[π] D = D := (h D hD).2 rfl
  refine ⟨π, hπ, hper, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hP, hI, -⟩ := id hD
  obtain ⟨e, -, -, hl, hu⟩ := S.exists_unique_bounded_local_degree hS π hP hI
  have hExtension26 := (S.periodic_divisor_loc hS hD hper hl).2.2 (fun D' hD' h' => (h D' hD').1 h')
  have h1 : S.Loc π D 1 := by
    obtain ⟨l, rfl⟩ : ∃ l, π = l + 1 := ⟨π - 1, by omega⟩
    exact S.not_loc_iterate hS l (fun j hj => hno j (by omega))
  have he := hu 1 h1
  subst he
  have hd : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  rw [← hExtension26] at hd
  exact lt_irrefl 1 hd

theorem finite_divisors_finitePreimages : {D | S.IsPrimeDivisor D ∧ S.IsExceptional D}.Finite := by
  refine ((S.finite_nonLocal_divisors hS).biUnion fun c _ =>
    (Set.finite_Iio (Function.minimalPeriod S.push c)).image fun i => S.push^[i] c).subset ?_
  rintro D ⟨hD, hE⟩
  obtain ⟨π, hπ, hper, j, hj, hc⟩ := S.finitePreimages_push hS hD hE
  have hcp : Function.IsPeriodicPt S.push π (S.push^[j] D) := by
    show S.push^[π] (S.push^[j] D) = S.push^[j] D
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmp := hcp.minimalPeriod_pos hπ
  refine Set.mem_biUnion (x := S.push^[j] D) ⟨S.isDivisor_iterate hD j, hc⟩
    ⟨(π - j) % Function.minimalPeriod S.push (S.push^[j] D), Nat.mod_lt _ hmp, ?_⟩
  show S.push^[(π - j) % Function.minimalPeriod S.push (S.push^[j] D)] (S.push^[j] D) = D
  rw [Function.iterate_mod_minimalPeriod_eq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le, hper]
theorem finitePreimages_push_of {D : Ideal S.R} (h : S.IsPrimeDivisor D) : S.IsExceptional (S.push D) ↔ S.IsExceptional D := by
  constructor
  · intro hE
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  · intro hE
    obtain ⟨π, hπ, H⟩ := (S.finitePreimages_iff h).1 hE
    have hper : S.push^[π] D = D := (H D h).2 rfl
    refine hE.subset ?_
    rintro D' ⟨hD', j, hj⟩
    refine ⟨hD', (π - 1) + j, ?_⟩
    have hπ' : π - 1 + 1 = π := Nat.sub_add_cancel hπ
    rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hπ', hper]
omit hS in
theorem isDivisor_pushIter_of {D : Ideal S.R} (h : S.IsPrimeDivisor D) (j : ℕ) : S.IsPrimeDivisor (S.push^[j] D) := by
  induction j with
  | zero => simpa only [Function.iterate_zero, id] using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (S.push_isPrime ih.1 ih.2.1).2 ih
theorem gridBoundary_divisor {D : Ideal S.R} (h : S.IsPrimeDivisor D) (hf : S.GridBoundary (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) D) :
    ¬ S.IsExceptional D := by
  intro hE
  obtain ⟨π, hπ, hu⟩ := (S.finitePreimages_iff h).1 hE
  have hfix : S.push^[π] D = D := (hu D h).2 rfl
  have hnc : ∀ j, j < π → S.Loc 1 (S.push^[j] D) 1 := by
    intro j hj
    by_contra hc
    apply hf (π - j - 1) (S.push (S.push^[j] D)) ⟨_, ⟨S.isDivisor_pushIter_of h j, hc⟩, rfl⟩
    rw [← Function.iterate_succ_apply' S.push j D, ← Function.iterate_add_apply]
    rw [show π - j - 1 + (j + 1) = π by omega, hfix]
  have hloc : ∀ m, 1 ≤ m → m ≤ π → S.Loc m D 1 := by
    intro m h1 hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have h0 := hnc 0 (by omega)
        simpa only [Function.iterate_zero, id] using h0
      · have h2 := S.loc_mono hS (ih hm0 (by omega)) (hnc m (by omega))
        rwa [one_mul] at h2
  have h1 : 1 = S.d ^ π :=
    (S.periodic_divisor_loc hS h hfix (hloc π hπ le_rfl)).2.2 (fun D' hD' hp => (hu D' hD').1 hp)
  have h2 : 1 < S.d ^ π := Nat.one_lt_pow (by omega) (by have := S.two_le; omega)
  omega
omit hS in
theorem domain_injective {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsIntegrallyClosed A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f)
    (hi : f.IsIntegral) {p : Ideal A} [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] (hle : p ≤ Q.comap f) : ∃ P ≤ Q, P.IsPrime ∧ P.comap f = p := by
  let _ := f.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hf
  have : Algebra.IsIntegral A B := ⟨hi⟩
  obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hle
  exact ⟨P, hPQ, hP, hlo.over.symm⟩

omit hS in
theorem push_ideal_eq : S.push S.I = S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.exists_restricted_action
  have hOn : S.On2 y := hy.ge
  have h := (S.generalPosition_map hOn).mpr hy
  unfold GeneralPosition2 at h
  rwa [S.defectIdeal_map_eq_push, hy] at h

omit hS in
theorem quotientEndo_ext (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h : a ∈ S.push S.I := hx
  rwa [S.push_ideal_eq] at h

omit hS in
theorem quotientEndo_eq (φ : S.R ⧸ S.I →ₐ[k] S.R ⧸ S.I)
    (hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a)) :
    φ.toRingHom.IsIntegral := by
  have := S.prime
  let ι : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) :=
    IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  have hι : Function.Injective ι := IsFractionRing.injective (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => ι (Ideal.Quotient.mk S.I (X i))
  have hy : ∀ P : S.R, aeval y P = ι (Ideal.Quotient.mk S.I P) := by
    intro P
    have h : aeval y = ι.comp (Ideal.Quotient.mkₐ k S.I) :=
      MvPolynomial.algHom_ext (fun i => by simp [y])
    rw [h]
    rfl
  have hOn : S.On2 y := fun P hP => by
    show P ∈ RingHom.ker (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I))
    rw [RingHom.mem_ker, hy, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  have hX : ∀ i, φ.toRingHom.IsIntegralElem (Ideal.Quotient.mk S.I (X i)) := by
    intro i
    obtain ⟨p, hMapMonic4, hp⟩ := S.coord_isIntegral_on hOn i
    let g : (S.R ⧸ S.I) →ₐ[k] FractionRing (S.R ⧸ S.I) := ι.comp φ
    have hT : Algebra.adjoin k (Set.range (S.map_mem2 y)) ≤ g.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Ideal.Quotient.mk S.I (X j), ?_⟩
      show ι (φ _) = aeval y (S.F j)
      rw [hφ, bind₁_X_right, hy]
    have hlift :
        p.map (algebraMap (Algebra.adjoin k (Set.range (S.map_mem2 y))) (FractionRing (S.R ⧸ S.I)))
        ∈ Polynomial.lifts g.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      obtain ⟨b, hb⟩ := hT (p.coeff n).2
      exact ⟨b, hb⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hMapMonic4.map _)
    refine ⟨q, hqm, hι ?_⟩
    rw [map_zero]
    show ι.toRingHom (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk S.I (X i)) q) = 0
    rw [Polynomial.hom_eval₂]
    show Polynomial.eval₂ g.toRingHom (y i) q = 0
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
    exact hp
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk S.I (C c) = φ.toRingHom (Ideal.Quotient.mk S.I (C c)) := by
      show _ = φ _
      rw [hφ, bind₁_C_right]
    rw [h]
    exact φ.toRingHom.isIntegralElem_map
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (hX i)

theorem prime_divisor_le {P : Ideal S.R} (hP : P.IsPrime) (hI : S.I ≤ P) {D} (h : S.IsPrimeDivisor D) (he : S.IsExceptional D) (hle : D ≤ S.push P) :
    ∃ D', S.IsPrimeDivisor D' ∧ S.IsExceptional D' ∧ D' ≤ P := by
  have := S.prime
  have := S.normal
  have := hP
  let φ : (S.R ⧸ S.I) →ₐ[k] (S.R ⧸ S.I) :=
    Ideal.Quotient.liftₐ S.I ((Ideal.Quotient.mkₐ k S.I).comp (bind₁ S.F))
      (fun a ha => by
        show Ideal.Quotient.mk S.I (bind₁ S.F a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (S.maps a ha))
  have hφ : ∀ a, φ (Ideal.Quotient.mk S.I a) = Ideal.Quotient.mk S.I (bind₁ S.F a) := fun a => rfl
  have hinj := S.quotientEndo_ext φ hφ
  have hint := S.quotientEndo_eq φ hφ
  have : (P.map (Ideal.Quotient.mk S.I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : (D.map (Ideal.Quotient.mk S.I)).IsPrime := by
    have := h.1
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact h.2.1)
  have hle' :
      D.map (Ideal.Quotient.mk S.I) ≤ (P.map (Ideal.Quotient.mk S.I)).comap φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show φ (Ideal.Quotient.mk S.I a) ∈ _
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hle ha)
  obtain ⟨Q, hQP, hQ, hQSpec⟩ := domain_injective φ.toRingHom hinj hint _ hle'
  have := hQ
  have hPushEq3 : S.push (Q.comap (Ideal.Quotient.mk S.I)) = D := by
    ext a
    show Ideal.Quotient.mk S.I (bind₁ S.F a) ∈ Q ↔ a ∈ D
    rw [← hφ]
    show Ideal.Quotient.mk S.I a ∈ Q.comap φ.toRingHom ↔ a ∈ D
    rw [hQSpec, Ideal.mem_quotient_iff_mem h.2.1]
  have hIQ : S.I ≤ Q.comap (Ideal.Quotient.mk S.I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hDiv : S.IsPrimeDivisor (Q.comap (Ideal.Quotient.mk S.I)) :=
    (S.push_isPrime (Ideal.comap_isPrime _ Q) hIQ).mp (hPushEq3 ▸ h)
  refine ⟨_, hDiv, (S.finitePreimages_push_of hS hDiv).mp (hPushEq3 ▸ he), fun a ha => ?_⟩
  exact (Ideal.mem_quotient_iff_mem hI).mp (hQP ha)
omit hS in
theorem finset_orbit_count {α : Type} (p : α → α) (K : Finset α) (φ : α → ℕ) (w : α → ℝ) (B Q : ℕ)
    (lam : ℝ)
    (hB : 1 ≤ B) (hOneLeLam3 : 1 ≤ lam) (O : α → Prop) (hO : ∀ y, O y → O (p y)) (hw : ∀ y, 1 ≤ w y)
    (hLiftEq17 : ∀ y, O y → φ y ≤ B) (hPhi2 : ∀ y, O y → y ∉ K → φ y = 1)
    (hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod p y = 0 → (φ y : ℝ) ≤ w y)
    (hQ : ∀ y ∈ K, Function.minimalPeriod p y ≤ Q)
    (hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod p y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod p y), φ (p^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod p y) (i : ℕ) :
    ∀ y, O y → ((∏ t ∈ Finset.range i, φ (p^[t] y) : ℕ) : ℝ) ≤
      (∏ t ∈ Finset.range i, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ i := by
  have hB' : (1 : ℝ) ≤ (B : ℝ) ^ Q := one_le_pow₀ (by exact_mod_cast hB)
  have hW : ∀ (j : ℕ) (z : α), 1 ≤ ∏ t ∈ Finset.range j, w (p^[t] z) := by
    intro j z
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hw _)
  have hIterInv : ∀ (t : ℕ) (z : α), O z → O (p^[t] z) := by
    intro t
    induction t with
    | zero => intro z hz; simpa using hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply']; exact hO _ (ih z hz)
  have key : ∀ (a W upperBound8 : ℝ) (m n : ℕ), a ≤ W * (B : ℝ) ^ Q * lam ^ m → 0 ≤ W → W ≤ upperBound8 → m ≤ n →
      a ≤ upperBound8 * (B : ℝ) ^ Q * lam ^ n := by
    intro a W upperBound8 m n ha hNLe hBound hmn
    refine ha.trans ?_
    have h1 : lam ^ m ≤ lam ^ n := pow_le_pow_right₀ hOneLeLam3 hmn
    have h2 : (0 : ℝ) ≤ (B : ℝ) ^ Q := by positivity
    have h3 : (0 : ℝ) ≤ lam ^ m := by positivity
    calc W * (B : ℝ) ^ Q * lam ^ m ≤ upperBound8 * (B : ℝ) ^ Q * lam ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBound h2) h3
      _ ≤ upperBound8 * (B : ℝ) ^ Q * lam ^ n := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hNLe.trans hBound) h2)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using hB'
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hs : ∀ t, p^[t + 1] y = p^[t] (p y) := fun t => by
    rw [Function.iterate_add_apply, Function.iterate_one]
  by_cases hK : y ∈ K
  · by_cases hm : Function.minimalPeriod p y = 0
    · rw [Finset.prod_range_succ', Finset.prod_range_succ']
      simp only [hs, Function.iterate_zero_apply]
      push_cast
      have h1 := ih j (by omega) (p y) (hO y hy)
      have h2 := hφw y hy hK hm
      have h0 : (0 : ℝ) ≤ (∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j := by
        have := hW j (p y); positivity
      push_cast at h1
      have h3 : (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ) ≤
          ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by
        calc (∏ t ∈ Finset.range j, (φ (p^[t] (p y)) : ℝ)) * (φ y : ℝ)
            ≤ ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * (B : ℝ) ^ Q * lam ^ j) * w y :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) h0
          _ = ((∏ t ∈ Finset.range j, w (p^[t] (p y))) * w y) * (B : ℝ) ^ Q * lam ^ j := by ring
      exact key _ _ _ j (j + 1) h3 (by have := hW j (p y); have := hw y; positivity) le_rfl
        (by omega)
    · have hπ : 0 < Function.minimalPeriod p y := Nat.pos_of_ne_zero hm
      set π := Function.minimalPeriod p y with hPermDef
      have hfix : p^[π] y = y := (Function.isPeriodicPt_minimalPeriod p y).eq
      by_cases hle : π ≤ j + 1
      · obtain ⟨r, hr⟩ : ∃ r, j + 1 = π + r := ⟨j + 1 - π, by omega⟩
        have hshift : ∀ t, p^[π + t] y = p^[t] y := fun t => by
          rw [add_comm, Function.iterate_add_apply, hfix]
        rw [hr, Finset.prod_range_add, Finset.prod_range_add]
        simp only [hshift]
        push_cast
        have h1 := hper y hy hK hπ
        have h2 := ih r (by omega) y hy
        push_cast at h1 h2
        have hr0 : (0 : ℝ) ≤ ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) := by positivity
        have hWr := hW r y
        have hWPi := hW π y
        have h3 : (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) *
            ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ) ≤
            (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by
          calc (∏ t ∈ Finset.range π, (φ (p^[t] y) : ℝ)) * ∏ t ∈ Finset.range r, (φ (p^[t] y) : ℝ)
              ≤ lam ^ π * ((∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ r) :=
                mul_le_mul h1 h2 hr0 (by positivity)
            _ = (∏ t ∈ Finset.range r, w (p^[t] y)) * (B : ℝ) ^ Q * lam ^ (π + r) := by ring
        exact key _ _ _ (π + r) (π + r) h3 (by positivity)
          (le_mul_of_one_le_left (by positivity) hWPi) le_rfl
      · have hbound : (∏ t ∈ Finset.range (j + 1), φ (p^[t] y)) ≤ B ^ Q := by
          refine (Finset.prod_le_pow_card _ _ B (fun t _ => hLiftEq17 _ (hIterInv t y hy))).trans ?_
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right hB (by have := hQ y hK; omega)
        have h1 : ((∏ t ∈ Finset.range (j + 1), φ (p^[t] y) : ℕ) : ℝ) ≤
            1 * (B : ℝ) ^ Q * lam ^ 0 := by
          simp only [one_mul, pow_zero, mul_one]; exact_mod_cast hbound
        exact key _ _ _ 0 (j + 1) h1 zero_le_one (hW _ _) (Nat.zero_le _)
  · rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [hs, Function.iterate_zero_apply, hPhi2 y hy hK, mul_one]
    have h1 := ih j (by omega) (p y) (hO y hy)
    have hW' := hW j (p y)
    exact key _ _ _ j (j + 1) h1 (by positivity) (le_mul_of_one_le_right (by positivity) (hw y))
      (by omega)
theorem exists_subdominant_growth : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i e : ℕ) (D), S.IsPrimeDivisor D → ¬ S.IsExceptional D → S.Loc i D e →
    (e : ℝ) ≤ C * lam ^ i := by
  classical
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  have hex : ∀ D, ∃ e, S.IsPrimeDivisor D → 0 < e ∧ e ≤ S.d ^ S.n ∧ S.Loc 1 D e := by
    intro D
    by_cases hD : S.IsPrimeDivisor D
    · obtain ⟨e, he0, hed, hEBound, -⟩ := S.exists_unique_bounded_local_degree hS 1 hD.1 hD.2.1
      exact ⟨e, fun _ => ⟨he0, by simpa using hed, hEBound⟩⟩
    · exact ⟨1, fun h => absurd h hD⟩
  choose φ hφ using hex
  have huniq : ∀ (l : ℕ) (D) (e e' : ℕ), S.IsPrimeDivisor D → S.Loc l D e → S.Loc l D e' → e = e' := by
    intro l D e e' hD he hOneLeE4
    obtain ⟨e0, -, -, -, h0⟩ := S.exists_unique_bounded_local_degree hS l hD.1 hD.2.1
    rw [h0 e he, h0 e' hOneLeE4]
  have hDiv : ∀ (t : ℕ) (D), S.IsPrimeDivisor D → S.IsPrimeDivisor (S.push^[t] D) := by
    intro t
    induction t with
    | zero => intro D hD; simpa using hD
    | succ t ih =>
      intro D hD
      rw [Function.iterate_succ_apply']
      exact (S.push_isPrime (ih D hD).1 (ih D hD).2.1).2 (ih D hD)
  have hNotBounds : ∀ (t : ℕ) (D), ¬ S.IsExceptional D → ¬ S.IsExceptional (S.push^[t] D) := by
    intro t D hD hE
    apply hD
    refine Set.Finite.subset hE ?_
    rintro D' ⟨hD', j, hj⟩
    exact ⟨hD', t + j, by rw [Function.iterate_add_apply, hj]⟩
  have hLocZero : ∀ D, S.Loc 0 D 1 := by
    intro D Ω _ _ _ y O hy _
    have : S.localIterateFiber O 0 y = {y} := by
      ext y'
      simp only [localIterateFiber, Function.iterate_zero_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h, -⟩; exact h
      · rintro rfl; exact ⟨hy.ge, rfl, fun i => by simp⟩
    rw [this, Set.ncard_singleton]
  have hLocProduct : ∀ (i : ℕ) (D), S.IsPrimeDivisor D → S.Loc i D (∏ t ∈ Finset.range i, φ (S.push^[t] D)) := by
    intro i
    induction i with
    | zero => intro D _; simpa using hLocZero D
    | succ i ih =>
      intro D hD
      rw [Finset.prod_range_succ]
      exact S.loc_mono hS (ih D hD) ((hφ _ (hDiv i D hD)).2.2)
  set K := (S.finite_nonLocal_divisors hS).toFinset with hKEq
  have hMemK : ∀ D, D ∈ K ↔ S.IsPrimeDivisor D ∧ S.IsRamified2 D := fun D => by
    rw [hKEq, Set.Finite.mem_toFinset]; exact Iff.rfl
  set Q := ∑ c ∈ K, Function.minimalPeriod S.push c with hQDef
  have hQ : ∀ c ∈ K, Function.minimalPeriod S.push c ≤ Q := fun c hc =>
    Finset.single_le_sum (f := fun c => Function.minimalPeriod S.push c) (fun _ _ => Nat.zero_le _)
      hc
  set B := S.d ^ S.n with hBDef
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := S.two_le; omega)
  set ε : ℝ := 1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) with hEpsDef
  have hε0 : 0 < ε := by positivity
  have hEpsLe : ε ≤ 1 := by
    rw [hEpsDef, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (S.d : ℝ) ^ Q := one_le_pow₀ (by linarith)
    nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  set lam : ℝ := S.d - ε with hLamDef
  have hOneLeLam : 1 ≤ lam := by rw [hLamDef]; linarith
  have hLamAux3 : lam < S.d := by rw [hLamDef]; linarith
  have hPowSubLe : ∀ π : ℕ, π ≤ Q → (S.d : ℝ) ^ π - 1 ≤ lam ^ π := by
    intro π hPiLe
    have hDPos14 : (0 : ℝ) < S.d := by linarith
    have ha : (-2 : ℝ) ≤ -ε / S.d := by
      rw [le_div_iff₀ hDPos14]; nlinarith
    have hb := one_add_mul_le_pow ha π
    have hl : lam = S.d * (1 + -ε / S.d) := by
      rw [hLamDef]; field_simp; ring
    have hPowBound8 : (S.d : ℝ) ^ π ≤ (S.d : ℝ) ^ Q := pow_le_pow_right₀ (by linarith) hPiLe
    have hMulPowLe : (π : ℝ) * (S.d : ℝ) ^ π ≤ ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q :=
      mul_le_mul (by exact_mod_cast (by omega : π ≤ Q + 1)) hPowBound8 (by positivity) (by positivity)
    have hNonvanishing15 : (π : ℝ) * ε * (S.d : ℝ) ^ π ≤ 1 := by
      rw [hEpsDef]
      have hden : (0 : ℝ) < ((Q : ℝ) + 1) * (S.d : ℝ) ^ Q := by positivity
      rw [show (π : ℝ) * (1 / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q)) * (S.d : ℝ) ^ π =
        (π : ℝ) * (S.d : ℝ) ^ π / (((Q : ℝ) + 1) * (S.d : ℝ) ^ Q) by ring]
      rw [div_le_one hden]; exact hMulPowLe
    have hPowNonneg : (0 : ℝ) ≤ (S.d : ℝ) ^ π := by positivity
    have e1 : lam ^ π = (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := by rw [hl, mul_pow]
    have e2 : (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) =
        (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by
      field_simp
      ring
    have hMulLe63 : (π : ℝ) * ε * (S.d : ℝ) ^ π / S.d ≤ 1 := by
      rw [div_le_one hDPos14]; linarith
    calc (S.d : ℝ) ^ π - 1 ≤ (S.d : ℝ) ^ π - π * ε * (S.d : ℝ) ^ π / S.d := by linarith
      _ = (S.d : ℝ) ^ π * (1 + π * (-ε / S.d)) := e2.symm
      _ ≤ (S.d : ℝ) ^ π * (1 + -ε / S.d) ^ π := mul_le_mul_of_nonneg_left hb hPowNonneg
      _ = lam ^ π := e1.symm
  refine ⟨(B : ℝ) ^ K.card * (B : ℝ) ^ Q, lam, by linarith, hLamAux3, ?_⟩
  intro i e D hD hE he
  have heq : e = ∏ t ∈ Finset.range i, φ (S.push^[t] D) := huniq i D _ _ hD he (hLocProduct i D hD)
  let O : Ideal S.R → Prop := fun y => S.IsPrimeDivisor y ∧ ¬ S.IsExceptional y
  have hO : ∀ y, O y → O (S.push y) := fun y hy => by
    refine ⟨?_, ?_⟩
    · simpa using hDiv 1 y hy.1
    · simpa using hNotBounds 1 y hy.2
  let w : Ideal S.R → ℝ := fun y =>
    if y ∈ K ∧ Function.minimalPeriod S.push y = 0 then (B : ℝ) else 1
  have hw : ∀ y, 1 ≤ w y := fun y => by
    simp only [w]; split_ifs
    · exact_mod_cast hB
    · exact le_rfl
  have hLiftEq17 : ∀ y, O y → φ y ≤ B := fun y hy => (hφ y hy.1).2.1
  have hPhi2 : ∀ y, O y → y ∉ K → φ y = 1 := fun y hy hNotMemK => by
    have hnc : ¬ S.IsRamified2 y := fun hc => hNotMemK ((hMemK y).2 ⟨hy.1, hc⟩)
    have h1 : S.Loc 1 y 1 := by simpa [IsRamified2] using hnc
    exact huniq 1 y _ _ hy.1 (hφ y hy.1).2.2 h1
  have hφw : ∀ y, O y → y ∈ K → Function.minimalPeriod S.push y = 0 → (φ y : ℝ) ≤ w y := by
    intro y hy hNotMemK hm
    have hwy : w y = B := by simp [w, hNotMemK, hm]
    rw [hwy]
    exact_mod_cast hLiftEq17 y hy
  have hper : ∀ y, O y → y ∈ K → 0 < Function.minimalPeriod S.push y →
      ((∏ t ∈ Finset.range (Function.minimalPeriod S.push y), φ (S.push^[t] y) : ℕ) : ℝ) ≤
        lam ^ Function.minimalPeriod S.push y := by
    intro y hy hNotMemK hπ
    set π := Function.minimalPeriod S.push y
    have hfix : S.push^[π] y = y := (Function.isPeriodicPt_minimalPeriod S.push y).eq
    have hl := hLocProduct π y hy.1
    obtain ⟨hle, hiff⟩ := S.periodic_divisor_loc hS hy.1 hfix hl
    have hNonzero : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) ≠ S.d ^ π := by
      intro h
      apply hy.2
      refine (S.finitePreimages_iff hy.1).2 ⟨π, hπ, fun D' hD' => ⟨hiff.1 h D' hD', fun h' => h' ▸ hfix⟩⟩
    have hlt : (∏ t ∈ Finset.range π, φ (S.push^[t] y)) + 1 ≤ S.d ^ π := by
      have := lt_of_le_of_ne hle hNonzero; omega
    have hlt' : ((∏ t ∈ Finset.range π, φ (S.push^[t] y) : ℕ) : ℝ) + 1 ≤ (S.d : ℝ) ^ π := by
      exact_mod_cast hlt
    have := hPowSubLe π (hQ y hNotMemK)
    linarith
  have hCountBound8 :=
    finset_orbit_count S.push K φ w B Q lam hB hOneLeLam O hO hw hLiftEq17 hPhi2 hφw hQ hper i D ⟨hD, hE⟩
  have hProdLe : (∏ t ∈ Finset.range i, w (S.push^[t] D)) ≤ (B : ℝ) ^ K.card := by
    have hsplit : (∏ t ∈ Finset.range i, w (S.push^[t] D)) = (B : ℝ) ^ ((Finset.range i).filter
        (fun t => S.push^[t] D ∈ K ∧ Function.minimalPeriod S.push (S.push^[t] D) = 0)).card := by
      simp only [w]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hsplit]
    refine pow_le_pow_right₀ (by exact_mod_cast hB) ?_
    refine Finset.card_le_card_of_injOn (fun t => S.push^[t] D) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
      exact ht.2.1
    · intro t ht t' ht' hEq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      simp only at hEq
      by_contra hNonzero
      rcases lt_or_gt_of_ne hNonzero with hlt | hlt
      · have hp : Function.IsPeriodicPt S.push (t' - t) (S.push^[t] D) := by
          show S.push^[t' - t] (S.push^[t] D) = S.push^[t] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hEq]
        exact absurd ht.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
      · have hp : Function.IsPeriodicPt S.push (t - t') (S.push^[t'] D) := by
          show S.push^[t - t'] (S.push^[t'] D) = S.push^[t'] D
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hEq]
        exact absurd ht'.2.2 (Nat.pos_iff_ne_zero.1 (hp.minimalPeriod_pos (by omega)))
  rw [heq]
  refine hCountBound8.trans ?_
  have h0 : (0 : ℝ) ≤ (B : ℝ) ^ Q * lam ^ i := by positivity
  calc (∏ t ∈ Finset.range i, w (S.push^[t] D)) * (B : ℝ) ^ Q * lam ^ i
      = (∏ t ∈ Finset.range i, w (S.push^[t] D)) * ((B : ℝ) ^ Q * lam ^ i) := by ring
    _ ≤ (B : ℝ) ^ K.card * ((B : ℝ) ^ Q * lam ^ i) := mul_le_mul_of_nonneg_right hProdLe h0
    _ = (B : ℝ) ^ K.card * (B : ℝ) ^ Q * lam ^ i := by ring
theorem divisor_valuation_growth {D} (h : S.IsPrimeDivisor D) : ∃ c : ℕ, ∀ (l e : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPosition2 y → S.Loc l D e →
      {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ IsValuationCenter O y' D}.ncard * S.d ^ l ≤ c * e * S.d ^ (l * S.n) := by
  classical
  obtain ⟨hIdeal11, hID, hTransDegEq⟩ := h
  obtain ⟨m, hm, hmn⟩ : ∃ m : ℕ, Algebra.trdeg k (S.R ⧸ D) = m ∧ m + 1 = S.n := by
    have hlt : Algebra.trdeg k (S.R ⧸ D) < Cardinal.aleph0 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      rw [Cardinal.add_one_of_aleph0_le hc] at hTransDegEq
      exact absurd (hTransDegEq ▸ hc) (not_le.2 (Cardinal.natCast_lt_aleph0 (n := S.n)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    refine ⟨m, hm, ?_⟩
    rw [hm] at hTransDegEq
    exact_mod_cast hTransDegEq
  obtain ⟨C, hC⟩ := S.comap_prime_divisor hIdeal11 hID hm
  refine ⟨C, fun l e Ω _ _ _ y O hy hl => ?_⟩
  have hPowBound8 : S.d ^ (l * S.n) = S.d ^ (l * m) * S.d ^ l := by
    rw [← hmn, mul_add, mul_one, pow_add]
  rw [hPowBound8]
  set T := {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ IsValuationCenter O y' D} with hT
  rcases T.eq_empty_or_nonempty with hEmpty | ⟨hyPos, hy0⟩
  · rw [hEmpty]; simp
  have hO : Over k O := hy0.2.2.1
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let res : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  let _ : Algebra k (IsLocalRing.ResidueField O) := (res.comp φ).toAlgebra
  let iterMap : (S.ι → O) → (S.ι → O) := fun w i => eval₂ φ w (S.F i)
  have hsub : ∀ (w : S.ι → O) (P : S.R),
      ((eval₂ φ w P : O) : Ω) = aeval (fun i => (w i : Ω)) P := by
    intro w P
    have := MvPolynomial.eval₂_comp_left O.subtype φ w P
    rw [ValuationSubring.subtype_apply] at this
    rw [this, aeval_def]
    rfl
  have hres : ∀ (w : S.ι → O) (P : S.R),
      res (eval₂ φ w P) = aeval (fun i => res (w i)) P := by
    intro w P
    rw [MvPolynomial.eval₂_comp_left, aeval_def]
    rfl
  have hIterCoe : ∀ (j : ℕ) (w : S.ι → O),
      S.map_mem2^[j] (fun i => (w i : Ω)) = fun i => ((iterMap^[j] w i : O) : Ω) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.map_mem2 (fun i => (w i : Ω)) = fun i => ((iterMap w i : O) : Ω) :=
        funext fun i => (hsub w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  have hIterRes : ∀ (j : ℕ) (w : S.ι → O),
      S.map_mem2^[j] (fun i => res (w i)) = fun i => res (iterMap^[j] w i) := by
    intro j
    induction j with
    | zero => intro w; rfl
    | succ j ih =>
      intro w
      have step : S.map_mem2 (fun i => res (w i)) = fun i => res (iterMap w i) :=
        funext fun i => (hres w (S.F i)).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]
  let lift : (S.ι → Ω) → (S.ι → O) := fun x i =>
    if hx : x i ∈ O then ⟨x i, hx⟩ else 0
  have hlift : ∀ x : S.ι → Ω, (∀ i, x i ∈ O) → (fun i => (lift x i : Ω)) = x := by
    intro x hx
    funext i
    simp [lift, hx i]
  have hMemO15 : ∀ y' ∈ T, ∀ i, y i ∈ O ∧ iterMap^[l] (lift y') i = lift y i := by
    intro y' hy' i
    have h1 := hIterCoe l (lift y')
    rw [hlift y' hy'.2.2.2.1, hy'.2.1] at h1
    have h2 : y i = ((iterMap^[l] (lift y') i : O) : Ω) := congrFun h1 i
    have hyi : y i ∈ O := h2 ▸ (iterMap^[l] (lift y') i).2
    refine ⟨hyi, Subtype.ext ?_⟩
    rw [← h2]
    simp [lift, hyi]
  let red : (S.ι → Ω) → (S.ι → IsLocalRing.ResidueField O) := fun x i => res (lift x i)
  let z := red y
  let W := {w : S.ι → IsLocalRing.ResidueField O | D ≤ defectIdeal k w ∧ S.map_mem2^[l] w = z}
  have hW : ∀ y' ∈ T, red y' ∈ W := by
    intro y' hy'
    refine ⟨fun P hP => ?_, ?_⟩
    · show P ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      have hWitness := (hy'.2.2.2.2 P).1 hP
      have e1 := hsub (lift y') P
      rw [hlift y' hy'.2.2.2.1] at e1
      rw [← e1] at hWitness
      have hm' := (ValuationSubring.valuation_lt_one_iff O _).2 hWitness
      show aeval (fun i => res (lift y' i)) P = 0
      rw [← hres]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 hm'
    · show S.map_mem2^[l] (fun i => res (lift y' i)) = fun i => res (lift y i)
      rw [hIterRes]
      funext i
      rw [(hMemO15 y' hy' i).2]
  have hTfin : T.Finite := (S.finite_iterate_fiber2 l y).subset fun y' hy' => ⟨hy'.1, hy'.2.1⟩
  have hWFinite : W.Finite := (S.finite_iterate_fiber2 l z).subset fun w hw => ⟨le_trans hID hw.1, hw.2⟩
  have hgen : ∀ (j : ℕ) (x : S.ι → Ω), S.On2 x → S.GeneralPosition2 (S.map_mem2^[j] x) → S.GeneralPosition2 x := by
    intro j
    induction j with
    | zero => intro x _ hx; exact hx
    | succ j ih =>
      intro x hx hg
      rw [Function.iterate_succ_apply] at hg
      exact (S.generalPosition_map hx).1 (ih _ hx.map_mem2 hg)
  have hFiberBound5 : ∀ y' ∈ hTfin.toFinset,
      (hTfin.toFinset.filter fun a => red a = red y').card ≤ e := by
    intro y' hy'
    rw [Set.Finite.mem_toFinset] at hy'
    have hCardEq22 : (S.localIterateFiber O l y').ncard = e :=
      hl Ω y' O (hgen l y' hy'.1 (by rw [hy'.2.1]; exact hy)) hy'.2.2
    have hFiniteSet2 : (S.localIterateFiber O l y').Finite :=
      (S.finite_iterate_fiber2 l (S.map_mem2^[l] y')).subset fun x hx => ⟨hx.1, hx.2.1⟩
    rw [← hCardEq22, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) hFiniteSet2
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨ha, hra⟩ := ha
    refine ⟨ha.1, by rw [ha.2.1, hy'.2.1], fun i => ?_⟩
    have hri : res (lift a i) = res (lift y' i) := congrFun hra i
    have hValLt := Ideal.Quotient.eq.1 hri
    have := (ValuationSubring.valuation_lt_one_iff O _).1 hValLt
    have hLiftEq : ((lift a i : O) : Ω) = a i := congrFun (hlift a ha.2.2.2.1) i
    have indexChoice2 : ((lift y' i : O) : Ω) = y' i := congrFun (hlift y' hy'.2.2.2.1) i
    simpa [hLiftEq, indexChoice2] using this
  have hImageSub : ((hTfin.toFinset.image red : Finset _) : Set _) ⊆ W := by
    intro w hw
    rw [Finset.coe_image, Set.Finite.coe_toFinset] at hw
    obtain ⟨y', hy', rfl⟩ := hw
    exact hW y' hy'
  have hcard : T.ncard ≤ e * (C * S.d ^ (l * m)) := by
    rw [Set.ncard_eq_toFinset_card T hTfin]
    refine (Finset.card_le_mul_card_image (f := red) _ e fun b hb => ?_).trans
      (Nat.mul_le_mul_left e ?_)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
      exact hFiberBound5 y' hy'
    · calc (hTfin.toFinset.image red).card
          = (↑(hTfin.toFinset.image red) : Set (S.ι → IsLocalRing.ResidueField O)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ W.ncard := Set.ncard_le_ncard hImageSub hWFinite
        _ ≤ C * S.d ^ (l * m) := hC _ l z
  calc T.ncard * S.d ^ l ≤ e * (C * S.d ^ (l * m)) * S.d ^ l := Nat.mul_le_mul_right _ hcard
    _ = C * e * (S.d ^ (l * m) * S.d ^ l) := by ring
omit hS in
theorem valuation_on_iterate {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (hy : ∀ i, y i ∈ O) (P : S.R) :
    aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit hS in
theorem divisor_valuation_iterate {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D) :
    IsValuationCenter O (S.map_mem2 y) (S.push D) := by
  obtain ⟨hO, hy, hD⟩ := h
  refine ⟨hO, fun i => S.valuation_on_iterate hO hy _, fun P => ?_⟩
  rw [push, Ideal.mem_comap, hD, aeval_bind₁]
  rfl

omit hS in
theorem divisor_valuation_induction {O : ValuationSubring Ω} (l : ℕ) : ∀ {y : S.ι → Ω} {D : Ideal S.R}, IsValuationCenter O y D →
    IsValuationCenter O (S.map_mem2^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => intro y D h; simpa using h
  | succ l ih =>
    intro y D h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (S.divisor_valuation_iterate h)

omit hS in
theorem divisor_valuation_two {O : ValuationSubring Ω} {y : S.ι → Ω} {D D' : Ideal S.R} (h : IsValuationCenter O y D)
    (h' : IsValuationCenter O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit hS in
theorem divisor_valuation_bound {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (hon : S.On2 y)
    (h : IsValuationCenter O y D) : D.IsPrime ∧ S.I ≤ D := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P : S.R, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (S.valuation_on_iterate hO hy P)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, hD]
    simp
  · intro a b hab
    rw [hD, map_mul, Valuation.map_mul] at hab
    rw [hD, hD]
    by_contra hc
    push_neg at hc
    have ha : O.valuation (aeval y a) = 1 := le_antisymm (hle a) hc.1
    have hb : O.valuation (aeval y b) = 1 := le_antisymm (hle b) hc.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro P hP
    have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hon hP)
    rw [hD, h0]
    simp

omit hS in
theorem prime_push_trdeg {D : Ideal S.R} (h : D.IsPrime) (h' : S.I ≤ D) :
    (S.push D).IsPrime ∧ S.I ≤ S.push D :=
  ⟨Ideal.IsPrime.comap _, fun P hP => h' (S.maps P hP)⟩

omit hS in
theorem prime_push_induction (l : ℕ) : ∀ {D : Ideal S.R}, D.IsPrime → S.I ≤ D →
    (S.IsPrimeDivisor (S.push^[l] D) ↔ S.IsPrimeDivisor D) := by
  induction l with
  | zero => intro D _ _; rfl
  | succ l ih =>
    intro D h h'
    obtain ⟨h1, h2⟩ := S.prime_push_trdeg h h'
    rw [Function.iterate_succ_apply, ih h1 h2, S.push_isPrime h h']

theorem divisor_push_induction (l : ℕ) : ∀ {D : Ideal S.R}, S.IsPrimeDivisor D → (S.IsExceptional (S.push^[l] D) ↔ S.IsExceptional D) := by
  induction l with
  | zero => intro D _; rfl
  | succ l ih =>
    intro D h
    have hp : S.IsPrimeDivisor (S.push D) := (S.push_isPrime h.1 h.2.1).2 h
    rw [Function.iterate_succ_apply, ih hp, S.finitePreimages_push_of hS h]

omit hS in
theorem finite_orbit_set (c D : Ideal S.R) :
    {D' | ∃ j, S.push^[j] c = D' ∧ ∃ m, S.push^[m] D' = D}.Finite := by
  classical
  by_cases hT : ∃ t, S.push^[t] c = D
  swap
  · convert Set.finite_empty
    ext D'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, rfl, m, hm⟩
    exact hT ⟨m + j, by rw [Function.iterate_add_apply]; exact hm⟩
  have hFindSpec : S.push^[Nat.find hT] c = D := Nat.find_spec hT
  by_cases hP : ∃ π, 0 < π ∧ S.push^[π] D = D
  · obtain ⟨π, hπ, hPeriodic⟩ := hP
    have hper : Function.IsPeriodicPt S.push π D := hPeriodic
    refine (((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).union
      ((Set.finite_Iio π).image fun i => S.push^[i] D)).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    by_cases hj : j ≤ Nat.find hT
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      refine ⟨(j - Nat.find hT) % π, Nat.mod_lt _ hπ, ?_⟩
      calc S.push^[(j - Nat.find hT) % π] D = S.push^[j - Nat.find hT] D := hper.iterate_mod_apply _
        _ = S.push^[j - Nat.find hT] (S.push^[Nat.find hT] c) := by rw [hFindSpec]
        _ = S.push^[j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · push_neg at hP
    refine ((Set.finite_Iic (Nat.find hT)).image fun j => S.push^[j] c).subset ?_
    rintro D' ⟨j, rfl, m, hm⟩
    refine ⟨j, ?_, rfl⟩
    rw [← Function.iterate_add_apply] at hm
    have hle : Nat.find hT ≤ m + j := Nat.find_min' hT hm
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    apply hP (m + j - Nat.find hT) (by omega)
    calc S.push^[m + j - Nat.find hT] D = S.push^[m + j - Nat.find hT] (S.push^[Nat.find hT] c) := by
          rw [hFindSpec]
      _ = S.push^[m + j] c := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      _ = D := hm

omit hS in
theorem ncard_biUnion_finset_le {α β : Type} (s : Finset β) (T : β → Set α) :
    (⋃ b ∈ s, T b).ncard ≤ ∑ b ∈ s, (T b).ncard := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem gp_algClosed_point [IsAlgClosed Ω] {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (O : ValuationSubring Ω) {D} (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O y D)
    (he : ¬ S.IsExceptional D) (C : Set (Ideal S.R)) (hC : C.Finite) (N : ℕ) : ∃ l₀, ∀ l ≥ l₀,
    N * {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'}.ncard < S.d ^ (l * S.n) := by
  classical
  obtain ⟨Cb, lam, hOneLeLam2, hLamAux3, hb⟩ := S.exists_subdominant_growth hS
  set Φ : Set (Ideal S.R) := {D' | D'.IsPrime ∧ S.I ≤ D' ∧ (∃ c ∈ C, ∃ j, S.push^[j] c = D') ∧
    ∃ m, S.push^[m] D' = D} with hPhiDef
  have hΦ : Φ.Finite := by
    refine (hC.biUnion fun c _ => S.finite_orbit_set c D).subset ?_
    rintro D' ⟨-, -, ⟨c, hc, j, hj⟩, m, hm⟩
    exact Set.mem_biUnion hc ⟨j, hj, m, hm⟩
  have log_house_one_div_le : ∀ D' ∈ Φ, S.IsPrimeDivisor D' ∧ ¬ S.IsExceptional D' := by
    rintro D' ⟨hp, hI, -, m, hm⟩
    have h1 : S.IsPrimeDivisor D' := (S.prime_push_induction m hp hI).1 (by rw [hm]; exact hD)
    refine ⟨h1, fun h2 => he ?_⟩
    have h3 := (S.divisor_push_induction hS m h1).2 h2
    rwa [hm] at h3
  let cf : Ideal S.R → ℕ := fun D' => if h : S.IsPrimeDivisor D' then Classical.choose (S.divisor_valuation_growth hS h) else 0
  have hDPos14 : (0 : ℝ) < S.d := by
    have := S.two_le
    exact_mod_cast (show 0 < S.d by omega)
  set M0 : ℝ := max Cb 0 with hMBound
  set r : ℝ := lam / S.d with hr
  have hr0 : 0 ≤ r := div_nonneg hOneLeLam2.le hDPos14.le
  have hr1 : r < 1 := (div_lt_one hDPos14).2 hLamAux3
  set K : ℝ := N * ((∑ D' ∈ hΦ.toFinset, cf D' : ℕ) : ℝ) * M0 with hK
  have hlim : Tendsto (fun l : ℕ => K * r ^ l) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds one_pos))
  refine ⟨l₀, fun l hl => ?_⟩
  let T : Ideal S.R → Set (S.ι → Ω) := fun D' => {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ IsValuationCenter O y' D'}
  have hsub : {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'} ⊆
      ⋃ D' ∈ hΦ.toFinset, T D' := by
    rintro y' ⟨hon, happ, D', hc', hf⟩
    have hpr := S.divisor_valuation_bound hon hc'
    have hPushEq3 : S.push^[l] D' = D := by
      have h4 := S.divisor_valuation_induction l hc'
      rw [happ] at h4
      exact S.divisor_valuation_two h4 hc
    simp only [GridBoundary] at hf
    push_neg at hf
    obtain ⟨j, c, hCoeffMem42, hj⟩ := hf
    exact Set.mem_iUnion₂.2 ⟨D', hΦ.mem_toFinset.2 ⟨hpr.1, hpr.2, ⟨c, hCoeffMem42, j, hj⟩, l, hPushEq3⟩,
      ⟨hon, happ, hc'⟩⟩
  have hfin : (⋃ D' ∈ hΦ.toFinset, T D').Finite :=
    (S.finite_iterate_fiber2 l y).subset (Set.iUnion₂_subset fun D' _ y' hy' => ⟨hy'.1, hy'.2.1⟩)
  have hNcardLe : {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'}.ncard ≤
      ∑ D' ∈ hΦ.toFinset, (T D').ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (ncard_biUnion_finset_le _ _)
  have hper : ∀ D' ∈ hΦ.toFinset,
      ((T D').ncard : ℝ) ≤ cf D' * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    intro D' hD'
    obtain ⟨hDivBound, hNonzero⟩ := log_house_one_div_le D' (hΦ.mem_toFinset.1 hD')
    obtain ⟨e, -, -, hloc, -⟩ := S.exists_unique_bounded_local_degree hS l hDivBound.1 hDivBound.2.1
    have hChoose : cf D' = Classical.choose (S.divisor_valuation_growth hS hDivBound) := dif_pos hDivBound
    have h1 := Classical.choose_spec (S.divisor_valuation_growth hS hDivBound) l e Ω y O hy hloc
    rw [← hChoose] at h1
    have hTBound : ((T D').ncard : ℝ) * (S.d : ℝ) ^ l ≤ cf D' * e * (S.d : ℝ) ^ (l * S.n) := by
      exact_mod_cast h1
    have h2 : (e : ℝ) ≤ M0 * lam ^ l :=
      (hb l e D' hDivBound hNonzero hloc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hOneLeLam2.le _))
    have hdl : (0 : ℝ) < (S.d : ℝ) ^ l := pow_pos hDPos14 _
    have hRPow : r ^ l * (S.d : ℝ) ^ l = lam ^ l := by
      rw [← mul_pow, hr, div_mul_cancel₀ _ hDPos14.ne']
    have key : (cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n) * (S.d : ℝ) ^ l =
        cf D' * (M0 * lam ^ l) * (S.d : ℝ) ^ (l * S.n) := by
      linear_combination ((cf D' : ℝ) * M0 * (S.d : ℝ) ^ (l * S.n)) * hRPow
    refine le_of_mul_le_mul_right ?_ hdl
    rw [key]
    refine hTBound.trans ?_
    have hM : (0 : ℝ) ≤ M0 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      (pow_nonneg hDPos14.le _)
  have hsum : (N : ℝ) * ({y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'}.ncard : ℝ) ≤
      K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
    have hs : ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) =
        (∑ D' ∈ hΦ.toFinset, (cf D' : ℝ)) * (M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    calc (N : ℝ) * ({y' | S.On2 y' ∧ S.map_mem2^[l] y' = y ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'}.ncard : ℝ)
        ≤ N * ∑ D' ∈ hΦ.toFinset, ((T D').ncard : ℝ) := by
          gcongr
          exact_mod_cast hNcardLe
      _ ≤ N * ∑ D' ∈ hΦ.toFinset, ((cf D' : ℝ) * M0 * r ^ l * (S.d : ℝ) ^ (l * S.n)) := by
          gcongr with D' hD'
          exact hper D' hD'
      _ = K * r ^ l * (S.d : ℝ) ^ (l * S.n) := by
          rw [hs, hK]
          push_cast
          ring
  have hX : (0 : ℝ) < (S.d : ℝ) ^ (l * S.n) := pow_pos hDPos14 _
  have hlt : K * r ^ l < 1 := hl₀ l hl
  have hLt := hsum.trans_lt (mul_lt_of_lt_one_left hX hlt)
  exact_mod_cast hLt
omit hS [IsAlgClosed k] in
theorem valuation_family_over_le {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa [map_add] using add_mem hp hq
  | mul_X p i hp => simpa [map_mul] using mul_mem hp (h i)

omit hS [IsAlgClosed k] in
theorem valuation_family_over_eq {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (h : ∀ i, y i ∈ O) : ∃ P : Ideal (MvPolynomial ι k), IsValuationCenter O y P := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => ?_
            smul_mem' := fun c a ha => ?_ }, hO, h, fun P => Iff.rfl⟩
  · show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · show O.valuation (aeval y (c * a)) < 1
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (valuation_family_over_le hO h c))) ha

omit hS [IsAlgClosed k] in
theorem family_prime_valuation {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P : Ideal (MvPolynomial ι k)} (hc : IsValuationCenter O y P) : P.IsPrime := by
  refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
  · have := (hc.2.2 1).1 (by rw [h1]; exact Submodule.mem_top)
    simp at this
  · rw [hc.2.2, map_mul, Valuation.map_mul] at hab
    rw [hc.2.2, hc.2.2]
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ha := le_antisymm ((O.valuation_le_one_iff _).2 (valuation_family_over_le hc.1 hc.2.1 a)) hn.1
    have hb := le_antisymm ((O.valuation_le_one_iff _).2 (valuation_family_over_le hc.1 hc.2.1 b)) hn.2
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

omit hS [IsAlgClosed k] in
theorem isValuationCenter_unique {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {P P' : Ideal (MvPolynomial ι k)} (hc : IsValuationCenter O y P) (hc' : IsValuationCenter O y P') : P = P' :=
  Ideal.ext fun Q => (hc.2.2 Q).trans (hc'.2.2 Q).symm

omit hS [IsAlgClosed k] in
theorem prime_valuation_point {O : ValuationSubring Ω} {y : S.ι → Ω} {P : Ideal S.R}
    (hc : IsValuationCenter O y P) : IsValuationCenter O (S.map_mem2 y) (S.push P) := by
  refine ⟨hc.1, fun i => valuation_family_over_le hc.1 hc.2.1 (S.F i), fun Q => ?_⟩
  show Q ∈ P.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, hc.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem valuation_on_point {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω}
    (hy : S.On2 y) (h : ∀ i, S.map_mem2 y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ _).1 (S.coord_isIntegral_on hy i) O fun a ha => ?_
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  exact valuation_family_over_le hO h P

omit hS in
theorem gp_iterate_of_gp {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (l : ℕ) : S.GeneralPosition2 (S.map_mem2^[l] y) := by
  induction l with
  | zero => exact hy
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (S.generalPosition_map (le_of_eq (Eq.symm ih))).2 ih

theorem gp_valuation {y : S.ι → Ω} (hy : S.GeneralPosition2 y) {O : ValuationSubring Ω} (l : ℕ) :
    ∀ {D}, S.IsPrimeDivisor D → IsValuationCenter O (S.map_mem2^[l] y) D → S.GridBoundary (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) D →
      valuesCoveredBy O (S.kerFixedField y) (S.kerFixedField (S.map_mem2^[l] y)) := by
  induction l with
  | zero => intro D _ _ _ a ha; exact ⟨a, ha, rfl⟩
  | succ l ih =>
    intro D hD hc hf
    have hz : S.GeneralPosition2 (S.map_mem2^[l] y) := S.gp_iterate_of_gp hy l
    rw [Function.iterate_succ_apply'] at hc ⊢
    have hmem : ∀ i, S.map_mem2^[l] y i ∈ O :=
      S.valuation_on_point hc.1 (le_of_eq (Eq.symm hz)) hc.2.1
    obtain ⟨D', hc'⟩ := valuation_family_over_eq hc.1 hmem
    have hPushEq3 : S.push D' = D := isValuationCenter_unique (S.prime_valuation_point hc') hc
    have hprime : D'.IsPrime := family_prime_valuation hc'
    have hI : S.I ≤ D' := fun P hP => by
      have h0 : P ∈ defectIdeal k (S.map_mem2^[l] y) := by
        rw [show defectIdeal k (S.map_mem2^[l] y) = S.I from hz]; exact hP
      have hEvalZero59 : aeval (S.map_mem2^[l] y) P = 0 := RingHom.mem_ker.1 h0
      rw [hc'.2.2, hEvalZero59, Valuation.map_zero]
      exact zero_lt_one
    have hD' : S.IsPrimeDivisor D' := (S.push_isPrime hprime hI).1 (hPushEq3 ▸ hD)
    have hf' : S.GridBoundary (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) D' := fun j c hCoeffMem42 hj =>
      hf (j + 1) c hCoeffMem42 (by rw [Function.iterate_succ_apply', hj, hPushEq3])
    have hnc : S.Loc 1 D' 1 := by
      by_contra hn
      exact hf 0 (S.push D') ⟨D', ⟨hD', hn⟩, rfl⟩ hPushEq3
    obtain ⟨u, -, -, -, imported_bound_spec, -, a, ha, hau⟩ := S.loc_gp_valuation hS hz hD' hc' hnc
    intro x hx
    obtain ⟨b, hb, hxb⟩ := ih hD' hc' hf' x hx
    by_cases hNonzero46 : b = 0
    · exact ⟨0, zero_mem _, by rw [hxb, hNonzero46]⟩
    obtain ⟨n, hn⟩ := imported_bound_spec b hb hNonzero46
    refine ⟨a ^ n, zpow_mem ha n, ?_⟩
    rw [hxb, hn, map_zpow₀, hau, pow_one]

theorem gp_valuation_iterate {l : ℕ} {y : S.ι → Ω} (hy : S.GeneralPosition2 y) {O : ValuationSubring Ω} {D} (hD : S.IsPrimeDivisor D)
    (hc : IsValuationCenter O (S.map_mem2^[l] y) D) (hf : S.GridBoundary (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) D) :
    valuesCoveredBy O (S.kerFixedField y) (S.kerFixedField (S.map_mem2^[l] y)) :=
  S.gp_valuation hS hy l hD hc hf
theorem prime_push_iterate (j : ℕ) (D : Ideal S.R) (h : D.IsPrime) (hI : S.I ≤ D) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D ∧ (S.IsPrimeDivisor (S.push^[j] D) ↔ S.IsPrimeDivisor D) ∧
      (S.IsPrimeDivisor D → (S.IsExceptional (S.push^[j] D) ↔ S.IsExceptional D)) := by
  induction j with
  | zero => exact ⟨h, hI, Iff.rfl, fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨hp, hI', hd, he⟩ := ih
    rw [Function.iterate_succ_apply']
    have hp2 : (S.push (S.push^[j] D)).IsPrime := by
      have := hp
      show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime
      exact Ideal.comap_isPrime _ _
    have hI2 : S.I ≤ S.push (S.push^[j] D) := fun P hP => Ideal.mem_comap.mpr (hI' (S.maps P hP))
    refine ⟨hp2, hI2, (S.push_isPrime hp hI').trans hd, fun hD => ?_⟩
    exact (S.finitePreimages_push_of hS (hd.2 hD)).trans (he hD)

theorem exists_subdegree_exponential_fiber_bound : ∃ C lam : ℝ, 0 < lam ∧ lam < S.d ∧ ∀ (i : ℕ) (D), S.IsPrimeDivisor D → ¬ S.IsExceptional D → ∃ ρ ∉ D,
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (O : ValuationSubring Ω) (P), S.On2 y → IsValuationCenter O y P →
      ρ ∉ S.push^[i] P → ((S.localIterateFiber O i y).ncard : ℝ) ≤ C * lam ^ i := by
  obtain ⟨C, lam, h0, hd, hb⟩ := S.exists_subdominant_growth hS
  refine ⟨max C 0, lam, h0, hd, fun i D hD hE => ?_⟩
  have hx : 0 ≤ max C 0 * lam ^ i := mul_nonneg (le_max_right _ _) (pow_nonneg h0.le _)
  obtain ⟨ρ, hρ, H⟩ := S.loc_iterate_bound hS (l := i) (Λ := ⌊max C 0 * lam ^ i⌋₊) hD.1 hD.2.1 (by
    intro D' e hp hI hPushEq3 hloc
    obtain ⟨-, -, log_house_one_div_le, hBoundD⟩ := S.prime_push_iterate hS i D' hp hI
    have hD' : S.IsPrimeDivisor D' := log_house_one_div_le.1 (by rw [hPushEq3]; exact hD)
    have hRenamed : ¬ S.IsExceptional D' := fun h => by
      have h2 := (hBoundD hD').2 h
      rw [hPushEq3] at h2
      exact hE h2
    apply Nat.le_floor
    exact (hb i e D' hD' hRenamed hloc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0.le _)))
  refine ⟨ρ, hρ, fun Ω _ _ y O P hy hc hP => ?_⟩
  have h1 := H Ω y O P hy hc hP
  calc ((S.localIterateFiber O i y).ncard : ℝ) ≤ (⌊max C 0 * lam ^ i⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ max C 0 * lam ^ i := Nat.floor_le hx
omit hS in
theorem backwardOrbit_iterate {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) (a : ℤ) (l : ℕ) :
    S.map_mem2^[l] (y (a + l)) = y a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h : S.map_mem2 (y (a + ((l + 1 : ℕ) : ℤ))) = y (a + l) := by
      rw [show a + ((l + 1 : ℕ) : ℤ) = a + l + 1 by push_cast; ring]
      exact hy.2 (a + l)
    rw [h, ih]

omit hS in
theorem algEquiv_comp_iterate (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) (l : ℕ) :
    τ ∘ S.map_mem2^[l] Y = S.map_mem2^[l] (τ ∘ Y) := by
  induction l generalizing Y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    congr 1
    funext i
    exact MvPolynomial.comp_aeval_apply Y τ.toAlgHom (S.F i)

omit hS in
theorem defectIdeal_algEquiv (τ : Ω ≃ₐ[k] Ω) (Y : S.ι → Ω) : defectIdeal k (τ ∘ Y) = defectIdeal k Y := by
  ext P
  simp only [defectIdeal, RingHom.mem_ker]
  rw [show (aeval (τ ∘ Y) : S.R →ₐ[k] Ω) P = τ (aeval Y P) from
    (MvPolynomial.comp_aeval_apply Y τ.toAlgHom P).symm]
  exact map_eq_zero_iff τ τ.injective

omit hS in
theorem iterate_on_gp (l : ℕ) {Y : S.ι → Ω} (h : S.On2 Y) (hg : S.GeneralPosition2 (S.map_mem2^[l] Y)) :
    S.GeneralPosition2 Y := by
  induction l generalizing Y with
  | zero => exact hg
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hg
    exact (S.generalPosition_map h).1 (ih h.map_mem2 hg)

omit hS in
theorem valuation_iterate_over (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) {Y : S.ι → Ω}
    (h : S.On2 Y) (hY : ∀ i, S.map_mem2^[l] Y i ∈ O) : ∀ i, Y i ∈ O := by
  induction l generalizing Y with
  | zero => exact hY
  | succ l ih =>
    simp only [Function.iterate_succ_apply] at hY
    have h1 : ∀ j, S.map_mem2 Y j ∈ O := ih h.map_mem2 hY
    intro i
    let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
    have hA : Algebra.adjoin k (Set.range (S.map_mem2 Y)) ≤ A :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact h1 j)
    exact (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ (Y i)).1 (S.coord_isIntegral_on h i) O (fun x hx => hA hx)

omit hS in
theorem valuation_point_over (O : ValuationSubring Ω) (hO : Over k O) {Y : S.ι → Ω}
    (hY : ∀ i, Y i ∈ O) : ∃ D' : Ideal S.R, IsValuationCenter O Y D' := by
  let A : Subalgebra k Ω := { O.toSubring with algebraMap_mem' := hO }
  have hA : Algebra.adjoin k (Set.range Y) ≤ A :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hY j)
  have hm : ∀ P : S.R, aeval Y P ∈ O := fun P =>
    hA (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine ⟨
    { carrier := {P | O.valuation (aeval Y P) < 1}
      add_mem' := ?_
      zero_mem' := ?_
      smul_mem' := ?_ }, hO, hY, fun P => Iff.rfl⟩
  · intro P Q hP hQ
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt hP hQ)
  · simp
  · intro c P hP
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    have h1 : O.valuation (aeval Y c) ≤ 1 := (O.valuation_le_one_iff _).2 (hm c)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hP

omit hS in
theorem algEquiv_fixed {K' : Type} [Field K'] [Algebra K' Ω] (σ : Ω ≃ₐ[K'] Ω)
    (h : ∀ c : k, ∃ c' : K', algebraMap K' Ω c' = algebraMap k Ω c) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ x, τ x = σ x :=
  ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := h c
      rw [← hc']
      exact σ.commutes c'), fun _ => rfl⟩

omit hS in
theorem algEquiv_fixes_field (E : IntermediateField k Ω) (τ : Ω ≃ₐ[k] Ω) (h : ∀ x ∈ E, τ x = x) :
    ∃ σ : Ω ≃ₐ[E] Ω, ∀ x, σ x = τ x :=
  ⟨AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => h _ c.2), fun _ => rfl⟩

omit hS in
theorem algEquiv_fixes_adjoin (τ : Ω ≃ₐ[k] Ω) (s : Set Ω) (h : ∀ x ∈ s, τ x = x) :
    ∀ x ∈ adjoin k s, τ x = x := by
  have hle : adjoin k s ≤ fixedField (Subgroup.zpowers τ) := by
    rw [adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_fixedField_iff]
    intro f hf
    have hτ : τ ∈ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact h x hx
    have := MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hτ hf)
    rwa [AlgEquiv.smul_def] at this
  intro x hx
  exact (mem_fixedField_iff _ x).1 (hle hx) τ (Subgroup.mem_zpowers τ)

theorem eventually_exists_conjugate_grid_boundary [IsAlgClosed Ω] {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) (a : ℤ) (O : ValuationSubring Ω) {D} (hD : S.IsPrimeDivisor D)
    (hc : IsValuationCenter O (y a) D) (he : ¬ S.IsExceptional D) (L : Finset Ω) (C : Set (Ideal S.R)) (hC : C.Finite) : ∃ b₀, ∀ b ≥ b₀,
    ∃ (τ : Ω ≃ₐ[k] Ω) (D' : Ideal S.R), (∀ x ∈ L, τ x = x) ∧ (∀ i, τ (y a i) = y a i) ∧ IsValuationCenter O (τ ∘ y b) D' ∧
      S.GridBoundary C D' := by
  classical
  obtain ⟨N, -, hN⟩ := BoundContext.D.exists_uniform_separable_degree_bound (k := S.kerFixedField (y a)) L
  obtain ⟨l₀, hl₀⟩ := S.gp_algClosed_point hS (hy.1 a) O hD hc he C hC N
  refine ⟨a + l₀, fun b hb => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = a + l := ⟨(b - a).toNat, by omega⟩
  have hll : l₀ ≤ l := by omega
  have hIterY : S.map_mem2^[l] (y (a + l)) = y a := S.backwardOrbit_iterate hy a l
  have hOnY2 : S.On2 (y (a + l)) := (hy.1 (a + l)).ge
  have hsep : ∀ i, IsSeparable (S.kerFixedField (y a)) (y (a + l) i) := fun i => by
    have := (S.coord_isSeparable_iterate hS hOnY2 l i).1
    rwa [hIterY] at this
  have hint : ∀ x ∈ Set.range (y (a + l)), IsIntegral (S.kerFixedField (y a)) x := by
    rintro _ ⟨i, rfl⟩
    exact (hsep i).isIntegral
  have : FiniteDimensional (S.kerFixedField (y a)) (adjoin (S.kerFixedField (y a)) (Set.range (y (a + l)))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable (S.kerFixedField (y a)) (adjoin (S.kerFixedField (y a)) (Set.range (y (a + l)))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2
      (by rintro _ ⟨i, rfl⟩; exact hsep i)
  have hDegBound2 := hN (adjoin (S.kerFixedField (y a)) (Set.range (y (a + l)))) inferInstance inferInstance
  have hCardEq := BoundContext.D.ncard_separable_orbit_eq_finrank (k := S.kerFixedField (y a)) (y (a + l)) hsep
  have hSepAdjoin : ∀ i, IsSeparable (adjoin (S.kerFixedField (y a)) (L : Set Ω)) (y (a + l) i) :=
    fun i => (hsep i).tower_top _
  have hCardAdjoin := BoundContext.D.ncard_separable_orbit_eq_finrank (k := adjoin (S.kerFixedField (y a)) (L : Set Ω)) (y (a + l)) hSepAdjoin
  have hrel : (adjoin (S.kerFixedField (y a)) (L : Set Ω)).relfinrank (adjoin (S.kerFixedField (y a)) (L : Set Ω) ⊔
      adjoin (S.kerFixedField (y a)) (Set.range (y (a + l)))) = Module.finrank
      (adjoin (S.kerFixedField (y a)) (L : Set Ω)) (adjoin (adjoin (S.kerFixedField (y a)) (L : Set Ω))
        (Set.range (y (a + l)))) := by
    rw [relfinrank_eq_finrank_of_le le_sup_left]
    have heq : extendScalars (le_sup_left : adjoin (S.kerFixedField (y a)) (L : Set Ω) ≤
        adjoin (S.kerFixedField (y a)) (L : Set Ω) ⊔ adjoin (S.kerFixedField (y a)) (Set.range (y (a + l)))) =
        adjoin (adjoin (S.kerFixedField (y a)) (L : Set Ω)) (Set.range (y (a + l))) :=
      restrictScalars_injective (S.kerFixedField (y a)) (by
        rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [heq]
  have hFiberBound5 : {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y a} ⊆
      {y' | ∃ τ : Ω ≃ₐ[S.kerFixedField (y a)] Ω, y' = τ ∘ y (a + l)} := by
    rintro y' ⟨hon, hap⟩
    have hg : S.GeneralPosition2 y' := S.iterate_on_gp l hon (by rw [hap]; exact hy.1 a)
    obtain ⟨τ, hτ⟩ := BoundContext.D.isAut_unipotent_real (k := k) (show defectIdeal k (y (a + l)) = defectIdeal k y' by
      rw [hy.1 (a + l), hg])
    have hFix11 : ∀ x ∈ Set.range (y a), τ x = x := by
      rintro _ ⟨i, rfl⟩
      have h1 := S.algEquiv_comp_iterate τ (y (a + l)) l
      rw [hIterY, hτ, hap] at h1
      exact congrFun h1 i
    obtain ⟨σ, hσ⟩ := algEquiv_fixes_field (S.kerFixedField (y a)) τ (algEquiv_fixes_adjoin τ _ hFix11)
    exact ⟨σ, by rw [← hτ]; funext i; exact (hσ _).symm⟩
  have hFiniteOrbit : {y' | ∃ τ : Ω ≃ₐ[S.kerFixedField (y a)] Ω, y' = τ ∘ y (a + l)}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [hCardEq]
    exact Module.finrank_pos
  have hFiniteSet : {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y a ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'}.Finite :=
    (S.finite_iterate_fiber2 l (y a)).subset (fun y' h => ⟨h.1, h.2.1⟩)
  by_contra hno
  push Not at hno
  have hsub : {y' | ∃ σ : Ω ≃ₐ[adjoin (S.kerFixedField (y a)) (L : Set Ω)] Ω, y' = σ ∘ y (a + l)} ⊆
      {y' | S.On2 y' ∧ S.map_mem2^[l] y' = y a ∧ ∃ D', IsValuationCenter O y' D' ∧ ¬ S.GridBoundary C D'} := by
    rintro y' ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := algEquiv_fixed σ
      (fun c => ⟨algebraMap (S.kerFixedField (y a)) (adjoin (S.kerFixedField (y a)) (L : Set Ω))
        (algebraMap k (S.kerFixedField (y a)) c), rfl⟩)
    have hFunEq9 : ⇑τ ∘ y (a + l) = ⇑σ ∘ y (a + l) := funext fun i => hτ _
    have hFixAdjoin : ∀ x ∈ adjoin (S.kerFixedField (y a)) (L : Set Ω), σ x = x :=
      fun x hx => σ.commutes ⟨x, hx⟩
    have hL : ∀ x ∈ L, τ x = x := fun x hx => by
      rw [hτ]; exact hFixAdjoin x (subset_adjoin _ _ (Finset.mem_coe.2 hx))
    have ha : ∀ i, τ (y a i) = y a i := fun i => by
      rw [hτ]
      exact hFixAdjoin _ ((adjoin (S.kerFixedField (y a)) (L : Set Ω)).algebraMap_mem
        ⟨y a i, subset_adjoin k _ ⟨i, rfl⟩⟩)
    have hon : S.On2 (⇑τ ∘ y (a + l)) := by
      unfold On2
      rw [S.defectIdeal_algEquiv τ]
      exact (hy.1 _).ge
    have hap : S.map_mem2^[l] (⇑τ ∘ y (a + l)) = y a := by
      rw [← S.algEquiv_comp_iterate τ, hIterY]
      exact funext ha
    have hmem : ∀ i, (⇑τ ∘ y (a + l)) i ∈ O :=
      S.valuation_iterate_over O hc.1 l hon (by rw [hap]; exact hc.2.1)
    obtain ⟨D', hD'⟩ := S.valuation_point_over O hc.1 hmem
    rw [Set.mem_ofPred_eq, ← hFunEq9]
    exact ⟨hon, hap, D', hD', hno τ D' hL ha hD'⟩
  have h1 := hl₀ l hll
  have h2 := Set.ncard_le_ncard hsub hFiniteSet
  have h3 : S.d ^ (l * S.n) ≤ {y' | ∃ τ : Ω ≃ₐ[S.kerFixedField (y a)] Ω, y' = τ ∘ y (a + l)}.ncard := by
    rw [← S.iterate_preimage_count hS l (hy.1 a)]
    exact Set.ncard_le_ncard hFiberBound5 hFiniteOrbit
  rw [hCardEq] at h3
  rw [hrel, ← hCardAdjoin] at hDegBound2
  have h4 := Nat.mul_le_mul_left N h2
  exact absurd (lt_of_le_of_lt (h3.trans (hDegBound2.trans h4)) h1) (lt_irrefl _)
omit hS in
theorem valuationSubring_comap_le {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x ≤ (O.comap f).valuation y ↔ O.valuation (f x) ≤ O.valuation (f y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨f a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      have : f x = 0 := by simpa using ha.symm
      simp [(map_eq_zero f).1 this]
    · have hfy : f y ≠ 0 := (map_ne_zero f).2 hy
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 ?_⟩, ?_⟩
      · rw [map_div₀, ← ha, mul_div_assoc, div_self hfy, mul_one]
        exact a.2
      · simp [div_mul_cancel₀ _ hy]

omit hS in
theorem valuationSubring_comap_eq {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x : K) : (O.comap f).valuation x < 1 ↔ O.valuation (f x) < 1 := by
  have h := valuationSubring_comap_le O f 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

omit hS in
theorem valuationSubring_comap_mem {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L)
    (x y : K) :
    (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuationSubring_comap_le, valuationSubring_comap_le]

omit hS in
theorem valuation_family_over_bound {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {z : ι → Ω}
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hz i)

omit hS in
theorem divisor_valuation_lt {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D) :
    IsValuationCenter O (S.map_mem2 y) (S.push D) := by
  refine ⟨h.1, fun i => valuation_family_over_bound O h.1 h.2.1 _, fun P => ?_⟩
  rw [PolarizedDynamicalSystem.push, Ideal.mem_comap, h.2.2]
  simp only [MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem divisor_valuation_ge {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D)
    (j : ℕ) : IsValuationCenter O (S.map_mem2^[j] y) (S.push^[j] D) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact S.divisor_valuation_lt ih

omit hS in
theorem family_divisor_valuation {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O y D) (h' : IsValuationCenter O y D') : D = D' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem family_divisor_valuation_le {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O y D) : D.IsPrime := by
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; trivial
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (valuation_family_over_bound O h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (valuation_family_over_bound O h.1 h.2.1 Q)
    by_contra hc
    push Not at hc
    have h1 : O.valuation (aeval y P) = 1 := le_antisymm hP hc.1
    have h2 : O.valuation (aeval y Q) = 1 := le_antisymm hQ hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit hS in
theorem valuation_family_over_max {ι : Type} (O : ValuationSubring Ω) (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), IsValuationCenter O y D := by
  let D : Ideal (MvPolynomial ι k) :=
    { carrier := {P | O.valuation (aeval y P) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by simp
      smul_mem' := fun c P hP => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
        calc _ ≤ O.valuation (aeval y P) :=
              mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (valuation_family_over_bound O hO hy c))
          _ < 1 := hP }
  exact ⟨D, hO, hy, fun P => Iff.rfl⟩

omit hS in
theorem backwardOrbit_shift {y : ℤ → S.ι → Ω} (h : S.isGenericBackwardOrbit y) (c : ℤ) (j : ℕ) :
    S.map_mem2^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [Function.iterate_succ_apply, ← add_assoc, h.2, ih]

omit hS in
theorem backwardOrbit_iterate_map_eq {y : ℤ → S.ι → Ω} (h : S.isGenericBackwardOrbit y) {c b : ℤ} (hcb : c ≤ b) :
    S.map_mem2^[(b - c).toNat] (y b) = y c := by
  have := S.backwardOrbit_shift h c (b - c).toNat
  have e : c + ((b - c).toNat : ℤ) = b := by omega
  rwa [e] at this

omit hS in
theorem valuation_point_iterate {O : ValuationSubring Ω} (hO : Over k O) {y : S.ι → Ω} (h : S.On2 y)
    (hy : ∀ i, S.map_mem2 y i ∈ O) (i : S.ι) : y i ∈ O := by
  refine (BoundContext.D.is_integral_iff_mem_all_valuation_rings _ (y i)).1 (S.coord_isIntegral_on h i) O ?_
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hy j
  | algebraMap r => exact hO r
  | add x z _ _ hx hz => exact add_mem hx hz
  | mul x z _ _ hx hz => exact mul_mem hx hz

omit hS in
theorem backwardOrbit_valuation {O : ValuationSubring Ω} (hO : Over k O) {y : ℤ → S.ι → Ω} (h : S.isGenericBackwardOrbit y)
    (c : ℤ) (hc : ∀ i, y c i ∈ O) (j : ℕ) (i : S.ι) : y (c + j) i ∈ O := by
  induction j generalizing i with
  | zero => simpa using hc i
  | succ j ih =>
    have e : c + ((j + 1 : ℕ) : ℤ) = c + j + 1 := by push_cast; ring
    rw [e]
    refine S.valuation_point_iterate hO (h.1 _).ge ?_ i
    rw [h.2]
    exact ih

omit hS in
theorem prime_push_iterate_le {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    (S.push^[j] D).IsPrime ∧ S.I ≤ S.push^[j] D := by
  induction j with
  | zero => exact ⟨hD, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨show (Ideal.comap (bind₁ S.F) (S.push^[j] D)).IsPrime from Ideal.IsPrime.comap _,
      fun P hP => show P ∈ Ideal.comap (bind₁ S.F) (S.push^[j] D) from
        Ideal.mem_comap.2 (ih.2 (S.maps P hP))⟩

omit hS in
theorem prime_push_iterate_eq {D : Ideal S.R} (hD : D.IsPrime) (hI : S.I ≤ D) (j : ℕ) :
    S.IsPrimeDivisor (S.push^[j] D) ↔ S.IsPrimeDivisor D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.push_isPrime (S.prime_push_iterate_le hD hI j).1
      (S.prime_push_iterate_le hD hI j).2, ih]

theorem finitePreimages_iterate {D : Ideal S.R} (hD : S.IsPrimeDivisor D) (j : ℕ) : S.IsExceptional (S.push^[j] D) ↔ S.IsExceptional D := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.finitePreimages_push_of hS ((S.prime_push_iterate_eq hD.1 hD.2.1 j).2 hD), ih]

omit hS in
theorem divisor_chain_set {C : Set (Ideal S.R)} {D₁ D₂ : Ideal S.R} (h : S.GridBoundary C D₁) (j : ℕ)
    (he : S.push^[j] D₂ = D₁) : S.GridBoundary C D₂ := by
  intro m c hc hm
  apply h (j + m) c hc
  rw [Function.iterate_add_apply, hm, he]

omit hS in
theorem kerFixedField_le {y : S.ι → Ω} : S.kerFixedField (S.map_mem2 y) ≤ S.kerFixedField y := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  refine IntermediateField.algebra_adjoin_le_adjoin k (Set.range y) ?_
  rw [← MvPolynomial.aeval_range]
  exact AlgHom.mem_range_self _ _

omit hS in
theorem kerFixedField_iterate_le {y : S.ι → Ω} (j : ℕ) : S.kerFixedField (S.map_mem2^[j] y) ≤ S.kerFixedField y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.kerFixedField_le.trans ih

omit hS in
theorem algEquiv_fixes_family {ι : Type} {z : ι → Ω} (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ i, τ (z i) = z i) :
    ∀ x ∈ IntermediateField.adjoin k (Set.range z), τ x = x := by
  intro x hx
  have := IntermediateField.adjoin_algHom_ext k (s := Set.range z)
    (φ₁ := (τ : Ω →ₐ[k] Ω).comp (IntermediateField.val _)) (φ₂ := IntermediateField.val _)
    (by rintro _ ⟨i, rfl⟩; simp [hτ])
  simpa using DFunLike.congr_fun this ⟨x, hx⟩

omit hS in
theorem valuation_algEquiv {ι : Type} (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (z : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : IsValuationCenter (O.comap (τ : Ω →+* Ω)) z D ↔ IsValuationCenter O (τ ∘ z) D := by
  have e : ∀ P : MvPolynomial ι k, (τ : Ω →+* Ω) (aeval z P) = aeval (τ ∘ z) P := fun P => by
    rw [RingHom.coe_coe, Function.comp_def]
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := z) (τ : Ω →ₐ[k] Ω)) P
  unfold IsValuationCenter Over
  simp only [ValuationSubring.mem_comap, valuationSubring_comap_eq, e]
  simp

omit hS in
theorem valuation_point_algEquiv {O : ValuationSubring Ω} (hO : Over k O) {z : S.ι → Ω} (hz : S.GeneralPosition2 z)
    {D : Ideal S.R} (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O z D) :
    ∃ v : IndexSet k (S.kerFixedField z), O.comap (algebraMap (S.kerFixedField z) Ω) = placeRing v := by
  let t : S.ι → S.kerFixedField z := fun i => ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin k (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : Ω) ∈ (IntermediateField.adjoin k (Set.range t)).map (S.kerFixedField z).val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨w, hw, hwx⟩ := hx
    have : w = x := Subtype.ext hwx
    exact this ▸ hw
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range t)) (S.kerFixedField z) := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range t) := htop ▸ IntermediateField.mem_top
    have : x = (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t)) • (1 : S.kerFixedField z) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hct : IsValuationCenter (O.comap (algebraMap (S.kerFixedField z) Ω)) t D := by
    refine ⟨fun r => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO r
    · rw [ValuationSubring.mem_comap]; exact hc.2.1 i
    · rw [valuationSubring_comap_eq, hc.2.2]
      have : algebraMap (S.kerFixedField z) Ω (aeval t P) = aeval z P :=
        DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t) (S.kerFixedField z).val) P
      rw [this]
  have hTransDegEq : Algebra.trdeg k (S.R ⧸ D) + 1 = Algebra.trdeg k (S.kerFixedField z) :=
    hD.2.2.trans ((S.generalPosition_iff hz.ge).1 hz).symm
  obtain ⟨v, hWitness, -⟩ := BoundContext.center_trdeg_lt t _ D hct hTransDegEq
  exact ⟨v, hWitness.symm⟩

theorem IsAdmissibleZeta.of_algClosed_meet [IsAlgClosed Ω] {y y' : ℤ → S.ι → Ω} (h : S.IsAdmissibleZeta y y') (b : ℤ) (O : ValuationSubring Ω) {D}
    (hD : S.IsPrimeDivisor D) (hc : IsValuationCenter O (y b) D) (hf : S.GridBoundary (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) D) :
    valuesCoveredBy O (S.kerFixedField (y b) ⊔ S.kerFixedField (y' b) : IntermediateField k Ω) (S.kerFixedField (y b)) := by
  classical
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C₀, hC₀, hex⟩ := h.exact
  have hImageFinite : (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}).Finite := (S.finite_nonLocal_divisors hS).image _
  have hC₁ : (C₀ ∪ S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}).Finite := hC₀.union hImageFinite
  have hO : Over k O := hc.1
  have he : ¬ S.IsExceptional D := S.gridBoundary_divisor hS hD hf
  have hcb : min a b ≤ b := min_le_right _ _
  have hca : min a b ≤ a := min_le_left _ _
  have hyc : y (min a b) = y' (min a b) := by
    rw [← S.backwardOrbit_iterate_map_eq h.hShift10 hca, ← S.backwardOrbit_iterate_map_eq h.targetCondition hca, ha]
  have hIterYb : S.map_mem2^[(b - min a b).toNat] (y b) = y (min a b) := S.backwardOrbit_iterate_map_eq h.hShift10 hcb
  have hIterYPrime : S.map_mem2^[(b - min a b).toNat] (y' b) = y (min a b) := by
    rw [hyc]; exact S.backwardOrbit_iterate_map_eq h.targetCondition hcb
  have hcc : IsValuationCenter O (y (min a b)) (S.push^[(b - min a b).toNat] D) := by
    have := S.divisor_valuation_ge hc (b - min a b).toNat
    rwa [hIterYb] at this
  have hMemO2 : ∀ i, y' b i ∈ O := by
    intro i
    have := S.backwardOrbit_valuation hO h.targetCondition (min a b) (hyc ▸ hcc.2.1) (b - min a b).toNat i
    have e : min a b + ((b - min a b).toNat : ℤ) = b := by omega
    rwa [e] at this
  obtain ⟨D₂, hD2Spec⟩ := valuation_family_over_max O hO hMemO2
  have hNondegPrime := family_divisor_valuation_le hD2Spec
  have hPushEq : S.push^[(b - min a b).toNat] D₂ = S.push^[(b - min a b).toNat] D := by
    have := S.divisor_valuation_ge hD2Spec (b - min a b).toNat
    rw [hIterYPrime] at this
    exact family_divisor_valuation this hcc
  have hILe2 : S.I ≤ D₂ := fun P hP => (hD2Spec.2.2 P).2 (by
    have : aeval (y' b) P = 0 := RingHom.mem_ker.1 ((h.targetCondition.1 b).ge hP)
    simp [this])
  have hValid8 : S.IsPrimeDivisor D₂ := (S.prime_push_iterate_eq hNondegPrime hILe2 _).1
    (hPushEq ▸ (S.prime_push_iterate_eq hD.1 hD.2.1 _).2 hD)
  have he₂ : ¬ S.IsExceptional D₂ := by
    intro hx
    apply he
    rw [← S.finitePreimages_iterate hS hD (b - min a b).toNat, ← hPushEq, S.finitePreimages_iterate hS hValid8]
    exact hx
  obtain ⟨b₁, hb₁⟩ := S.eventually_exists_conjugate_grid_boundary hS h.hShift10 b O hD hc he (Finset.univ.image (y' b)) _ hC₁
  obtain ⟨τ₁, D₁, hTauFix3, hDEq4, hDBound18, hTauSpec10⟩ := hb₁ (max b₁ b) (le_max_left _ _)
  have hTauFixY : ∀ i, τ₁ (y' b i) = y' b i := fun i =>
    hTauFix3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hComapD : IsValuationCenter (O.comap (τ₁ : Ω →+* Ω)) (y b) D := by
    rw [valuation_algEquiv, show (τ₁ ∘ y b) = y b from funext hDEq4]; exact hc
  have hComapDTwo : IsValuationCenter (O.comap (τ₁ : Ω →+* Ω)) (y' b) D₂ := by
    rw [valuation_algEquiv, show (τ₁ ∘ y' b) = y' b from funext hTauFixY]; exact hD2Spec
  have hComapDOne : IsValuationCenter (O.comap (τ₁ : Ω →+* Ω)) (y (max b₁ b)) D₁ := (valuation_algEquiv _ _ _ _).2 hDBound18
  obtain ⟨b₂, hb₂⟩ := S.eventually_exists_conjugate_grid_boundary hS h.targetCondition b (O.comap (τ₁ : Ω →+* Ω)) hValid8 hComapDTwo he₂
    (Finset.univ.image (y (max b₁ b)) ∪ Finset.univ.image (y b)) _ hC₁
  obtain ⟨τ₂, D₃, hFixLTwo, hTauTwo2, hDThreeLocal, hDThreeSpec⟩ := hb₂ (max b₂ (max b₁ b)) (le_max_left _ _)
  have hFixYMax : ∀ i, τ₂ (y (max b₁ b) i) = y (max b₁ b) i := fun i =>
    hFixLTwo _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hFixY3 : ∀ i, τ₂ (y b i) = y b i := fun i =>
    hFixLTwo _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hDoubleComapDThree : IsValuationCenter ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y' (max b₂ (max b₁ b))) D₃ :=
    (valuation_algEquiv _ _ _ _).2 hDThreeLocal
  have hDoubleComapDOne : IsValuationCenter ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y (max b₁ b)) D₁ := by
    rw [valuation_algEquiv, show (τ₂ ∘ y (max b₁ b)) = y (max b₁ b) from funext hFixYMax]; exact hComapDOne
  have hDoubleComapD : IsValuationCenter ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (y b) D := by
    rw [valuation_algEquiv, show (τ₂ ∘ y b) = y b from funext hFixY3]; exact hComapD
  have hle₁ : max b₁ b ≤ max b₂ (max b₁ b) := le_max_right _ _
  have hle : b ≤ max b₂ (max b₁ b) := (le_max_right _ _).trans hle₁
  have hmem : ∀ i, y (max b₂ (max b₁ b)) i ∈ (O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω) := by
    intro i
    have := S.backwardOrbit_valuation hDoubleComapD.1 h.hShift10 (max b₁ b) hDoubleComapDOne.2.1
      (max b₂ (max b₁ b) - max b₁ b).toNat i
    have e : max b₁ b + ((max b₂ (max b₁ b) - max b₁ b).toNat : ℤ) = max b₂ (max b₁ b) := by omega
    rwa [e] at this
  obtain ⟨D₄, hD4Spec⟩ := valuation_family_over_max _ hDoubleComapD.1 hmem
  have hPushDOne : S.push^[(max b₂ (max b₁ b) - max b₁ b).toNat] D₄ = D₁ := by
    have := S.divisor_valuation_ge hD4Spec (max b₂ (max b₁ b) - max b₁ b).toNat
    rw [S.backwardOrbit_iterate_map_eq h.hShift10 hle₁] at this
    exact family_divisor_valuation this hDoubleComapDOne
  have hPushD : S.push^[(max b₂ (max b₁ b) - b).toNat] D₄ = D := by
    have := S.divisor_valuation_ge hD4Spec (max b₂ (max b₁ b) - b).toNat
    rw [S.backwardOrbit_iterate_map_eq h.hShift10 hle] at this
    exact family_divisor_valuation this hDoubleComapD
  have hILeDFour : S.I ≤ D₄ := fun P hP => (hD4Spec.2.2 P).2 (by
    have : aeval (y (max b₂ (max b₁ b))) P = 0 := RingHom.mem_ker.1 ((h.hShift10.1 _).ge hP)
    simp [this])
  have hBetweenDFour : S.IsPrimeDivisor D₄ :=
    (S.prime_push_iterate_eq (family_divisor_valuation_le hD4Spec) hILeDFour _).1 (hPushD ▸ hD)
  have hPushAux := S.divisor_chain_set hTauSpec10 _ hPushDOne
  have hx := (hex (max b₂ (max b₁ b)) _ D₄ D₃ hBetweenDFour hD4Spec hDoubleComapDThree
    (fun j c hc => hPushAux j c (Set.mem_union_left _ hc))
    (fun j c hc => hDThreeSpec j c (Set.mem_union_left _ hc))).1
  have hWitness := S.gp_valuation_iterate hS (l := (max b₂ (max b₁ b) - b).toNat) (h.hShift10.1 _) hD
    (by rw [S.backwardOrbit_iterate_map_eq h.hShift10 hle]; exact hDoubleComapD) hf
  rw [S.backwardOrbit_iterate_map_eq h.hShift10 hle] at hWitness
  have hB₂ : valuesCoveredBy ((O.comap (τ₁ : Ω →+* Ω)).comap (τ₂ : Ω →+* Ω)) (S.kerFixedField (y' b))
      (S.kerFixedField (y b)) := by
    intro x hx'
    have hx'' : x ∈ S.kerFixedField (y' (max b₂ (max b₁ b))) := by
      have := S.kerFixedField_iterate_le (y := y' (max b₂ (max b₁ b))) (max b₂ (max b₁ b) - b).toNat
      rw [S.backwardOrbit_iterate_map_eq h.targetCondition hle] at this
      exact this hx'
    obtain ⟨x₁, hx₁, e₁⟩ := hx x hx''
    obtain ⟨x₂, hx₂, e₂⟩ := hWitness x₁ hx₁
    exact ⟨x₂, hx₂, e₁.trans e₂⟩
  have hB : valuesCoveredBy O (S.kerFixedField (y' b)) (S.kerFixedField (y b)) := by
    intro x hx'
    obtain ⟨x₂, hx₂, e⟩ := hB₂ x hx'
    refine ⟨x₂, hx₂, ?_⟩
    rw [valuationSubring_comap_mem, valuationSubring_comap_mem] at e
    have f1 := algEquiv_fixes_family τ₂ hTauTwo2 x hx'
    have f2 := algEquiv_fixes_family τ₂ hFixY3 x₂ hx₂
    have hCombined3 := algEquiv_fixes_family τ₁ hTauFixY x hx'
    have hTauAux := algEquiv_fixes_family τ₁ hDEq4 x₂ hx₂
    simp only [RingHom.coe_coe] at e
    rwa [f1, f2, hCombined3, hTauAux] at e
  obtain ⟨M, hM, hG, hp, hw⟩ := S.twoVarietyResultProof hS (b - min a b).toNat (z := y (min a b)) (h.hShift10.1 _).ge
  have h₁ : S.kerFixedField (y (min a b)) ≤ S.kerFixedField (y b) := by
    have := S.kerFixedField_iterate_le (y := y b) (b - min a b).toNat
    rwa [hIterYb] at this
  have h₂ : S.kerFixedField (y (min a b)) ≤ S.kerFixedField (y' b) := by
    have := S.kerFixedField_iterate_le (y := y' b) (b - min a b).toNat
    rwa [hIterYPrime] at this
  have h₁' : S.kerFixedField (y b) ≤ M := hw _ (h.hShift10.1 b).ge hIterYb
  have h₂' : S.kerFixedField (y' b) ≤ M := hw _ (h.targetCondition.1 b).ge hIterYPrime
  obtain ⟨v, hWitness⟩ : ∃ v : IndexSet k (S.kerFixedField (y (min a b))),
      O.comap (algebraMap (S.kerFixedField (y (min a b))) Ω) = placeRing v :=
    valuation_point_algEquiv S hO (h.hShift10.1 _) ((S.prime_push_iterate_eq hD.1 hD.2.1 _).2 hD) hcc
  have := hG
  exact compositum_valuation_aux O hO (S.kerFixedField (y (min a b))) (S.kerFixedField (y b)) (S.kerFixedField (y' b)) M h₁ h₂ h₁' h₂' hp v hWitness hB
omit hS in
theorem family_valuation_ideal {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω} (hO : Over k O)
    (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι k) : aeval z P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit hS in
theorem isValuationCenter_unique2 {ι : Type} {z : ι → Ω} {O : ValuationSubring Ω}
    {E E' : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O z E) (h' : IsValuationCenter O z E') : E = E' :=
  Ideal.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm

omit hS in
theorem point_valuation_ideal {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (h : IsValuationCenter O z E) :
    IsValuationCenter O (S.map_mem2 z) (S.push E) := by
  refine ⟨h.1, fun i => family_valuation_ideal h.1 h.2.1 (S.F i), fun P => ?_⟩
  show P ∈ E.comap (bind₁ S.F) ↔ _
  rw [Ideal.mem_comap, h.2.2, MvPolynomial.aeval_bind₁]
  rfl

omit hS in
theorem point_valuation_ideal_le {z : S.ι → Ω} {O : ValuationSubring Ω} {E : Ideal S.R} (hz : S.GeneralPosition2 z)
    (h : IsValuationCenter O z E) : E.IsPrime ∧ S.I ≤ E := by
  have hz' : defectIdeal k z = S.I := hz
  refine ⟨⟨fun hE => ?_, fun {P Q} hPQ => ?_⟩, fun P hP => ?_⟩
  · have h1 : (1 : S.R) ∈ E := by rw [hE]; exact Submodule.mem_top
    have := (h.2.2 1).1 h1
    simp at this
  · rw [h.2.2, map_mul, map_mul] at hPQ
    rw [h.2.2, h.2.2]
    have hP := (O.valuation_le_one_iff _).2 (family_valuation_ideal h.1 h.2.1 P)
    have hQ := (O.valuation_le_one_iff _).2 (family_valuation_ideal h.1 h.2.1 Q)
    by_contra hn
    push_neg at hn
    rw [le_antisymm hP hn.1, le_antisymm hQ hn.2, one_mul] at hPQ
    exact lt_irrefl _ hPQ
  · have hP' : P ∈ defectIdeal k z := by rw [hz']; exact hP
    have h0 : aeval z P = 0 := RingHom.mem_ker.1 hP'
    rw [h.2.2, h0, map_zero]
    exact zero_lt_one

omit hS in
theorem backwardOrbit_iterate_eq {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) (j : ℕ) (b : ℤ) :
    S.map_mem2^[j] (y b) = y (b - j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    have := hy.2 (b - ((j + 1 : ℕ) : ℤ))
    rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this

omit hS in
theorem backwardOrbit_meet {y y' : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) (hy' : S.isGenericBackwardOrbit y') {a : ℤ}
    (ha : y a = y' a) {c : ℤ} (hc : c ≤ a) : y c = y' c := by
  have h1 := S.backwardOrbit_iterate_eq hy (a - c).toNat a
  have h2 := S.backwardOrbit_iterate_eq hy' (a - c).toNat a
  have e : a - ((a - c).toNat : ℤ) = c := by omega
  rw [ha, h2, e] at h1
  exact h1.symm

omit hS in
theorem backwardOrbit_valuation_bound {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) {O : ValuationSubring Ω} (j : ℕ) :
    ∀ (b : ℤ) (E : Ideal S.R), IsValuationCenter O (y b) E →
      IsValuationCenter O (y (b - j)) (S.push^[j] E) ∧ (S.IsPrimeDivisor (S.push^[j] E) ↔ S.IsPrimeDivisor E) := by
  induction j with
  | zero => intro b E h; simpa using h
  | succ j ih =>
    intro b E h
    have hb : S.map_mem2 (y b) = y (b - 1) := by
      have := hy.2 (b - 1)
      rwa [sub_add_cancel] at this
    have h1 : IsValuationCenter O (y (b - 1)) (S.push E) := by rw [← hb]; exact S.point_valuation_ideal h
    obtain ⟨h2, h3⟩ := ih (b - 1) (S.push E) h1
    have hp := S.point_valuation_ideal_le (hy.1 b) h
    rw [Function.iterate_succ_apply]
    refine ⟨?_, h3.trans (S.push_isPrime hp.1 hp.2)⟩
    rwa [show b - ((j + 1 : ℕ) : ℤ) = b - 1 - j by push_cast; ring]

theorem IsAdmissibleZeta.symm {y y' : ℤ → S.ι → Ω} (h : S.IsAdmissibleZeta y y') : S.IsAdmissibleZeta y' y := by
  obtain ⟨a, ha⟩ := h.meet
  obtain ⟨C, hC, hx⟩ := h.exact
  refine ⟨h.targetCondition, h.hShift10, ⟨a, ha.symm⟩, ⟨C, hC, ?_⟩⟩
  intro b O D D' hD hc hc' hf hf'
  have hD' : S.IsPrimeDivisor D' := by
    obtain ⟨c1, d1⟩ := S.backwardOrbit_valuation_bound h.targetCondition (b - a).toNat b D hc
    obtain ⟨c2, d2⟩ := S.backwardOrbit_valuation_bound h.hShift10 (b - a).toNat b D' hc'
    have he : y (b - ((b - a).toNat : ℤ)) = y' (b - ((b - a).toNat : ℤ)) :=
      S.backwardOrbit_meet h.hShift10 h.targetCondition ha (by omega)
    rw [he] at c2
    rw [← d2, isValuationCenter_unique2 c2 c1, d1]
    exact hD
  exact (hx b O D' D hD' hc' hc hf' hf).symm
omit [IsAlgClosed k] hS in
theorem family_over_valuation {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

omit [IsAlgClosed k] hS in
theorem family_over_valuation_le {ι : Type} {O : ValuationSubring Ω} (hO : Over k O) {y : ι → Ω}
    (hy : ∀ i, y i ∈ O) : ∃ D : Ideal (MvPolynomial ι k), IsValuationCenter O y D := by
  refine ⟨{ carrier := {P | O.valuation (aeval y P) < 1}
            add_mem' := fun {a b} ha hb => ?_
            zero_mem' := by simp
            smul_mem' := fun c P hP => ?_ }, hO, hy, fun P => Iff.rfl⟩
  · change O.valuation (aeval y a) < 1 at ha
    change O.valuation (aeval y b) < 1 at hb
    show O.valuation (aeval y (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  · change O.valuation (aeval y P) < 1 at hP
    show O.valuation (aeval y (c • P)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
      (family_over_valuation hO hy c))) hP

omit [IsAlgClosed k] hS in
theorem family_divisor_bound {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O y D) : D.IsPrime := by
  obtain ⟨hO, hy, hD⟩ := h
  have hle : ∀ P, O.valuation (aeval y P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (family_over_valuation hO hy P)
  refine ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial ι k) ∈ D := by rw [htop]; exact Submodule.mem_top
    have := (hD 1).1 h1
    simp at this
  · rw [hD, hD]
    rw [hD, map_mul, map_mul] at hPQ
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have h1 := le_antisymm (hle P) hc.1
    have h2 := le_antisymm (hle Q) hc.2
    rw [h1, h2, one_mul] at hPQ
    exact lt_irrefl _ hPQ

omit [IsAlgClosed k] hS in
theorem isValuationCenter_unique3 {ι : Type} {O : ValuationSubring Ω} {y : ι → Ω}
    {D D' : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O y D) (h' : IsValuationCenter O y D') : D = D' := by
  ext P
  rw [h.2.2, h'.2.2]

omit [IsAlgClosed k] hS in
theorem point_divisor_bound {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D)
    (hy : S.On2 y) : S.I ≤ D := by
  intro P hP
  have h0 : aeval y P = 0 := RingHom.mem_ker.1 (hy hP)
  rw [h.2.2, h0]
  simp

omit [IsAlgClosed k] hS in
theorem point_divisor_bound_le {O : ValuationSubring Ω} {y : S.ι → Ω} {D : Ideal S.R} (h : IsValuationCenter O y D)
    (l : ℕ) : IsValuationCenter O (S.map_mem2^[l] y) (S.push^[l] D) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨hO, hy, hD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hO, fun i => family_over_valuation hO hy (S.F i), fun P => ?_⟩
    rw [PolarizedDynamicalSystem.push, Ideal.mem_comap, hD, aeval_bind₁]
    rfl

omit [IsAlgClosed k] hS in
theorem backwardOrbit_shift_eq {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) (c : ℤ) (j : ℕ) :
    S.map_mem2^[j] (y (c + j)) = y c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring,
      hy.2]
    exact ih

omit [IsAlgClosed k] hS in
theorem backwardOrbit_pair {y y' : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) (hy' : S.isGenericBackwardOrbit y') {a : ℤ}
    (h : y a = y' a) {m : ℤ} (hm : m ≤ a) : y m = y' m := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = m + j := ⟨(a - m).toNat, by omega⟩
  rw [← backwardOrbit_shift_eq S hy m j, ← backwardOrbit_shift_eq S hy' m j, h]

omit [IsAlgClosed k] hS in
theorem field_iterate_le_field (y : S.ι → Ω) (l : ℕ) : S.kerFixedField (S.map_mem2^[l] y) ≤ S.kerFixedField y := by
  induction l generalizing y with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    rw [PolarizedDynamicalSystem.kerFixedField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [← MvPolynomial.aeval_range]
    exact (AlgHom.mem_range _).2 ⟨S.F i, rfl⟩

omit [IsAlgClosed k] hS in
theorem algEquiv_fixes_point {τ : Ω ≃ₐ[k] Ω} {y : S.ι → Ω} (h : ∀ i, τ (y i) = y i) {x : Ω}
    (hx : x ∈ S.kerFixedField y) : τ x = x := by
  unfold PolarizedDynamicalSystem.kerFixedField at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap c => exact τ.commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

omit [IsAlgClosed k] hS in
theorem valuation_algEquiv_le (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x ≤ (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) ≤ O.valuation (τ z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨τ a, ValuationSubring.mem_comap.1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    refine ⟨⟨τ.symm a, ValuationSubring.mem_comap.2 (by simp)⟩, τ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, ha]

omit [IsAlgClosed k] hS in
theorem valuation_algEquiv_eq (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x z : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x = (O.comap (τ : Ω →+* Ω)).valuation z ↔
      O.valuation (τ x) = O.valuation (τ z) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_algEquiv_le, valuation_algEquiv_le]

omit [IsAlgClosed k] hS in
theorem valuation_algEquiv_apply (O : ValuationSubring Ω) (τ : Ω ≃ₐ[k] Ω) (x : Ω) :
    (O.comap (τ : Ω →+* Ω)).valuation x < 1 ↔ O.valuation (τ x) < 1 := by
  have := valuation_algEquiv_le O τ 1 x
  simp only [map_one] at this
  rw [← not_le, ← not_le, this]

omit [IsAlgClosed k] hS in
theorem family_algEquiv_valuation {ι : Type} {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {z : ι → Ω}
    {E : Ideal (MvPolynomial ι k)} (h : IsValuationCenter O (τ ∘ z) E) :
    IsValuationCenter (O.comap (τ : Ω →+* Ω)) z E := by
  obtain ⟨hO, hz, hE⟩ := h
  have key : ∀ P : MvPolynomial ι k, aeval (τ ∘ z) P = τ (aeval z P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  refine ⟨fun c => ValuationSubring.mem_comap.2 ?_, fun i => ValuationSubring.mem_comap.2 ?_,
    fun P => ?_⟩
  · simpa using hO c
  · simpa using hz i
  · rw [hE, key, valuation_algEquiv_apply]

omit hS in
theorem backwardOrbit_divisor_val {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) {O : ValuationSubring Ω} (hO : Over k O)
    {c : ℤ} (hc : ∀ i, y c i ∈ O) (j : ℕ) : ∀ i, y (c + j) i ∈ O := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    intro i
    have hon : S.On2 (y (c + (j + 1 : ℕ))) := (hy.1 _).ge
    have happ : S.map_mem2 (y (c + (j + 1 : ℕ))) = y (c + j) := by
      rw [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring]
      exact hy.2 _
    have hint := S.coord_isIntegral_on hon i
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range (S.map_mem2 (y (c + (j + 1 : ℕ))))), b ∈ O := by
      intro b hb
      rw [← MvPolynomial.aeval_range] at hb
      obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hb
      exact family_over_valuation hO (by rw [happ]; exact ih) P
    let φ : Algebra.adjoin k (Set.range (S.map_mem2 (y (c + (j + 1 : ℕ))))) →+* O :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (RingHom.ext fun _ => rfl) hint
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    have hx' : (x : Ω) = y (c + ((j + 1 : ℕ) : ℤ)) i := hx
    rw [← hx']
    exact x.2

omit hS in
theorem backwardOrbit_divisor_le {y : ℤ → S.ι → Ω} (hy : S.isGenericBackwardOrbit y) {O : ValuationSubring Ω} (c : ℤ) (j : ℕ)
    {E : Ideal S.R} (hE : IsValuationCenter O (y (c + j)) E) (hD : S.IsPrimeDivisor (S.push^[j] E)) : S.IsPrimeDivisor E := by
  induction j generalizing E with
  | zero => simpa using hD
  | succ j ih =>
    have h1 : IsValuationCenter O (y (c + j)) (S.push E) := by
      have := point_divisor_bound_le S hE 1
      simp only [Function.iterate_one] at this
      rwa [show c + ((j + 1 : ℕ) : ℤ) = c + j + 1 by push_cast; ring, hy.2] at this
    rw [Function.iterate_succ_apply] at hD
    exact (S.push_isPrime (family_divisor_bound hE) (point_divisor_bound S hE (hy.1 _).ge)).1 (ih h1 hD)

omit [IsAlgClosed k] hS in
theorem divisor_chain_iterate {C : Set (Ideal S.R)} {E : Ideal S.R} (l : ℕ) (h : S.GridBoundary C (S.push^[l] E)) :
    S.GridBoundary C E := by
  intro j c hc he
  apply h (l + j) c hc
  rw [Function.iterate_add_apply, he]

theorem divisor_infinite_preimages {D : Ideal S.R} (hD : S.IsPrimeDivisor D) (he : ¬ S.IsExceptional D) (j : ℕ) :
    S.IsPrimeDivisor (S.push^[j] D) ∧ ¬ S.IsExceptional (S.push^[j] D) := by
  induction j with
  | zero => simpa using ⟨hD, he⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(S.push_isPrime ih.1.1 ih.1.2.1).2 ih.1, ?_⟩
    rw [S.finitePreimages_push_of hS ih.1]
    exact ih.2

omit [IsAlgClosed k] hS in
theorem valuation_sets_trans {O : ValuationSubring Ω} {A B C : Set Ω} (h1 : valuesCoveredBy O A B)
    (h2 : valuesCoveredBy O B C) : valuesCoveredBy O A C := by
  intro x hx
  obtain ⟨b, hb, e⟩ := h1 x hx
  obtain ⟨c, hc, e'⟩ := h2 b hb
  exact ⟨c, hc, e.trans e'⟩

omit [IsAlgClosed k] hS in
theorem valuation_sets_algEquiv {O : ValuationSubring Ω} {τ : Ω ≃ₐ[k] Ω} {A A' B B' : Set Ω} (hA : A ⊆ A')
    (h1 : valuesCoveredBy (O.comap (τ : Ω →+* Ω)) A' B') (h2 : valuesCoveredBy (O.comap (τ : Ω →+* Ω)) B' B)
    (hfA : ∀ x ∈ A, τ x = x) (hfB : ∀ x ∈ B, τ x = x) : valuesCoveredBy O A B := by
  intro x hx
  obtain ⟨c, hc, e⟩ := h1 x (hA hx)
  obtain ⟨c', hc', e'⟩ := h2 c hc
  refine ⟨c', hc', ?_⟩
  have := (valuation_algEquiv_eq O τ x c').1 (e.trans e')
  rwa [hfA x hx, hfB c' hc'] at this

theorem IsAdmissibleZeta.trans [IsAlgClosed Ω] {y y' y'' : ℤ → S.ι → Ω} (h : S.IsAdmissibleZeta y y') (h' : S.IsAdmissibleZeta y' y'') :
    S.IsAdmissibleZeta y y'' := by
  classical
  obtain ⟨hy, hy', ⟨a, ha⟩, C, hC, hE⟩ := h
  obtain ⟨-, hDPrime, ⟨a', ha'⟩, C', hC', hRenamed⟩ := h'
  have hKf : (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}).Finite := (S.finite_nonLocal_divisors hS).image _
  refine ⟨hy, hDPrime, ⟨min a a', ?_⟩, C ∪ C' ∪ S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c},
    (hC.union hC').union hKf, ?_⟩
  · rw [backwardOrbit_pair S hy hy' ha (min_le_left _ _), backwardOrbit_pair S hy' hDPrime ha' (min_le_right _ _)]
  intro b O D D'' hD hc hCPrime hf hf''
  have hfr : ∀ {E : Ideal S.R}, S.GridBoundary (C ∪ C' ∪ S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) E →
      S.GridBoundary (C ∪ C') E ∧ S.GridBoundary (S.push '' {c | S.IsPrimeDivisor c ∧ S.IsRamified2 c}) E :=
    fun hE => ⟨fun j c hc => hE j c (Or.inl hc), fun j c hc => hE j c (Or.inr hc)⟩
  obtain ⟨m, hMLeA, hMLeAPrime, hmb⟩ : ∃ m, m ≤ a ∧ m ≤ a' ∧ m ≤ b :=
    ⟨min (min a a') b, by omega, by omega, by omega⟩
  have hm : y m = y' m := backwardOrbit_pair S hy hy' ha hMLeA
  obtain ⟨offset, rfl⟩ : ∃ j : ℕ, b = m + j := ⟨(b - m).toNat, by omega⟩
  have hLocalY : IsValuationCenter O (y m) (S.push^[offset] D) := by
    have := point_divisor_bound_le S hc offset
    rwa [backwardOrbit_shift_eq S hy] at this
  obtain ⟨hX2, hXm⟩ := divisor_infinite_preimages S hS hD (S.gridBoundary_divisor hS hD (hfr hf).2) offset
  have hLocalYPrime : IsValuationCenter O (y' m) (S.push^[offset] D) := by rw [← hm]; exact hLocalY
  let L : Finset Ω := Finset.univ.image (y (m + offset)) ∪ Finset.univ.image (y'' (m + offset))
  obtain ⟨b₀, hb₀⟩ := S.eventually_exists_conjugate_grid_boundary hS hy' m O hX2 hLocalYPrime hXm L (C ∪ C') (hC.union hC')
  obtain ⟨l, hl⟩ : ∃ l : ℕ, max b₀ (m + offset) = m + offset + l :=
    ⟨(max b₀ (m + offset) - (m + offset)).toNat, by omega⟩
  obtain ⟨τ, E', hL, hTauSpec, hELocal2, hTauRest⟩ := hb₀ (m + offset + l) (by omega)
  have hfix : ∀ i, τ (y (m + offset) i) = y (m + offset) i := fun i => hL _ (by simp [L])
  have hFixYDoublePrime : ∀ i, τ (y'' (m + offset) i) = y'' (m + offset) i := fun i => hL _ (by simp [L])
  have hOverComap : Over k (O.comap (τ : Ω →+* Ω)) := fun c =>
    ValuationSubring.mem_comap.2 (by simpa using hc.1 c)
  have hYMem : ∀ i, y (m + offset) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hfix i] using hc.2.1 i)
  have hY2Mem : ∀ i, y'' (m + offset) i ∈ O.comap (τ : Ω →+* Ω) := fun i =>
    ValuationSubring.mem_comap.2 (by simpa [hFixYDoublePrime i] using hCPrime.2.1 i)
  obtain ⟨E, hESpec⟩ := family_over_valuation_le hOverComap (backwardOrbit_divisor_val S hy hOverComap hYMem l)
  obtain ⟨E'', hEDoublePrimeSpec⟩ := family_over_valuation_le hOverComap (backwardOrbit_divisor_val S hDPrime hOverComap hY2Mem l)
  have hComapEPrime : IsValuationCenter (O.comap (τ : Ω →+* Ω)) (y' (m + offset + l)) E' := family_algEquiv_valuation hELocal2
  have hLocalComap : IsValuationCenter (O.comap (τ : Ω →+* Ω)) (y (m + offset)) D :=
    family_algEquiv_valuation (by rwa [show (τ ∘ y (m + offset)) = y (m + offset) from funext hfix])
  have hComapDDoublePrime : IsValuationCenter (O.comap (τ : Ω →+* Ω)) (y'' (m + offset)) D'' :=
    family_algEquiv_valuation (by rwa [show (τ ∘ y'' (m + offset)) = y'' (m + offset) from funext hFixYDoublePrime])
  have hLocalYPComap : IsValuationCenter (O.comap (τ : Ω →+* Ω)) (y' m) (S.push^[offset] D) :=
    family_algEquiv_valuation (by rwa [show (τ ∘ y' m) = y' m from funext hTauSpec])
  have hPushE : S.push^[l] E = D := by
    have := point_divisor_bound_le S hESpec l
    rw [backwardOrbit_shift_eq S hy] at this
    exact isValuationCenter_unique3 this hLocalComap
  have hPushEDoublePrime : S.push^[l] E'' = D'' := by
    have := point_divisor_bound_le S hEDoublePrimeSpec l
    rw [backwardOrbit_shift_eq S hDPrime] at this
    exact isValuationCenter_unique3 this hComapDDoublePrime
  have hIndexEq : m + offset + l = m + ((offset + l : ℕ) : ℤ) := by push_cast; ring
  have hComapEPrimeCast : IsValuationCenter (O.comap (τ : Ω →+* Ω)) (y' (m + ((offset + l : ℕ) : ℤ))) E' := by
    rw [← hIndexEq]; exact hComapEPrime
  have hPushEPrime : S.push^[offset + l] E' = S.push^[offset] D := by
    have := point_divisor_bound_le S hComapEPrimeCast (offset + l)
    rw [backwardOrbit_shift_eq S hy'] at this
    exact isValuationCenter_unique3 this hLocalYPComap
  have hDE : S.IsPrimeDivisor E := backwardOrbit_divisor_le S hy (m + offset) l hESpec (by rw [hPushE]; exact hD)
  have hBetweenEPrime : S.IsPrimeDivisor E' := backwardOrbit_divisor_le S hy' m (offset + l) hComapEPrimeCast (by rw [hPushEPrime]; exact hX2)
  have hfE := hfr (divisor_chain_iterate S l (by rw [hPushE]; exact hf))
  have hFreeAux := hfr (divisor_chain_iterate S l (by rw [hPushEDoublePrime]; exact hf''))
  obtain ⟨e1, e2⟩ := hE (m + offset + l) _ E E' hDE hESpec hComapEPrime
    (fun j c hc => hfE.1 j c (Or.inl hc)) (fun j c hc => hTauRest j c (Or.inl hc))
  obtain ⟨hMulLe63, hEvalEq58⟩ := hRenamed (m + offset + l) _ E' E'' hBetweenEPrime hComapEPrime hEDoublePrimeSpec
    (fun j c hc => hTauRest j c (Or.inr hc)) (fun j c hc => hFreeAux.1 j c (Or.inr hc))
  have hd := S.gp_valuation_iterate hS (l := l) (hy.1 (m + offset + l)) hD
    (by rw [backwardOrbit_shift_eq S hy]; exact hLocalComap) (hfr hf).2
  have hm' : y' m = y'' m := backwardOrbit_pair S hy' hDPrime ha' hMLeAPrime
  have hPushEq2 : S.push^[offset] D'' = S.push^[offset] D := by
    have := point_divisor_bound_le S hCPrime offset
    rw [backwardOrbit_shift_eq S hDPrime, ← hm', ← hm] at this
    exact isValuationCenter_unique3 this hLocalY
  have hBetween : S.IsPrimeDivisor D'' := backwardOrbit_divisor_le S hDPrime m offset hCPrime (by rw [hPushEq2]; exact hX2)
  have hAux := S.gp_valuation_iterate hS (l := l) (hDPrime.1 (m + offset + l)) hBetween
    (by rw [backwardOrbit_shift_eq S hDPrime]; exact hComapDDoublePrime) (hfr hf'').2
  rw [backwardOrbit_shift_eq S hy] at hd
  rw [backwardOrbit_shift_eq S hDPrime] at hAux
  refine ⟨valuation_sets_algEquiv (fun x hx => ?_) (valuation_sets_trans hMulLe63 e1) hd
      (fun x hx => algEquiv_fixes_point S hFixYDoublePrime hx) (fun x hx => algEquiv_fixes_point S hfix hx),
    valuation_sets_algEquiv (fun x hx => ?_) (valuation_sets_trans e2 hEvalEq58) hAux
      (fun x hx => algEquiv_fixes_point S hfix hx) (fun x hx => algEquiv_fixes_point S hFixYDoublePrime hx)⟩
  · have h1 := field_iterate_le_field S (y'' (m + offset + l)) l
    rw [backwardOrbit_shift_eq S hDPrime] at h1
    exact h1 hx
  · have h1 := field_iterate_le_field S (y (m + offset + l)) l
    rw [backwardOrbit_shift_eq S hy] at h1
    exact h1 hx
omit [IsAlgClosed k] hS in
theorem field_triple_embed {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : defectIdeal k u = defectIdeal k w) (P : MvPolynomial J k) :
    aeval u P = 0 ↔ aeval w P = 0 := by
  have h1 : P ∈ defectIdeal k u ↔ P ∈ defectIdeal k w := by rw [hq]
  simpa [defectIdeal, RingHom.mem_ker] using h1

omit [IsAlgClosed k] hS in
theorem valuation_ratio_le {L : Type} [Field L] (V : ValuationSubring L) (a b : L) :
    V.valuation a = V.valuation b ↔ (a = 0 ↔ b = 0) ∧ a / b ∈ V ∧ b / a ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · simp
  · constructor
    · intro h; exact absurd h.symm ((Valuation.ne_zero_iff _).2 hb)
    · rintro ⟨h, -⟩; exact absurd (h.1 rfl) hb
  · constructor
    · intro h; exact absurd h ((Valuation.ne_zero_iff _).2 ha)
    · rintro ⟨h, -⟩; exact absurd (h.2 rfl) ha
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    have pb : 0 < V.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ pb, div_le_one₀ pa, le_antisymm_iff]
    simp [ha, hb]

omit [IsAlgClosed k] hS in
theorem valuation_inv_le {L : Type} [Field L] (V : ValuationSubring L) (a : L) :
    V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have pa : 0 < V.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
    rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ pa]
    simp [ha]

omit [IsAlgClosed k] hS in
theorem field_triple_compat {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    (u : J → L') (w : J → L) (hq : defectIdeal k u = defectIdeal k w) (O : ValuationSubring L') :
    ∃ O₁ : ValuationSubring L, ∀ P Q : MvPolynomial J k,
      (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁) := by
  classical
  have : (defectIdeal k u).IsPrime := RingHom.ker_isPrime _
  let liftU : (MvPolynomial J k ⧸ defectIdeal k u) →+* L' :=
    Ideal.Quotient.lift (defectIdeal k u) (aeval u : MvPolynomial J k →ₐ[k] L').toRingHom
      (fun a ha => (RingHom.mem_ker).1 ha)
  let liftW : (MvPolynomial J k ⧸ defectIdeal k u) →+* L :=
    Ideal.Quotient.lift (defectIdeal k u) (aeval w : MvPolynomial J k →ₐ[k] L).toRingHom
      (fun a ha => (RingHom.mem_ker).1 (show a ∈ defectIdeal k w from hq ▸ ha))
  have hgu : Function.Injective liftU := by
    refine (injective_iff_map_eq_zero liftU).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((RingHom.mem_ker).2 ha)
  have hInjective : Function.Injective liftW := by
    refine (injective_iff_map_eq_zero liftW).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq ▸ (RingHom.mem_ker).2 ha)
  let K := FractionRing (MvPolynomial J k ⧸ defectIdeal k u)
  let liftFracU : K →+* L' := IsFractionRing.lift hgu
  let liftFracW : K →+* L := IsFractionRing.lift hInjective
  have hu : ∀ P : MvPolynomial J k,
      liftFracU (algebraMap _ K (Ideal.Quotient.mk (defectIdeal k u) P)) = aeval u P := fun P => by
    show IsFractionRing.lift hgu _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hw : ∀ P : MvPolynomial J k,
      liftFracW (algebraMap _ K (Ideal.Quotient.mk (defectIdeal k u) P)) = aeval w P := fun P => by
    show IsFractionRing.lift hInjective _ = _
    rw [IsFractionRing.lift_algebraMap]; rfl
  let R := O.comap liftFracU
  obtain ⟨O₁, hO1Spec, hloc⟩ := IsLocalRing.exists_factor_valuationRing (liftFracW.comp (algebraMap R K))
  have key : ∀ x : K, x ∈ R ↔ liftFracW x ∈ O₁ := by
    intro x
    refine ⟨fun hx => hO1Spec ⟨x, hx⟩, fun hx => ?_⟩
    by_contra hxR
    have hx0 : x ≠ 0 := fun h => hxR (h ▸ R.zero_mem)
    have hi : x⁻¹ ∈ R := (R.mem_or_inv_mem x).resolve_left hxR
    have hunit : IsUnit (⟨x⁻¹, hi⟩ : R) := by
      refine hloc.map_nonunit _ (isUnit_iff_exists_inv.2 ⟨⟨liftFracW x, hx⟩, Subtype.ext ?_⟩)
      show liftFracW x⁻¹ * liftFracW x = 1
      rw [map_inv₀, inv_mul_cancel₀ ((map_ne_zero liftFracW).2 hx0)]
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.1 hunit
    have hs' : x⁻¹ * (s : K) = 1 := congrArg Subtype.val hs
    have hsx : (s : K) = x := by
      calc (s : K) = x * (x⁻¹ * s) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hs', mul_one]
    exact hxR (hsx ▸ s.2)
  refine ⟨O₁, fun P Q => ?_⟩
  rw [← hu P, ← hu Q, ← hw P, ← hw Q, ← map_div₀ liftFracU, ← map_div₀ liftFracW, ← key]
  exact ValuationSubring.mem_comap.symm

omit [IsAlgClosed k] hS in
theorem field_triple_eq {L L' J : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : defectIdeal k u = defectIdeal k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (P Q P' Q' : MvPolynomial J k) :
    O.valuation (aeval u P / aeval u Q) = O.valuation (aeval u P' / aeval u Q') ↔
      O₁.valuation (aeval w P / aeval w Q) = O₁.valuation (aeval w P' / aeval w Q') := by
  have hDataZ := field_triple_embed hq
  have e1 := T (P * Q') (Q * P')
  have e2 := T (P' * Q) (Q' * P)
  simp only [map_mul] at e1 e2
  rw [valuation_ratio_le, valuation_ratio_le]
  simp only [div_div_div_eq]
  rw [e1, e2, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, hDataZ, hDataZ, hDataZ, hDataZ]

omit [IsAlgClosed k] hS in
theorem field_triple_family {L L' J σ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : defectIdeal k u = defectIdeal k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (D : Ideal (MvPolynomial σ k)) (hc : IsValuationCenter O (u ∘ f) D) : IsValuationCenter O₁ (w ∘ f) D := by
  have hDataZ := field_triple_embed hq
  have hle : ∀ P : MvPolynomial J k, aeval u P ∈ O ↔ aeval w P ∈ O₁ := fun P => by simpa using T P 1
  have hlt : ∀ P : MvPolynomial J k,
      O.valuation (aeval u P) < 1 ↔ O₁.valuation (aeval w P) < 1 := fun P => by
    have h1 : (aeval u P)⁻¹ ∈ O ↔ (aeval w P)⁻¹ ∈ O₁ := by simpa using T 1 P
    rw [valuation_inv_le, valuation_inv_le, hDataZ P, h1]
  unfold IsValuationCenter Over at hc ⊢
  refine ⟨fun a => ?_, fun i => ?_, fun P => ?_⟩
  · simpa using (hle (C a)).1 (by simpa using hc.1 a)
  · simpa using (hle (X (f i))).1 (by simpa using hc.2.1 i)
  · rw [hc.2.2 P, ← aeval_rename, ← aeval_rename]
    exact hlt _

omit [IsAlgClosed k] hS in
theorem field_triple_family_two {L L' J σ τ : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L']
    {u : J → L'} {w : J → L} (hq : defectIdeal k u = defectIdeal k w) {O : ValuationSubring L'}
    {O₁ : ValuationSubring L}
    (T : ∀ P Q : MvPolynomial J k, (aeval u P / aeval u Q ∈ O ↔ aeval w P / aeval w Q ∈ O₁))
    (f : σ → J) (g : τ → J)
    (h : valuesCoveredBy O₁ (adjoin k (Set.range (w ∘ f)) : IntermediateField k L)
      (adjoin k (Set.range (w ∘ g)) : IntermediateField k L)) :
    valuesCoveredBy O (adjoin k (Set.range (u ∘ f)) : IntermediateField k L')
      (adjoin k (Set.range (u ∘ g)) : IntermediateField k L') := by
  intro a ha
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ a).1 ha
  obtain ⟨b, hb, hWitness⟩ := h (aeval w (rename f P) / aeval w (rename f Q))
    ((IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P, Q, by simp [aeval_rename]⟩)
  obtain ⟨P', Q', rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ b).1 hb
  refine ⟨aeval (u ∘ g) P' / aeval (u ∘ g) Q',
    (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨P', Q', rfl⟩, ?_⟩
  have := (field_triple_eq hq T (rename f P) (rename f Q) (rename g P') (rename g Q')).2
    (by simpa [aeval_rename] using hWitness)
  simpa [aeval_rename] using this

theorem IsAdmissibleZeta.map_algHom2 {Ω' : Type} [Field Ω'] [Algebra k Ω'] {y y' : ℤ → S.ι → Ω} {z z' : ℤ → S.ι → Ω'} (h : S.IsAdmissibleZeta y y')
    (hz : S.isGenericBackwardOrbit z) (hz' : S.isGenericBackwardOrbit z') (c : ℤ)
    (hi : ∀ b, defectIdeal k (Sum.elim (z b) (z' b)) = defectIdeal k (Sum.elim (y (b + c)) (y' (b + c)))) : S.IsAdmissibleZeta z z' := by
  obtain ⟨C, hC, hE⟩ := h.exact
  refine ⟨hz, hz', ?_, C, hC, ?_⟩
  · obtain ⟨a, ha⟩ := h.meet
    refine ⟨a - c, funext fun i => ?_⟩
    have hmem : (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (S.ι ⊕ S.ι) k) ∈
        defectIdeal k (Sum.elim (z (a - c)) (z' (a - c))) := by
      rw [hi, sub_add_cancel]
      simp [defectIdeal, RingHom.mem_ker, ha]
    simpa [defectIdeal, RingHom.mem_ker, sub_eq_zero] using hmem
  · intro b O D D' hD hc hc' hf hf'
    obtain ⟨O₁, T⟩ := field_triple_compat (Sum.elim (z b) (z' b))
      (Sum.elim (y (b + c)) (y' (b + c))) (hi b) O
    have h₁ := field_triple_family (hi b) T Sum.inl D hc
    have h₂ := field_triple_family (hi b) T Sum.inr D' hc'
    obtain ⟨e₁, e₂⟩ := hE (b + c) O₁ D D' hD h₁ h₂ hf hf'
    exact ⟨field_triple_family_two (hi b) T Sum.inr Sum.inl e₁, field_triple_family_two (hi b) T Sum.inl Sum.inr e₂⟩

end
end BoundContext.PolarizedDynamicalSystem

namespace BoundContext.Scheme2
variable {k : Type} [Field k] [IsAlgClosed k] (S : Scheme2 k) {D : Ideal S.R}
theorem homogeneous_bind_degree {σ : Type} {d : ℕ} (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) {P : MvPolynomial σ k} {m : ℕ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.bind₁ F P).IsHomogeneous (d * m) :=
  hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ r) hF

theorem homogeneous_bind_pos {σ : Type} {d : ℕ} (hd : 0 < d) (F : σ → MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous d) (P : MvPolynomial σ k) (m : ℕ) :
    MvPolynomial.homogeneousComponent (d * m) (MvPolynomial.bind₁ F P) =
      MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent m P) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  simp only [map_sum]
  have h : ∀ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.homogeneousComponent (d * m)
          (MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P)) =
        if m = i then MvPolynomial.bind₁ F (MvPolynomial.homogeneousComponent i P) else 0 := by
    intro i _
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (homogeneous_bind_degree F hF (MvPolynomial.homogeneousComponent_isHomogeneous i P)))]
    by_cases hmi : m = i
    · simp [hmi]
    · have hNonzero : d * m ≠ d * i := fun h => hmi (Nat.eq_of_mul_eq_mul_left hd h)
      simp [hmi, hNonzero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    rw [Finset.mem_range, not_lt] at hm
    omega

theorem homogeneous_ideal_prime {σ : Type} (A : Ideal (MvPolynomial σ k)) (hA : A.IsPrime) :
    ∃ E : Ideal (MvPolynomial σ k), E.IsPrime ∧ E ≤ A ∧ Hom E ∧
      ∀ (P : MvPolynomial σ k) (m : ℕ), P.IsHomogeneous m → P ∈ A → P ∈ E := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨(A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).toIdeal,
    hA.homogeneousCore, A.toIdeal_homogeneousCore_le _, ?_, ?_⟩
  · intro P hP m
    have h1 := (A.homogeneousCore (MvPolynomial.homogeneousSubmodule σ k)).isHomogeneous m hP
    have h2 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ k) P m :
        MvPolynomial σ k) = MvPolynomial.homogeneousComponent m P :=
      MvPolynomial.decomposition.decompose'_apply P m
    rwa [h2] at h1
  · intro P m hP hHomog
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hP⟩ hHomog

theorem exists_integral_relation2 (P : S.R) : ∃ (N : ℕ) (a : ℕ → S.R),
    P ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * P ^ j ∈ S.I := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toPolarizedDynamicalSystem.exists_restricted_action
  have hOn : S.On2 y := hy.ge
  have hint := S.toPolarizedDynamicalSystem.coord_isIntegral_on hOn
  have hx : IsIntegral (Algebra.adjoin k (Set.range (S.map_mem2 y))) (MvPolynomial.aeval y P) := by
    have hle : Algebra.adjoin k (Set.range y) ≤
        (integralClosure (Algebra.adjoin k (Set.range (S.map_mem2 y))) Ω).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hint i)
    have hmem : MvPolynomial.aeval y P ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
    exact hle hmem
  obtain ⟨p, hMapMonic4, hp⟩ := hx
  have hc : ∀ j, ∃ a : S.R,
      MvPolynomial.aeval y (MvPolynomial.bind₁ S.F a) = ((p.coeff j : _) : Ω) := by
    intro j
    have hj : ((p.coeff j : _) : Ω) ∈ (MvPolynomial.aeval (R := k) (S.map_mem2 y)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨a, ha⟩ := hj
    exact ⟨a, by rw [MvPolynomial.aeval_bind₁]; exact ha⟩
  choose a ha using hc
  refine ⟨p.natDegree, a, ?_⟩
  rw [← hy]
  show _ ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp only [map_add, map_sum, map_mul, map_pow, ha]
  rw [hMapMonic4.as_sum] at hp
  simpa [Polynomial.eval₂_finsetSum] using hp

theorem prime_point_witness {E : Ideal S.R} (hE : E.IsPrime) (hI : S.I ≤ E) (hLeD2 : E ≤ D)
    (hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E) : D ≤ E := by
  intro x hx
  by_contra hxE
  obtain ⟨N, a, hN⟩ := exists_integral_relation2 S x
  have key : ∀ (N : ℕ) (a : ℕ → S.R),
      x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a j) * x ^ j ∈ E → False := by
    intro N
    induction N with
    | zero =>
      intro a h
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      exact hE.ne_top ((Ideal.eq_top_iff_one _).2 h)
    | succ N ih =>
      intro a h
      have hsplit : x ^ (N + 1) + ∑ j ∈ Finset.range (N + 1),
          MvPolynomial.bind₁ S.F (a j) * x ^ j =
          x * (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) +
            MvPolynomial.bind₁ S.F (a 0) := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        have e : ∀ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ (j + 1) =
            x * (MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) := fun j _ => by ring
        rw [Finset.sum_congr rfl e]
        ring
      rw [hsplit] at h
      have hBindMem : MvPolynomial.bind₁ S.F (a 0) ∈ D := by
        have h1 := D.sub_mem (hLeD2 h) (D.mul_mem_right
          (x ^ N + ∑ j ∈ Finset.range N, MvPolynomial.bind₁ S.F (a (j + 1)) * x ^ j) hx)
        simpa using h1
      have h1 := E.sub_mem h (hc _ hBindMem)
      simp only [add_sub_cancel_right] at h1
      rcases hE.mem_or_mem h1 with h2 | h2
      · exact hxE h2
      · exact ih (fun j => a (j + 1)) h2
  exact key N a (hI hN)

theorem hom_push_iff (h : D.IsPrime) (h' : S.I ≤ D) : Hom (S.push D) ↔ Hom D := by
  have hd : 0 < S.d := by have := S.two_le; omega
  constructor
  · intro hQ
    obtain ⟨E, hE, hLeD2, hEAux13, hHomogSpec⟩ := homogeneous_ideal_prime D h
    have hsum : ∀ P : S.R, (∀ m, MvPolynomial.homogeneousComponent m P ∈ E) → P ∈ E :=
      fun P hP => by
        rw [← MvPolynomial.sum_homogeneousComponent P]
        exact E.sum_mem fun m _ => hP m
    have hIE : S.I ≤ E := fun P hP => hsum P fun m =>
      hHomogSpec _ m (MvPolynomial.homogeneousComponent_isHomogeneous m P) (h' (S.hom P hP m))
    have hc : ∀ P, MvPolynomial.bind₁ S.F P ∈ D → MvPolynomial.bind₁ S.F P ∈ E := by
      intro P hP
      have hPQ : P ∈ S.push D := hP
      rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
      exact E.sum_mem fun m _ => hHomogSpec _ (S.d * m)
        (homogeneous_bind_degree S.F S.mapFilt (MvPolynomial.homogeneousComponent_isHomogeneous m P))
        (hQ P hPQ m)
    have hDE := prime_point_witness S hE hIE hLeD2 hc
    intro P hP m
    exact hLeD2 (hEAux13 P (hDE hP) m)
  · intro hD P hP m
    show MvPolynomial.bind₁ S.F (MvPolynomial.homogeneousComponent m P) ∈ D
    rw [← homogeneous_bind_pos hd S.F S.mapFilt]
    exact hD _ hP _
theorem domain_trdeg_lemma {κ A : Type} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    [Algebra.FiniteType κ A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    Algebra.trdeg κ (A ⧸ P) < Algebra.trdeg κ A := by
  classical
  have hft : Algebra.FiniteType κ (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (A ⧸ P)
  have hfin : Algebra.trdeg κ (A ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard : Cardinal.mk s = Algebra.trdeg κ (A ⧸ P) := by
    simpa using hs.lift_cardinalMk_eq_trdeg
  have hsfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ hfin)
  have : Finite s := hsfin.to_subtype
  have hx : ∀ a : s, ∃ b : A, Ideal.Quotient.mk P b = a := fun a => Ideal.Quotient.mk_surjective _
  choose x hx using hx
  have hcomp : (Ideal.Quotient.mkₐ κ P) ∘ x = ((↑) : s → A ⧸ P) := funext fun a => hx a
  have hind : AlgebraicIndependent κ x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ κ P) (by rw [hcomp]; exact hs.1)
  by_contra hle
  rw [not_lt] at hle
  have hb : IsTranscendenceBasis κ x :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (hle.trans hcard.ge)
  have := hb.isAlgebraic
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hNonzero : P.under (Algebra.adjoin κ (Set.range x)) ≠ ⊥ :=
    Ideal.under_ne_bot_of_algebraic_mem hp0 hpP (Algebra.IsAlgebraic.isAlgebraic p)
  obtain ⟨b, hBMem, hNonzero46⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
  have hBRange : (b : A) ∈ (MvPolynomial.aeval (R := κ) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
  obtain ⟨f, hf⟩ := hBRange
  change MvPolynomial.aeval x f = (b : A) at hf
  have hAevalZero : MvPolynomial.aeval ((Ideal.Quotient.mkₐ κ P) ∘ x) f = 0 := by
    rw [show ((Ideal.Quotient.mkₐ κ P) ∘ x) = fun i => Ideal.Quotient.mkₐ κ P (x i) from rfl,
      ← MvPolynomial.comp_aeval_apply, hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hBMem
  rw [hcomp] at hAevalZero
  have hFormNe : f = 0 := hs.1 (by rw [hAevalZero, map_zero])
  apply hNonzero46
  apply Subtype.ext
  simp [← hf, hFormNe]

theorem prime_ideals_le {κ σ : Type} [Field κ] [Finite σ] {P Q : Ideal (MvPolynomial σ κ)}
    [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    Algebra.trdeg κ (MvPolynomial σ κ ⧸ Q) < Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  classical
  have hft : Algebra.FiniteType κ (MvPolynomial σ κ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ P) (Ideal.Quotient.mkₐ_surjective κ P)
  have hprime : (Q.map (Ideal.Quotient.mkₐ κ P)).IsPrime :=
    Ideal.map_isPrime_of_surjective (Ideal.Quotient.mkₐ_surjective κ P)
      (by show RingHom.ker (Ideal.Quotient.mk P) ≤ Q; rw [Ideal.mk_ker]; exact h.le)
  obtain ⟨q, hQMem, hQNotMem⟩ := SetLike.exists_of_lt h
  have hbot : Q.map (Ideal.Quotient.mkₐ κ P) ≠ ⊥ := by
    intro hq
    have : Ideal.Quotient.mkₐ κ P q ∈ Q.map (Ideal.Quotient.mkₐ κ P) := Ideal.mem_map_of_mem _ hQMem
    rw [hq, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hQNotMem this
  have := domain_trdeg_lemma (κ := κ) (Q.map (Ideal.Quotient.mkₐ κ P)) hbot
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ κ h.le).trdeg_eq] at this


theorem divisor_homogeneous_mem (h : S.IsPrimeDivisor D) {g : S.R} {m : ℕ} (hg : g.IsHomogeneous m) (hI : g ∉ S.I) (hD : g ∈ D) : Hom D := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := S.ι) (R := k)
  obtain ⟨hIdeal11, hID, hNotHomog⟩ := h
  have hDecompose : ∀ (r : S.R) (i : ℕ),
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule S.ι k) r i : S.R) =
        MvPolynomial.homogeneousComponent i r :=
    fun r i => MvPolynomial.decomposition.decompose'_apply r i
  have hHomogI : S.I.IsHomogeneous (MvPolynomial.homogeneousSubmodule S.ι k) := by
    intro i r hr
    rw [hDecompose]
    exact S.hom r hr i
  set C := (D.homogeneousCore (MvPolynomial.homogeneousSubmodule S.ι k)).toIdeal with hCEq
  have hCPrime2 : C.IsPrime := hIdeal11.homogeneousCore
  have hILeC : S.I ≤ C := by
    have := Ideal.homogeneousCore_mono (MvPolynomial.homogeneousSubmodule S.ι k) hID
    rw [← hHomogI.toIdeal_homogeneousCore_eq_self]
    exact this
  have hGMemC : g ∈ C :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨m, (MvPolynomial.mem_homogeneousSubmodule m g).mpr hg⟩ hD
  have hCD : C ≤ D := Ideal.toIdeal_homogeneousCore_le _ D
  have hCEqD : C = D := by
    by_contra hNonzero
    have hCLtD : C < D := lt_of_le_of_ne hCD hNonzero
    have hILtC : S.I < C := lt_of_le_of_ne hILeC (fun he => hI (he ▸ hGMemC))
    have := S.prime
    have h1 := prime_ideals_le hCLtD
    have h2 := prime_ideals_le hILtC
    obtain ⟨K, _, _, _, z, hz⟩ := BoundContext.D.trivialAbelianVariety (k := k) S.prime
    have hOn : S.On2 z := hz.ge
    have hgen := (S.toPolarizedDynamicalSystem.generalPosition_iff hOn).mp hz
    rw [BoundContext.D.trdeg_eq_of_generators, hz] at hgen
    rw [hgen] at h2
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (h2.trans Cardinal.natCast_lt_aleph0)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (h1.trans (hb ▸ Cardinal.natCast_lt_aleph0))
    rw [ha, hb] at h1
    rw [hb] at h2
    rw [ha] at hNotHomog
    have e1 : a < b := by exact_mod_cast h1
    have e2 : b < S.n := by exact_mod_cast h2
    have hMulLe63 : a + 1 = S.n := by exact_mod_cast hNotHomog
    omega
  intro P hP i
  have := ((Ideal.IsHomogeneous.iff_eq _ D).mpr hCEqD) i hP
  rwa [hDecompose] at this
open MvPolynomial in
theorem scale_bind_mem {K ι : Type} [Field K] (a : K) {Q : MvPolynomial ι K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : bind₁ (fun i => C a * X i) Q = C (a ^ m) * Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hIndexWeightEq : s.degree = m := by
    have := hQ (mem_support_iff.mp hs)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [bind₁_monomial, monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, hIndexWeightEq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_comm (Q.coeff s)]

open MvPolynomial in
theorem scale_bind_comp {K ι : Type} [Field K] (a : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (a ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    scale_bind_mem a (homogeneousComponent_isHomogeneous j P)

open MvPolynomial in
theorem scale_bind_mul {K ι : Type} [Field K] (a b : K) (P : MvPolynomial ι K) :
    bind₁ (fun i => C a * X i) (bind₁ (fun i => C b * X i) P) =
      bind₁ (fun i => C (a * b) * X i) P := by
  rw [bind₁_bind₁]
  refine congrArg (fun f => bind₁ f P) (funext fun i => ?_)
  simp only [map_mul, bind₁_C_right, bind₁_X_right]
  ring

open MvPolynomial in
theorem scale_bind_one {K ι : Type} [Field K] (P : MvPolynomial ι K) :
    bind₁ (fun i => C (1 : K) * X i) P = P := by
  simp only [map_one, one_mul]
  exact congrArg (fun f : MvPolynomial ι K →ₐ[K] MvPolynomial ι K => f P) bind₁_X_left

open MvPolynomial in
theorem scale_aeval {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω)
    (P : MvPolynomial ι K) :
    aeval y (bind₁ (fun i => C a * X i) P) = aeval (fun i => algebraMap K Ω a * y i) P := by
  rw [aeval_bind₁]
  refine congrArg (fun f => aeval f P) (funext fun i => ?_)
  simp

omit [IsAlgClosed k] in
open MvPolynomial in
theorem scale_mem_ideal (S : Scheme2 k) (a : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C a * X i) P ∈ S.I := by
  rw [scale_bind_comp]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem scale_comap_ideal (S : Scheme2 k) {a : k} (ha : a ≠ 0) :
    S.I.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R) = S.I := by
  ext P
  rw [Ideal.mem_comap]
  refine ⟨fun h => ?_, scale_mem_ideal S a⟩
  have := scale_mem_ideal S a⁻¹ h
  rwa [scale_bind_mul, inv_mul_cancel₀ ha, scale_bind_one] at this

open MvPolynomial in
theorem scale_aeval_eq {K ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (a : K) (y : ι → Ω) :
    defectIdeal K (fun i => algebraMap K Ω a * y i) =
      (defectIdeal K y).comap (bind₁ (fun i => C a * X i) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) := by
  ext P
  simp only [defectIdeal, RingHom.mem_ker, Ideal.mem_comap, scale_aeval]

omit [IsAlgClosed k] in
theorem scale_on (S : Scheme2 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) {w : S.ι → Ω}
    (h : S.On2 w) : S.On2 (fun i => algebraMap k Ω a * w i) := by
  intro P hP
  show P ∈ defectIdeal k (fun i => algebraMap k Ω a * w i)
  rw [scale_aeval_eq, Ideal.mem_comap]
  exact h (scale_mem_ideal S a hP)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem scale_generalPosition (S : Scheme2 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (w : S.ι → Ω) :
    S.map_mem2 (fun i => algebraMap k Ω a * w i) = fun i => algebraMap k Ω (a ^ S.d) * S.map_mem2 w i := by
  funext i
  simp only [PolarizedDynamicalSystem.map_mem2]
  rw [← scale_aeval, scale_bind_mem a (S.mapFilt i), map_mul, aeval_C]

omit [IsAlgClosed k] in
theorem scale_map (S : Scheme2 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k) (l : ℕ) (w : S.ι → Ω) :
    S.map_mem2^[l] (fun i => algebraMap k Ω a * w i) =
      fun i => algebraMap k Ω (a ^ (S.d ^ l)) * S.map_mem2^[l] w i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, scale_generalPosition, ← pow_mul,
      pow_succ]

omit [IsAlgClosed k] in
theorem scale_field (S : Scheme2 k) {Ω : Type} [Field Ω] [Algebra k Ω] (a : k)
    (O : ValuationSubring Ω) (hO : Over k O) (l : ℕ) (y : S.ι → Ω) :
    (fun w i => algebraMap k Ω a * w i) '' S.localIterateFiber O l y ⊆
      S.localIterateFiber O l (fun i => algebraMap k Ω a * y i) := by
  rintro _ ⟨w, ⟨hw, happ, hWitness⟩, rfl⟩
  refine ⟨scale_on S a hw, ?_, fun i => ?_⟩
  · rw [scale_map, scale_map, happ]
  · have hva : O.valuation (algebraMap k Ω a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO a)
    rw [← mul_sub, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hva) (hWitness i)

omit [IsAlgClosed k] in
open MvPolynomial in
theorem scale_loc (S : Scheme2 k) {a : k} (ha : a ≠ 0) {l e : ℕ} {D : Ideal S.R}
    (h : S.Loc l (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) e) : S.Loc l D e := by
  intro Ω _ _ _ y O hy hc
  have ha' : algebraMap k Ω a ≠ 0 := (map_ne_zero _).mpr ha
  have hy' : S.GeneralPosition2 (fun i => algebraMap k Ω a * y i) := by
    show defectIdeal k _ = S.I
    rw [scale_aeval_eq, show defectIdeal k y = S.I from hy, scale_comap_ideal S ha]
  have hc' : IsValuationCenter O (fun i => algebraMap k Ω a * y i)
      (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) :=
    ⟨hc.1, fun i => O.mul_mem _ _ (hc.1 a) (hc.2.1 i), fun P => by
      rw [Ideal.mem_comap, hc.2.2, scale_aeval]⟩
  have hScaleCancel : (fun i => algebraMap k Ω a⁻¹ * (algebraMap k Ω a * y i)) = y := by
    funext i
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have hSetEq14 : S.localIterateFiber O l (fun i => algebraMap k Ω a * y i) =
      (fun w i => algebraMap k Ω a * w i) '' S.localIterateFiber O l y := by
    refine Set.Subset.antisymm (fun w' hw' => ?_) (scale_field S a O hc.1 l y)
    have := scale_field S a⁻¹ O hc.1 l _ ⟨w', hw', rfl⟩
    rw [hScaleCancel] at this
    refine ⟨_, this, ?_⟩
    funext i
    show algebraMap k Ω a * (algebraMap k Ω a⁻¹ * w' i) = w' i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hinj : Function.Injective (fun (w : S.ι → Ω) i => algebraMap k Ω a * w i) := by
    intro w w' hww
    funext i
    exact mul_left_cancel₀ ha' (congrFun hww i)
  rw [← h Ω _ O hy' hc', hSetEq14, Set.ncard_image_of_injective _ hinj]

omit [IsAlgClosed k] in
open MvPolynomial in
theorem scale_divisor (S : Scheme2 k) {a : k} (ha : a ≠ 0) {D : Ideal S.R} (h : S.IsPrimeDivisor D) :
    S.IsPrimeDivisor (D.comap (bind₁ (fun i => C a * X i) : S.R →ₐ[k] S.R)) := by
  have := h.1
  set σ : S.R →ₐ[k] S.R := bind₁ (fun i => C a * X i)
  set τ : S.R →ₐ[k] S.R := bind₁ (fun i => C a⁻¹ * X i)
  have hσ : Function.Surjective σ := fun P => ⟨τ P, by
    simp only [σ, τ]; rw [scale_bind_mul, mul_inv_cancel₀ ha, scale_bind_one]⟩
  have hτ : Function.Surjective τ := fun P => ⟨σ P, by
    simp only [σ, τ]; rw [scale_bind_mul, inv_mul_cancel₀ ha, scale_bind_one]⟩
  have hle : D ≤ (D.comap σ).comap τ := fun P hP => by
    simp only [Ideal.mem_comap, σ, τ]
    rwa [scale_bind_mul, mul_inv_cancel₀ ha, scale_bind_one]
  have surj : ∀ {I : Ideal S.R} (J : Ideal S.R) (f : S.R →ₐ[k] S.R) (hf : Function.Surjective f)
      (H : I ≤ J.comap f), Function.Surjective (Ideal.quotientMapₐ J f H) := by
    intro I J f hf H x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := hf b
    exact ⟨Ideal.Quotient.mk I c, rfl⟩
  refine ⟨Ideal.comap_isPrime _ _,
    fun P hP => Ideal.mem_comap.mpr (h.2.1 (scale_mem_ideal S a hP)), ?_⟩
  rw [← h.2.2]
  congr 1
  exact le_antisymm (trdeg_le_of_surjective _ (surj _ τ hτ hle))
    (trdeg_le_of_surjective _ (surj D σ hσ le_rfl))

theorem algClosed_finite_avoid {K β : Type} [Field K] [IsAlgClosed K] (T : Set β) (hT : T.Finite)
    (act : K → β → β) (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (hGenOne : ∀ x, act 1 x = x)
    (x : β) (hx : ∀ a, a ≠ 0 → act a x ∈ T) (a : K) (ha : a ≠ 0) : act a x = x := by
  classical
  set N := hT.toFinset.card
  have hNoRepeat : ∀ μ : K, μ ≠ 0 → ∀ i j, i < j → j ≤ N → act (μ ^ i) x = act (μ ^ j) x →
      act (μ ^ N.factorial) x = x := by
    intro μ hμ i j hij hj he
    have hp : act (μ ^ (j - i)) x = x := by
      have h1 := congrArg (act (μ⁻¹ ^ i)) he
      rw [hmul, hmul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, hGenOne] at h1
      have e : μ ^ (j - i) = μ⁻¹ ^ i * μ ^ j := by rw [pow_sub₀ _ hμ hij.le, inv_pow, mul_comm]
      rw [e]
      exact h1.symm
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (le_trans (Nat.sub_le j i) hj)
    rw [hq]
    clear hq
    induction q with
    | zero => simp [hGenOne]
    | succ q ih => rw [Nat.mul_succ, pow_add, ← hmul, hp, ih]
  have key : ∀ μ : K, μ ≠ 0 → act (μ ^ N.factorial) x = x := by
    intro μ hμ
    obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hT.toFinset) (by simp [N]) (f := fun j => act (μ ^ j) x)
      (fun j _ => by simpa using hx _ (pow_ne_zero j hμ))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hNoRepeat μ hμ i j hlt (by omega) he
    · exact hNoRepeat μ hμ j i hlt (by omega) he.symm
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.factorial_pos N)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hμ, zero_pow (Nat.factorial_pos N).ne'])
  rw [← hμ]
  exact key μ hμ0
theorem shiftChain_divisor_bound (hS : S.ShiftChainCondition) (h : S.IsPrimeDivisor D) (hc : S.IsRamified2 D) : Hom D := by
  classical
  have hfix : ∀ a : k, a ≠ 0 →
      D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) = D :=
    algClosed_finite_avoid _ (S.finite_nonLocal_divisors hS)
      (fun a D' => D'.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R))
      (fun a b D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [scale_bind_mul, mul_comm])
      (fun D' => by
        ext P
        simp only [Ideal.mem_comap]
        rw [scale_bind_one])
      D (fun a ha => ⟨scale_divisor S ha h, fun hl => hc (scale_loc S ha hl)⟩)
  intro P hP m
  have := h.1
  let Q : Polynomial (S.R ⧸ D) := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial j (Ideal.Quotient.mk D (MvPolynomial.homogeneousComponent j P))
  let quotC : k →+* S.R ⧸ D := (Ideal.Quotient.mk D).comp MvPolynomial.C
  have hAnnihilated : ∀ a : k, a ≠ 0 → Q.IsRoot (quotC a) := by
    intro a ha
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) P ∈ D := by
      have : P ∈ D.comap (MvPolynomial.bind₁ (fun i => MvPolynomial.C a * MvPolynomial.X i) :
        S.R →ₐ[k] S.R) := (hfix a ha).symm ▸ hP
      exact Ideal.mem_comap.mp this
    rw [scale_bind_comp] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, map_mul, map_pow, quotC, RingHom.comp_apply]
    ring
  have hinf : Set.Infinite {x | Q.IsRoot x} := by
    have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    refine Set.Infinite.mono ?_ (h0.image quotC.injective.injOn)
    rintro _ ⟨a, ha, rfl⟩
    exact hAnnihilated a ha
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf
  by_cases hm : m ≤ P.totalDegree
  · have h3 := congrArg (fun q : Polynomial (S.R ⧸ D) => q.coeff m) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range] at h3
    split_ifs at h3 with hlt
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h3
    · omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero m P (by omega)]
    exact D.zero_mem
open MvPolynomial in
theorem homogeneous_scale {ι : Type} {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m)
    (c : k) : bind₁ (fun i => C c * X i) P = C (c ^ m) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [bind₁_monomial]
  have hIndexWeightEq : ∑ i ∈ s.support, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (s i)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hIndexWeightEq, monomial_eq, Finsupp.prod, ← map_pow]
  ring

open MvPolynomial in
theorem bind_scale_eq {ι : Type} (P : MvPolynomial ι k) (c : k) :
    bind₁ (fun i => C c * X i) P =
      ∑ j ∈ Finset.range (P.totalDegree + 1), C (c ^ j) * homogeneousComponent j P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    homogeneous_scale (homogeneousComponent_isHomogeneous j P) c

open MvPolynomial in
theorem ideal_avoid_finite {ι : Type} (J : Ideal (MvPolynomial ι k)) (U : Set k)
    (hU : U.Infinite) (h : ∀ c ∈ U, ∀ P ∈ J, bind₁ (fun i => C c * X i) P ∈ J) : Hom J := by
  intro P hP m
  by_cases hm : m < P.totalDegree + 1
  swap
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    exact J.zero_mem
  by_contra hn
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : q (homogeneousComponent m P) ≠ 0 := by
    simpa [q, Ideal.Quotient.eq_zero_iff_mem] using hn
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (MvPolynomial ι k ⧸ J),
      f (q (homogeneousComponent m P)) ≠ 0 := by
    by_contra H
    push Not at H
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp H)
  let Q : Polynomial k := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (f (q (homogeneousComponent j P))) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hU.mono fun c hc => ?_
    have h1 := h c hc P hP
    rw [bind_scale_eq] at h1
    have h2 : f (q (∑ j ∈ Finset.range (P.totalDegree + 1),
        C (c ^ j) * homogeneousComponent j P)) = 0 := by
      have : q (∑ j ∈ Finset.range (P.totalDegree + 1),
          C (c ^ j) * homogeneousComponent j P) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [this, map_zero]
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul', map_smul, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (fun R => Polynomial.coeff R m) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simp only [Finset.mem_range, hm, if_true] at hc
  exact hf hc

open MvPolynomial in
theorem scale_mem_I (c : k) {P : S.R} (hP : P ∈ S.I) :
    bind₁ (fun i => C c * X i) P ∈ S.I := by
  rw [bind_scale_eq]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (S.hom P hP j)

open MvPolynomial in
theorem scale_algHom (c : k) :
    (bind₁ (fun i => C c * X i) : S.R →ₐ[k] S.R).comp (bind₁ S.F) =
      (bind₁ S.F).comp (bind₁ (fun i => C (c ^ S.d) * X i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, bind₁_X_right, map_mul, algHom_C, algebraMap_eq]
  exact homogeneous_scale (S.mapFilt i) c

open MvPolynomial in
theorem push_comap_scale (c : k) (J : Ideal S.R) :
    S.push (J.comap (bind₁ fun i => C c * X i)) =
      (S.push J).comap (bind₁ fun i => C (c ^ S.d) * X i) := by
  ext P
  simp only [PolarizedDynamicalSystem.push, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, scale_algHom]

open MvPolynomial in
theorem pushIter_comap_scale (c : k) (J : Ideal S.R) (j : ℕ) :
    S.push^[j] (J.comap (bind₁ fun i => C c * X i)) =
      (S.push^[j] J).comap (bind₁ fun i => C (c ^ S.d ^ j) * X i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, push_comap_scale,
      ← pow_mul, ← pow_succ]

theorem prime_scale_mem {J : Ideal S.R} (hIndexJ : J.IsPrime) (hI : S.I ≤ J) :
    (S.push J).IsPrime ∧ S.I ≤ S.push J := by
  refine ⟨Ideal.IsPrime.comap _, fun P hP => ?_⟩
  exact hI (S.maps P hP)

theorem prime_scale_le {J : Ideal S.R} (hIndexJ : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    (S.push^[j] J).IsPrime ∧ S.I ≤ S.push^[j] J := by
  induction j with
  | zero => exact ⟨hIndexJ, hI⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact @prime_scale_mem _ _ _ S _ ih.1 ih.2

theorem prime_scale_eq {J : Ideal S.R} (hIndexJ : J.IsPrime) (hI : S.I ≤ J) (j : ℕ) :
    S.IsPrimeDivisor (S.push^[j] J) ↔ S.IsPrimeDivisor J := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', S.toPolarizedDynamicalSystem.push_isPrime (prime_scale_le S hIndexJ hI j).1
      (prime_scale_le S hIndexJ hI j).2, ih]

theorem point_scale_bound {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (hy : S.On2 y) :
    0 < (IntermediateField.adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.kerFixedField y) := by
  set A := IntermediateField.adjoin k (Set.range fun i => y (.inl i))
  have hAB : A ≤ S.kerFixedField y := IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩)
  have hmem : ∀ a, y (.inl a) ∈ A := fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  let φ : MvPolynomial (Fin S.n) k →+* A :=
    (MvPolynomial.aeval fun a => (⟨y (.inl a), hmem a⟩ : A)).toRingHom
  have hint : ∀ x ∈ Set.range y, IsIntegral A x := by
    rintro _ ⟨i, rfl⟩
    rcases i with a | j
    · exact (isIntegral_algebraMap (x := (⟨y (.inl a), hmem a⟩ : A)))
    · obtain ⟨χ, hChiMonic, hχ⟩ := S.integral j
      refine ⟨χ.map φ, hChiMonic.map φ, ?_⟩
      have h0 := hy hχ
      simp only [defectIdeal, RingHom.mem_ker] at h0
      rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h0
      have hφ : ((MvPolynomial.aeval y : MvPolynomial S.ι k →ₐ[k] Ω) :
          MvPolynomial S.ι k →+* Ω).comp
          (MvPolynomial.rename Sum.inl).toRingHom = (algebraMap A Ω).comp φ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [φ]
        · intro a
          simp [φ]
      rw [hφ] at h0
      rw [Polynomial.eval₂_map]
      simpa using h0
  have hfin : FiniteDimensional A (IntermediateField.adjoin A (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars hAB ≤ IntermediateField.adjoin A (Set.range y) := by
    rw [IntermediateField.extendScalars_le_iff]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin A (Set.range y) hx
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  rw [IntermediateField.relfinrank_eq_finrank_of_le hAB]
  exact Module.finrank_pos

theorem degree_ne_zero_of_shift (hS : S.ShiftChainCondition) : (S.d : k) ≠ 0 := by
  intro h0
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.toPolarizedDynamicalSystem.exists_restricted_action
  have hpd : ringChar k ∣ S.d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hd := S.two_le
  have hp0 : ringChar k ≠ 0 := fun hp => by
    rw [hp, zero_dvd_iff] at hpd
    omega
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have ht := hS (ringChar k) hpr (ringChar.Nat.cast_ringChar) Ω y hy
  have hpos := point_scale_bound S (le_of_eq hy.symm)
  have hn := S.pos
  have h1 : ringChar k ≤ S.d ^ S.n :=
    le_trans (Nat.le_of_dvd (by omega) hpd) (Nat.le_self_pow (by omega) _)
  nlinarith

theorem le_ncard_of_roots_of_unity_mem (N : ℕ) (hN : (N : k) ≠ 0) (U : Set k) (hU : U.Finite)
    (h : ∀ c : k, c ^ N = 1 → c ∈ U) : N ≤ U.ncard := by
  have hsep : (Polynomial.X ^ N - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C] at hcard
  have hsub : (Polynomial.X ^ N - Polynomial.C (1 : k)).rootSet k ⊆ U := by
    intro c hc
    rw [Polynomial.mem_rootSet] at hc
    apply h
    simpa [sub_eq_zero] using hc.2
  have := Set.ncard_le_ncard hsub hU
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] at this
  exact this

theorem shiftChain_finitePreimage (hS : S.ShiftChainCondition) (h : S.IsPrimeDivisor D) (hc : S.IsExceptional D) : Hom D := by
  obtain ⟨π, hπ, hu⟩ := (S.toPolarizedDynamicalSystem.finitePreimages_iff h).mp hc
  have hfix : S.push^[π] D = D := (hu D h).mpr rfl
  have huniq : ∀ m, ∀ X, S.IsPrimeDivisor X → S.push^[π * m] X = D → X = D := by
    intro m
    induction m with
    | zero => intro X _ hX; simpa using hX
    | succ m ih =>
      intro X hX hXD
      have hY : S.IsPrimeDivisor (S.push^[π * m] X) :=
        (prime_scale_eq S hX.1 hX.2.1 _).mpr hX
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply] at hXD
      exact ih X hX ((hu _ hY).mp hXD)
  have hdk := degree_ne_zero_of_shift S hS
  let U : Set k := {c | ∃ m, c ^ S.d ^ (π * m) = 1}
  apply ideal_avoid_finite D U
  · intro hfin
    have hd := S.two_le
    have hle := le_ncard_of_roots_of_unity_mem (S.d ^ (π * (U.ncard + 1))) (by exact_mod_cast pow_ne_zero _ hdk) U
      hfin (fun c hc => ⟨_, hc⟩)
    have h2 : U.ncard + 1 ≤ S.d ^ (π * (U.ncard + 1)) :=
      le_trans (Nat.lt_two_pow_self).le
        (le_trans (Nat.pow_le_pow_left hd _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hπ)))
    omega
  · rintro c ⟨m, hm⟩ P hP
    have hX : (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
      have hpr :
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)).IsPrime :=
        Ideal.IsPrime.comap _ (hK := h.1)
      have hI : S.I ≤ D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i) :=
        fun Q hQ => h.2.1 (scale_mem_I S c hQ)
      have hPushEq3 : S.push^[π * m]
          (D.comap (MvPolynomial.bind₁ fun i => MvPolynomial.C c * MvPolynomial.X i)) = D := by
        rw [pushIter_comap_scale, hm, Function.iterate_mul, Function.iterate_fixed hfix]
        ext Q
        simp
      refine huniq m _ ?_ hPushEq3
      exact (prime_scale_eq S hpr hI _).mp (hPushEq3 ▸ h)
    rw [← hX] at hP
    exact hP
theorem eval_homogeneous_scale4 {ι K : Type} [Field K] [Algebra k K] {P : MvPolynomial ι k} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) :
    MvPolynomial.aeval (c • y) P = c ^ m * MvPolynomial.aeval y P := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem on_smul {K : Type} [Field K] [Algebra k K] {y : S.ι → K} (h : S.On2 y) (c : K) :
    S.On2 (c • y) := by
  classical
  intro P hP
  rw [BoundContext.defectIdeal, RingHom.mem_ker, ← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [eval_homogeneous_scale4 (MvPolynomial.homogeneousComponent_isHomogeneous i P)]
  have h2 := h (S.hom P hP i)
  rw [BoundContext.defectIdeal, RingHom.mem_ker] at h2
  rw [h2, mul_zero]

theorem valuation_max_family {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (i : ι) : O.valuation (y i) ≤ BoundContext.maxValuation2 O y :=
  Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)

theorem valuation_max_family_over {ι Ω : Type} [Fintype ι] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : BoundContext.Over k O) {P : MvPolynomial ι k} {m : ℕ} (hP : P.IsHomogeneous m) (y : ι → Ω) :
    O.valuation (MvPolynomial.aeval y P) ≤ BoundContext.maxValuation2 O y ^ m := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod, hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  have h1 : O.valuation (algebraMap k Ω (P.coeff d)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hO _)
  have h2 : ∏ i ∈ d.support, O.valuation (y i ^ d i) ≤ ∏ i ∈ d.support, BoundContext.maxValuation2 O y ^ d i :=
    Finset.prod_le_prod fun i _ => by
      rw [map_pow]; exact pow_le_pow_left' (valuation_max_family O y i) _
  calc _ ≤ 1 * ∏ i ∈ d.support, BoundContext.maxValuation2 O y ^ d i := mul_le_mul' h1 h2
    _ = _ := one_mul _

theorem point_valuation_scale {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.On2 w)
    (h0 : ∀ i, w (.inl i) = 0) : w = 0 := by
  classical
  funext i
  rcases i with i | j
  · exact h0 i
  show w (.inr j) = 0
  by_contra hj
  obtain ⟨χ, hχ, hEvalZero61⟩ := S.integral j
  have hMapMonic4 : (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).Monic := hχ.map _
  have hAnnihilated : ∀ c : K,
      (χ.map ((algebraMap k K).comp MvPolynomial.constantCoeff)).IsRoot (c * w (.inr j)) := by
    intro c
    have hc := on_smul S h c hEvalZero61
    rw [BoundContext.defectIdeal, RingHom.mem_ker] at hc
    have hcomp : ((MvPolynomial.aeval (c • w)).toRingHom.comp
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom) =
        (algebraMap k K).comp MvPolynomial.constantCoeff := by
      refine RingHom.ext fun P => ?_
      have hz : (c • w) ∘ Sum.inl = (0 : Fin S.n → K) := funext fun i => by simp [h0]
      simp [MvPolynomial.aeval_rename, hz]
    have key := Polynomial.hom_eval₂ χ
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (MvPolynomial.aeval (c • w)).toRingHom (MvPolynomial.X (Sum.inr j))
    rw [hcomp] at key
    have e1 : (MvPolynomial.aeval (c • w)).toRingHom (χ.eval₂
        (MvPolynomial.rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (MvPolynomial.X (Sum.inr j))) = 0 := hc
    have e2 : (MvPolynomial.aeval (R := k) (c • w)).toRingHom (MvPolynomial.X (Sum.inr j)) =
        c * w (.inr j) := by simp
    rw [e1, e2] at key
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact key.symm
  haveI : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  have hinj : Function.Injective fun c : K => c * w (.inr j) :=
    fun a b hab => mul_right_cancel₀ hj hab
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨c, rfl⟩; exact hAnnihilated c)
    (Polynomial.finite_setOfPred_isRoot hMapMonic4.ne_zero)

theorem point_valuation_scale_le {K : Type} [Field K] [Algebra k K] {w : S.ι → K} (h : S.On2 w) (hw : w ≠ 0) :
    ∃ i, S.map_mem2 w (.inl i) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (.inl i) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hw (point_valuation_scale S h hc)
  by_contra hc
  push_neg at hc
  let O' : ValuationSubring (RatFunc K) := (RatFunc.inftyValuation K).valuationSubring
  have hC : ∀ a : K, a ≠ 0 → RatFunc.inftyValuation K (algebraMap K (RatFunc K) a) = 1 :=
    fun a ha => by rw [RatFunc.algebraMap_eq_C]; exact RatFunc.inftyValuation.C K ha
  have hOver11 : BoundContext.Over k O' := fun c => by
    rw [Valuation.mem_valuationSubring_iff, IsScalarTower.algebraMap_apply k K (RatFunc K)]
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hC _ ((map_ne_zero (algebraMap k K)).mpr hc0)).le
  let w' : S.ι → RatFunc K := (RatFunc.X : RatFunc K) • fun i => algebraMap K (RatFunc K) (w i)
  have hw' : S.On2 w' := by
    refine on_smul S ?_ _
    intro P hP
    have := h hP
    rw [BoundContext.defectIdeal, RingHom.mem_ker] at this ⊢
    rw [show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply, this, map_zero]
  have hPole := S.pole (RatFunc K) w' O' hOver11 hw'
  have hl : BoundContext.maxValuation2 O' (fun i => MvPolynomial.aeval w' (S.F (.inl i))) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    show O'.valuation (MvPolynomial.aeval ((RatFunc.X : RatFunc K) •
      fun i => algebraMap K (RatFunc K) (w i)) (S.F (.inl i))) ≤ 1
    rw [eval_homogeneous_scale4 (S.mapFilt _),
      show (fun i => algebraMap K (RatFunc K) (w i)) = algebraMap K (RatFunc K) ∘ w from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    have : MvPolynomial.aeval w (S.F (.inl i)) = 0 := hc i
    rw [this, map_zero, mul_zero, map_zero]
    exact zero_le'
  have hr : 1 < O'.valuation (w' (.inl i₀)) := by
    rw [← not_le, O'.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
    simp only [w', Pi.smul_apply, smul_eq_mul, map_mul, RatFunc.inftyValuation.X, hC _ hi₀, mul_one]
    simp
  have hr' : 1 < BoundContext.maxValuation2 O' fun i => w' (.inl i) :=
    hr.trans_le (valuation_max_family O' (fun i => w' (.inl i)) i₀)
  rw [max_eq_left hl, max_eq_right hr'.le] at hPole
  exact (one_lt_pow' hr' (by have := S.two_le; omega)).ne hPole

theorem valuation_family_eq {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hO : BoundContext.Over k O) (z : ι → Ω) (hz : ∀ i, z i ∈ O) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : ι → κ), ∀ P : MvPolynomial ι k,
      MvPolynomial.aeval w P = 0 ↔ O.valuation (MvPolynomial.aeval z P) < 1 := by
  let φ : k →+* O := (algebraMap k Ω).codRestrict O hO
  let r : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra k (IsLocalRing.ResidueField O) := (r.comp φ).toAlgebra
  let z' : ι → O := fun i => ⟨z i, hz i⟩
  refine ⟨IsLocalRing.ResidueField O, inferInstance, this, fun i => r (z' i), fun P => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => r (z' i)) P = r (MvPolynomial.eval₂ φ z' P) := by
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have e2 : ((MvPolynomial.eval₂ φ z' P : O) : Ω) = MvPolynomial.aeval z P := by
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂_comp_left O.subtype φ z' P
  rw [e1, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, e2]

theorem max_pow_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≠ 0) :
    (a⁻¹ * b ≤ 1 ↔ b ≤ a) ∧ (1 ≤ a⁻¹ * b ↔ a ≤ b) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · calc b = a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ ≤ a * 1 := mul_le_mul' le_rfl h
      _ = a := mul_one a
  · calc a⁻¹ * b ≤ a⁻¹ * a := mul_le_mul' le_rfl h
      _ = 1 := inv_mul_cancel₀ ha
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a⁻¹ * b) := mul_le_mul' le_rfl h
      _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · calc 1 = a⁻¹ * a := (inv_mul_cancel₀ ha).symm
      _ ≤ a⁻¹ * b := mul_le_mul' le_rfl h

theorem sup_norm_scheme_map {Ω : Type} [Field Ω] [Algebra k Ω] {y : S.ι → Ω} (h : S.On2 y) (O : ValuationSubring Ω) (hO : Over k O) :
    maxValuation2 O (S.map_mem2 y) = maxValuation2 O y ^ S.d ∧ maxValuation2 O (fun i => y (.inl i)) = maxValuation2 O y := by
  classical
  haveI : Nonempty S.ι := ⟨.inl ⟨0, S.pos⟩⟩
  have hsup : ∀ z : S.ι → Ω, ∃ i, O.valuation (z i) = BoundContext.maxValuation2 O z := fun z => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => O.valuation (z i))
    exact ⟨i, hi.symm⟩
  obtain ⟨i, hi⟩ := hsup y
  have hnorm : y i ≠ 0 → ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (w : S.ι → κ), S.On2 w ∧
      (∀ j, w j = 0 ↔ O.valuation (y j) < O.valuation (y i)) ∧ ∀ j,
        (S.map_mem2 w j = 0 ↔ O.valuation (S.map_mem2 y j) < O.valuation (y i) ^ S.d) := by
    intro hyi
    have hWitness : O.valuation (y i) ≠ 0 := by simpa using hyi
    have hValEq14 : ∀ j, O.valuation (((y i)⁻¹ • y) j) = (O.valuation (y i))⁻¹ * O.valuation (y j) :=
      fun j => by simp
    have hz : ∀ j, ((y i)⁻¹ • y) j ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, hValEq14, (max_pow_le hWitness).1]
      exact hi ▸ valuation_max_family O y j
    obtain ⟨κ, _, _, w, hw⟩ := valuation_family_eq O hO _ hz
    have hOn : S.On2 w := fun P hP => by
      have h1 := on_smul S h (y i)⁻¹ hP
      rw [BoundContext.defectIdeal, RingHom.mem_ker] at h1 ⊢
      rw [hw, h1, map_zero]
      exact zero_lt_one
    refine ⟨κ, inferInstance, inferInstance, w, hOn, fun j => ?_, fun j => ?_⟩
    · have := hw (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, hValEq14] at this
      rw [this, ← not_le, ← not_le, (max_pow_le hWitness).2]
    · have := hw (S.F j)
      have hs : MvPolynomial.aeval ((y i)⁻¹ • y) (S.F j) = (y i)⁻¹ ^ S.d * S.map_mem2 y j :=
        eval_homogeneous_scale4 (S.mapFilt j) _ _
      have hv' : O.valuation (y i) ^ S.d ≠ 0 := pow_ne_zero _ hWitness
      rw [hs, map_mul, map_pow, map_inv₀, inv_pow] at this
      exact this.trans (by rw [← not_le, ← not_le, (max_pow_le hv').2])
  have h2 : BoundContext.maxValuation2 O (fun i => y (.inl i)) = BoundContext.maxValuation2 O y := by
    refine le_antisymm (Finset.sup_le fun j _ => valuation_max_family O y (.inl j)) ?_
    rw [← hi]
    by_contra hlt
    push_neg at hlt
    have hyi : y i ≠ 0 := fun h0 => by simp [h0] at hlt
    obtain ⟨κ, _, _, w, hOn, hw, -⟩ := hnorm hyi
    have h0 : w = 0 := point_valuation_scale S hOn fun j =>
      (hw _).mpr ((valuation_max_family O (fun i => y (.inl i)) j).trans_lt hlt)
    exact lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  refine ⟨le_antisymm (Finset.sup_le fun j _ => valuation_max_family_over O hO (S.mapFilt j) y) ?_, h2⟩
  rw [← hi]
  by_cases hyi : y i = 0
  · rw [hyi, map_zero, zero_pow (by have := S.two_le; omega)]
    exact zero_le'
  obtain ⟨κ, _, _, w, hOn, hw, hF⟩ := hnorm hyi
  have hw0 : w ≠ 0 := fun h0 => lt_irrefl _ ((hw i).mp (by rw [h0]; rfl))
  obtain ⟨j, hj⟩ := point_valuation_scale_le S hOn hw0
  exact (not_lt.mp fun hlt => hj ((hF _).mpr hlt)).trans (valuation_max_family O _ _)
end BoundContext.Scheme2
