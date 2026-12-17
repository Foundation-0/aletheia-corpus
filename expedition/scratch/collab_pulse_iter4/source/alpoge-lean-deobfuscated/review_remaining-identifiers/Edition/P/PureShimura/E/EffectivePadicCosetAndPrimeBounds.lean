/- Reading edition
Combines bounds for ℓ-adic matrix representations, subgroup indices and Frobenius primes
to obtain uniform estimates for congruence kernels and paired Galois data.
-/

import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.PureShimura.P.PolynomialNonvanishingViaTensorPowers

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.E
open Pointwise
theorem exists_bounded_coset_nonvanishing (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), PureShimuraBounds2.Setup6.primeLevelConst n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have hRhoMemA : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have hRhoMulMemA : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using hRhoMemA _ (G₂.mul_mem h h')
  have hConjMemA : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using hRhoMemA _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, hRhoMulMemA _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (hRhoMulMemA g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, hDvdMinimal⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have hXiDvdAll : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => hDvdMinimal _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, hRhoMemA _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, hRhoMemA _ y.out.2⟩ - ⟨_, hRhoMemA _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, hRhoMemA _ y.out.2⟩ - ⟨_, hRhoMemA _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, hConjMemA g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (hRhoMemA g h) (map_one ϱ ▸ hRhoMemA 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using hXiDvdAll g h)) _ (hRhoMulMemA g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (hXiDvdAll g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end PureShimura2.E
namespace PureShimura2.EffectiveLieBound
open Matrix NumberField Module
open L (harm)
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 Condition productCoeff RootDecomposition)
theorem exists_bounded_polynomial_coset (hN : UnipotentCriterion) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), PureShimuraBounds2.Setup6.torsionFiberConst κ l d s c := by
  have hNormBound : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.exists_bounded_coset_nonvanishing (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have hNormLeOne : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have hNormPos : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have hNormSqLeOne : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hNormLeOne
  have hEntryNormLe : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans hNormSqLeOne) (norm_one_entry_le_one a b))
  let integralMatrix : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, hEntryNormLe g a b⟩ : ℤ_[l])
  have hIntegralMap : ∀ g, (integralMatrix g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let integralRep : G →* Matrix κ κ ℤ_[l] :=
    { toFun := integralMatrix
      map_one' := hinj (by
        show (integralMatrix 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [hIntegralMap, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (integralMatrix (g * h)).map _ = (integralMatrix g * integralMatrix h).map _
        rw [hIntegralMap, map_mul, Matrix.map_mul, hIntegralMap, hIntegralMap]) }
  have hIntegralRepMap : ∀ g, (integralRep g).map PadicInt.Coe.ringHom = ϱ g := hIntegralMap
  let rhoPrime : G →* _ := (tensorRepresentation κ (s * d) ℤ_[l]).comp integralRep
  let rhoComplex : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp rhoPrime
  have hRhoPrimeMap : ∀ g, (rhoPrime g).map PadicInt.Coe.ringHom = tensorRepresentation κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (tensorRepresentation κ (s * d) ℤ_[l] (integralRep g)).map _ = _
    rw [tensorRepresentation_map, hIntegralRepMap]
  have hRhoNormEq : ∀ g, rhoComplex g = (tensorRepresentation κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (rhoPrime g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← hRhoPrimeMap, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → rhoComplex g ∈ Algebra.adjoin ℂ {rhoComplex g ^ m} := by
    intro g m hm
    rw [hRhoNormEq]
    refine hNormBound _ l i _ (tensorRepresentation_close_to_one _ (by positivity) hNormSqLeOne (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((tensorRepresentation κ (s * d) ℚ_[l]).comp ϱ)
  have hInterpolation : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = pairingSum W (rhoComplex g) := by
    intro P hP
    obtain ⟨w, hw⟩ := isTensorLinear_polynomial_eval (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [hRhoNormEq, tensorRepresentation_map]
    refine h1.trans ?_
    simp only [pairingSum]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [tensorRepresentation]
  have hProdDegree : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have hExistsNonvanish : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, hWF⟩ := hInterpolation _ (hProdDegree S)
      have hFg : pairingSum WF (rhoComplex g) ≠ 0 := by
        rw [← hWF, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, hIndexBound, -, -, hNormalSub⟩ := pairing_nonvanishing_complex_transfer hc rhoPrime i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have hIndexNeZero : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at hIndexBound
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨weightCoeffs, hWeightEval⟩ := hInterpolation (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, pairingSum weightCoeffs (rhoComplex (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := pairing_vanishes_of_vanishes_on_subgroup rhoComplex hadj weightCoeffs N hIndexNeZero (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← hWeightEval] at this
        exact hg' this
      obtain ⟨h, hh, hNonvanish⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hjMemS
      · rwa [hWeightEval]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [hWF]
          exact hNormalSub h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' hjMemS
  obtain ⟨gStar, hgs⟩ := hExistsNonvanish Finset.univ
  obtain ⟨WF, hWF⟩ := hInterpolation _ (hProdDegree Finset.univ)
  haveI := hG₂
  have hExistsH0 : ∃ h₀ ∈ G₂, pairingSum WF (rhoComplex (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := pairing_vanishes_of_vanishes_on_subgroup rhoComplex hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * gStar)
    rw [mul_inv_cancel_left, ← hWF, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, hFinal⟩ := pairing_nonvanishing_complex_transfer hc rhoPrime i WF G₂ g₀ hG₂ hExistsH0
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg hMem
    apply h5 g hg
    intro P Q'
    have hBoundApp := tensorRepresentation_close_to_one (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) hNormLeOne)
      (ϱ g) (fun a b => (hMem a b).le) P Q'
    have hcoe : (((rhoPrime g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (tensorRepresentation κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← hRhoPrimeMap]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((rhoPrime g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact hBoundApp
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [hWF]
      exact hFinal g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end PureShimura2.EffectiveLieBound
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
open MvPolynomial (eval)
theorem exists_bounded_prime_in_coset {c : ℕ} (h : PureShimuraBounds2.Setup6.globalConst c) (hIndex2 : NumberFieldGaloisIndex) : ∀ (k : ComplexSubfield) [FiniteDimensional ℚ k] (A : Subgroup (hgLe2 k)) (τ : hgLe2 k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → PolynomialAction A → IsFixedByInertia r (hgLe2 k) → ContainsInertiaAwayFrom r A → ∃ (p : ℕ) (v : RulePiece p), ∃ g ∈ A, PadicFrobeniusLift.tailComplementSum v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n hrZeroCond ⟨k', _, o⟩ u u' => by
  have := binaryEquiv k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (hgLe2 k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, fixing_antitone le_sup_left m⟩, o _ (fixing_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) hrZeroCond
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (hIndex2 k).1] using f⟩
theorem exists_bounded_index_subgroup (ne : PureShimuraBounds2.Setup6.traceDescentBounds) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (D : Datum2) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.ThetaFamilyData} {k y} (R : CompatibleLAdicSystem C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (hgLe2 k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, HasExactLevel D ε → ∀ τ ∈ K R (l ^ 2), binaryEncode i ε (R.ϱ l τ) ≤ binaryEncode i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (hScalarAction D).2
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := exists_bounded_polynomial_coset unipotentCriterion_holds (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := PureShimuraBounds2.Setup6.card_primitive_le_dim a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm finiteIndex => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), binaryEncode i ε (R.ϱ l τ) ≤ binaryEncode i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := exists_max_of_bounded (S := K R (l ^ 2)) (fun τ => binaryEncode i ε (R.ϱ l τ)) (fun _ => spectrum_card_le_dimension _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero finiteIndex τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (spectrumCount_pow_eq i unipotentCriterion_holds log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨finiteIndex⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, ack_iterate_bound, e0, hTrace9, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => coeffValLe_of_mem_kernel_prime_pow (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨cartanForm_map_one _ _, g (s.equivFin.symm j), complement_mul_add _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, hTrace9 _ b.1 fun u v => (coeffValLe_of_mem_kernel_prime_pow b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ ack_iterate_bound
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (theta_structure_properties ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end PureShimura2.EffectiveLieBound.B
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
variable {S : Scheme2}
theorem exists_log_bound_for_kernel_tower {rank8 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rank8) {D : Datum2} (x : ∃ c ≤ rank8, ∃ n ≤ rank8, PureShimuraBounds2.Setup6.conductorInertiaConst S D c n) : ∃ c ≤ PureShimuraBounds2.A 9 rank8, ∀ {y k η} (R : CompatibleLAdicSystem (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).Support2 k y →
    (S.C D).HasIntegralHeightBound k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, ContainsInertiaAwayFrom r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun {y k η} R N X a b hPos13 p q => ?_⟩
  obtain ⟨r, hrZeroCond, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos hrZeroCond o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (mem_kernel_iff_sameValueAt (pow_pos hPos13 j) m).2 (h _ q O σ γ (pow_pos hPos13 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, hPos13.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (mem_fixing_subgroup_iff2.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine add_le_pow_succ_add (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (pow_le_pow_mul5 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd hPos13 N.prod_primeFactors_dvd) _)
theorem combined_prime_bound_le_pow {rank8 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rank8) {a a' n n' b b' c : ℕ} (_ : a ≤ PureShimuraBounds2.A 9 rank8) (_ : a' ≤ PureShimuraBounds2.A 9 rank8) (_ : n ≤ PureShimuraBounds2.A 9 rank8) (_ : n' ≤ PureShimuraBounds2.A 9 rank8)
    (_ : b ≤ PureShimuraBounds2.A 9 rank8) (_ : b' ≤ PureShimuraBounds2.A 9 rank8) (_ : c ≤ rank8) : ∃ e ≤ PureShimuraBounds2.A 29 rank8, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => pow_le_pow_mul5 (add_le_pow_succ_add x (add_le_pow_succ_add x (mul_le_pow_add7 x (I.trans (mul_le_pow_add7 x (natCast_le_pow_self3 x a') (mul_le_pow_add7 x (natCast_le_pow_self3 x a)
    (mul_le_pow_add7 x (pow_le_pow_mul5 N n) (pow_le_pow_mul5 N n'))))) d) (add_le_pow_succ_add x s (add_le_pow_succ_add x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem paired_galois_bound_of_prime_inputs {rank8 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rank8) (vanishing_of_lattice_translates : ∃ c ≤ rank8, PureShimuraBounds2.Setup6.globalConst c) (hIndex2 : NumberFieldGaloisIndex) (ne : PureShimuraBounds2.Setup6.traceDescentBounds) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) {D D' : Datum2}
    (hn : D.n ≤ rank8) (hn' : D'.n ≤ rank8) (s : ∃ c ≤ rank8, ∃ n ≤ rank8, PureShimuraBounds2.Setup6.conductorInertiaConst S D c n) (s' : ∃ c ≤ rank8, ∃ n ≤ rank8, PureShimuraBounds2.Setup6.conductorInertiaConst S D' c n) :
    ∃ c ≤ PureShimuraBounds2.A 29 rank8, PureShimuraBounds2.Setup6.pairComparisonConst S D D' c := by
  obtain ⟨a, ha, st⟩ := exists_bounded_index_subgroup ne unipotentCriterion_holds log hScalarAction D 3
  obtain ⟨a', ha', st'⟩ := exists_bounded_index_subgroup ne unipotentCriterion_holds log hScalarAction D' 3
  obtain ⟨b, hb, hLogBound⟩ := exists_log_bound_for_kernel_tower exists_model_with_given_periods s
  obtain ⟨b', hb', hLogBoundPrime⟩ := exists_log_bound_for_kernel_tower exists_model_with_given_periods s'
  obtain ⟨c, hc, pl⟩ := vanishing_of_lattice_translates
  replace pl := exists_bounded_prime_in_coset pl hIndex2
  obtain ⟨e, he, h⟩ := combined_prime_bound_le_pow exists_model_with_given_periods (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)) (ha'.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 hPos13 hrZeroCond u m m' => ?_⟩
  have := h1.2.1
  have hFirstCondition := h2.1
  have hLogNonneg := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hPos13
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have hThreeLeX : 3 ≤ X := by linarith
  have hPeriod2 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact mul_le_pow_add7 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := hLogBound R _ X h1 h2 M0 (by linarith) hPeriod2
  obtain ⟨t', hTPrimeSpec, hTPrimeBound, hTPrimeRelation⟩ := hLogBoundPrime R' _ X h3 h4 M0 (by linarith) hPeriod2
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _)) (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _))
  have op := fun j => (kernel_open R (pow_pos M0 j)).polynomialAction_inf (kernel_open R' (pow_pos M0 j))
  have hThreePowDvd : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, hFirstCard, ack_iterate_bound, hTrace9⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (kernel_index_le R M0).1 (kernel_index_le R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (congruenceSubgroup_le_of_dvd (dvd_pow_self _ (by omega))) (congruenceSubgroup_le_of_dvd (dvd_pow_self _ (by omega)))) (inf_le_left.trans (congruenceSubgroup_le_of_dvd (hThreePowDvd _ _ (by omega))))) ack_iterate_bound
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, hTagMem, B, b2, j', first_index_card_le_two_pow_T, hNormPowBound2, hSecondStepRelation, hSecondStepBound⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).stepIndex hIndex2)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (congruenceSubgroup_le_of_dvd (hThreePowDvd j' _ (by omega))))).trans hSecondStepRelation
  obtain ⟨p, v, g, c1, c2, hPointCondition, hVectorCondition, hGroupCondition⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (first_index_card_le_two_pow_T _ (mul_mem m1 (le (a2 hTagMem)))) (by positivity)
    ((op _).mono s2) (inertiaFixed_mono_dvd u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      hTPrimeRelation _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have hProdMem := mul_mem hTagMem (b2 c1)
  have hProductMem := mul_mem m1 (le (a2 hProdMem))
  have hInvMulProductMemInf : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 hProdMem)
  rw [← mul_assoc] at hProductMem
  refine ⟨p, v, _, c2, hVectorCondition, mt (·.mul_right _) hPointCondition, ⟨hProductMem.1, mul_assoc _ g₂ g ▸ hTrace9 _ hProdMem⟩, ⟨hProductMem.2, hSecondStepBound g c1⟩,
    congr_iff_mem_kernel.2 (congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) hInvMulProductMemInf.1), congr_iff_mem_kernel.2 (congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) hInvMulProductMemInf.2), hGroupCondition.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) hPeriod2 (by linarith) t1 hTPrimeBound ?_
  exact_mod_cast hNormPowBound2.trans (Nat.mul_le_mul_left _ (hFirstCard.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (kernel_index_le R M0).2 (kernel_index_le R' M0).2)))))
end PureShimura2.EffectiveLieBound.B
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
open Filter Topology
variable {S : Scheme2}
theorem subspace_bound_of_padic_inputs {rank8 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rank8) (minLie : F.MinimalLieDomainProperties) (hMax2 : SpectrumCardTangentBound) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_step_holds : LocalAlignmentMatrices) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (correctedSubmonoid : GenericElementIsStrip)
    (hRecovery2 : Ext S → TopElementMaximizesSpectrum S) (x : Ext S) (rk : LAdicLieSpanContains S) {D U₀} (s : Top.boundedSubspaceWithPrime D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (hundred_le_lam : ∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y) {c c' ζ} (_ : c' ≤ rank8) (hIgnore : PureShimuraBounds2.Setup6.auxiliaryPrimeGeneratorCondition S D r₀ c c' ζ) (hRelation3 : ∃ c ≤ rank8, PureShimuraBounds2.Setup6.envelopeAuxConst S D c)
    (id : ∃ c ≤ rank8, PureShimuraBounds2.Setup6.discriminantConst D c) : ∃ c ≤ PureShimuraBounds2.A 12 rank8, PureShimuraBounds2.Setup6.subspaceTripleConst S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, hIgnore⟩ := hIgnore
  obtain ⟨c₁, _, hRelation3⟩ := hRelation3
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, hrZeroCond, r1, hRelation3⟩ := hRelation3 y k η hi hh
  have hTwoLeDeg : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i b2 hNormPowBound2 first_index_card_le_two_pow_T m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (add_le_pow_succ_add hTwoLeDeg r1 ((Real.log_le_self (by positivity)).trans (natCast_le_pow_self3 hTwoLeDeg _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have hDivisibility := lt_prime_of_factorial_dvd w first_index_card_le_two_pow_T (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -, ce, -⟩ := hIgnore p w y γ b2 (hundred_le_lam y hi.1 hy) ((mem_kernel_iff_sameValueAt (R := R) (by omega) mk).1 m) (by omega)
    (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 σ.2 _ hz) (hRelation3 p w (mt (·.mul_right _) first_index_card_le_two_pow_T) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 σ.2)) (hNormPowBound2 ▸ mk)
  obtain ⟨θ, e1, e2, hDualPairing, ⟨N, n1, j, hSupEqMax⟩, N', sampleDegrees, hPeriod2, hPeriodSecond⟩ := ce x.ar.1
  obtain ⟨frobElem, -, d1, d2, ⟨_, -, d3⟩, -⟩ := hIgnore.frob
  have hFixed : realMatrix δ *ᵥ z = z := realSpan_le_iff (W := (realMatrix δ).mulVecLin.eqLocus .id).2 (fun a h => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (d2 a h))) hIgnore.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z hIgnore.tor.1.1 θ N N' (p ^ j) hDualPairing.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (map_mem_adjoin (Rat.castHom ℝ) e1) ((isHom_intMatrixToReal (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) hFixed)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((hScalarAction D).1 𝔱 δ (Submodule.ext fun b =>
      mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) hSupEqMax hPeriod2 hPeriodSecond
  have t := main_step_holds D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W', -, hWPrimeSpec, hWPrimeRelation, hWPrimeBound, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o hOrder => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast pow_le_pow_mul5 (add_le_pow_succ_add p2 (add_le_pow_succ_add p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast sampleDegrees))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, hWidthBound, hDistGeodesic, ternaryWeights, -⟩ := t l o
  have u := hWidthBound.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {hMem8 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, hAlg13, rfl⟩ := exists_log_scaled_pow log hOrder (mul_pos c0 frobElem)
    rw [← ad_map_ringHom, ad_smul]
    refine semiconj_adjoin ?_ _ (map_mem_adjoin v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l _)).2 a hAlg13).1 q))
    rintro _ rfl
    refine ⟨hMem8 δ ^ f, pow_mem (map_mem_adjoin (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← padic_cast_map_eq_complex v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map ternaryWeights v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => correctedSubmonoid D U y _ (main_statement_of_component_inputs D U y ex.1).1 (mem_normalizer_complexify_iff.2 (Submodule.span_mono (Set.image_mono (normalizer_partner_le_normalizer minLie ex.1 ex.2.1))
    (mem_normalizer_complexify_iff.1 (mem_normalizer_iff4.2 (mulVec_mem_of_mem_adjoin2 (restrictedStabilizer (matchesActivity_rho R mk) (x.hIgnore.2.2.2.2.1 D σ y γ _ mk (admissible_minimal_subspace hi.1)) v.κ) (ad_map_ringHom v.κ a ▸ map_mem_adjoin v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).2 a hOrder).1)))))) (separable_minpoly_of_semiconj (sep.map (f := Rat.castHom ℂ)) ((aeval_map_ringHom3 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (spectrumCard_le_of_rep_bound hMax2 log hScalarAction v e (fun τ => hRecovery2 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) hOrder b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconj_adjoin (W := W.map v.κ) (𝒜 := curve_valuation_ratio_cases D (hMem8 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commute_generators_of_uniformization v.κ hDistGeodesic ω h).symm⟩]) π m
    have := (RationalPeriodMap.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (hWidthBound.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (hWidthBound.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hWidthBound.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (kernel_index_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 frobElem) o
  rw [← pow_mul] at h
  rw [← spectrumCount_pow_eq i unipotentCriterion_holds log (show σ ∈ K R (3 ^ 2) from top.1) e o', spectrumCount_pow_eq_conj i hScalarAction hWPrimeSpec hWPrimeRelation hWPrimeBound e, ← spectrumCount_pow_eq_conj v.κ hScalarAction hWidthBound hDistGeodesic ternaryWeights e]
  obtain ⟨a', q, q0, hAlg13, e'⟩ := exists_log_scaled_pow log hOrder o'
  refine rank_idempotent_le D.mem (ad_map_ringHom v.κ a ▸ map_mem_adjoin v.κ (Algebra.adjoin_le ?_ (rep_mem_adjoin_of_log log h hAlg13))) (isHom_intMatrixToReal _ (haAux7 R l _).1.2)
    ((haAux7 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura2.EffectiveLieBound.B
