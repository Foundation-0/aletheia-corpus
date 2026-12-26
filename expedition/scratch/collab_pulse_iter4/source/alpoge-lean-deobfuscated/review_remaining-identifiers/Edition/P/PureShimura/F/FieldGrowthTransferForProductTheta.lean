/- Reading edition
Uses homogeneous polynomial vanishing and products of theta coordinates on paired domains
to show that bounded field data at a point transfers with linear growth to its lifted
image.
-/

import P.PureShimura.T.TopLevelFrameAndLiftSpecifications
import P.PureShimura.K.KillingOrthogonalityReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Top.FieldGrowthTransfer
open MvPolynomial Module Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.CoordinateAgreement
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (AlgNumbers)

theorem eval_smul_homogeneous5 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def IsBoundedAlgebraicVector {κ : Type} (k : TriBits) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {blockFamily2 : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def outerProduct (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def natSmulCancels (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem natSmulCancels.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : natSmulCancels φ W x) (s : ℂ) : natSmulCancels φ W (s • x) := fun k P a b => by
  rw [eval_smul_homogeneous5 a, h k P a b, mul_zero]
theorem outerProduct_smul (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : outerProduct (s • p) (s' • q) = (s * s') • outerProduct p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem chart2 (fib : RelativeScaledBasisBound) [Fintype κ] [Fintype κ'] (m : Siegel2.F.ImportedModel X₁ θ 𝒯) (m' : Siegel2.F.ImportedModel X₂ θ' blockFamily2)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (hDefinable7 : Siegel2.F.idealDefinedOver (fun τ => outerProduct (θ (π τ)) (θ' (π' τ))) AlgNumbers W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | natSmulCancels (fun τ => outerProduct (θ (π τ)) (θ' (π' τ))) W (outerProduct (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : blockFamily2) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : TriBits) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → IsBoundedAlgebraicVector k η (θ (π τ)) →
      ∃ k' : TriBits, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ IsBoundedAlgebraicVector k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => outerProduct (θ (π τ)) (θ' (π' τ))) = φ at hDefinable7 cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ natSmulCancels φ W (outerProduct p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ AlgNumbers), eval x (map (algebraMap AlgNumbers ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') AlgNumbers, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (outerProduct p (q ∘ some))).toLinearMap)).2 ?_ (hDefinable7 k P a b)
      rintro Q ⟨hBounded, hIsFormula, hQSpec⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, hIsFormula μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') AlgNumbers)) Q) =
            eval (outerProduct p (q ∘ some)) (map (algebraMap AlgNumbers ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [outerProduct])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ hBounded hQSpec))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, NonzeroScalarProportional (θ x) p) ∧ ∃ x' ∈ X₂, NonzeroScalarProportional (θ' x') (q ∘ some) := fun p q ⟨hY1, y2, hYRest⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (hY1.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (outerProduct p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← eval_smul_homogeneous5 a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := hYRest k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, hY1, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (outerProduct p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← eval_smul_homogeneous5 a]
        rfl
      have := hYRest k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap AlgNumbers ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (ratio_eq_of_proportional2 b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, outerProduct_smul, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 hTorsion15 hNorm13 h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 hTorsion15 i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, outerProduct_smul]
    exact natSmulCancels.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hCSpec⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) hNorm13
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', b1, b2, first_index_card_le_two_pow_T, s' / θ' (π' τ) c₁, div_ne_zero hNormPowBound2 a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact hCSpec (some (some j))

theorem exists_isBoundedAlgebraicVector_transfer (fib : RelativeScaledBasisBound) [Fintype κ] [Fintype κ'] (m : Siegel2.F.ImportedModel X₁ θ 𝒯) (m' : Siegel2.F.ImportedModel X₂ θ' blockFamily2)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (hDefinable7 : Siegel2.F.idealDefinedOver (fun τ => outerProduct (θ (π τ)) (θ' (π' τ))) AlgNumbers W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | natSmulCancels (fun τ => outerProduct (θ (π τ)) (θ' (π' τ))) W (outerProduct (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : TriBits) η, FiniteDimensional ℚ k → 0 ≤ η → IsBoundedAlgebraicVector k η (θ (π τ)) →
      ∃ k' : TriBits, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ IsBoundedAlgebraicVector k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × blockFamily2 => chart2 fib m m' hW hDefinable7 cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η hNorm13 h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.ratIndicator _ (hW τ h).1
  obtain ⟨T', t', hTorsion15⟩ := m'.ratIndicator _ (hW τ h).2
  obtain ⟨k', b1, b2, first_index_card_le_two_pow_T, s, s0, hNormPowBound2⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 hTorsion15 hNorm13 h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', b1, b2, first_index_card_le_two_pow_T.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(hNormPowBound2 i).1, (hNormPowBound2 i).2.1, fun σ =>
    ((hNormPowBound2 i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : Datum2} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem mem_center_of_relation {y : Vec2 D.n ℝ} {a : Vec2 D.n ℚ} (e : IsKilledByAd D y a) : a ∈ D.lieCenter (D.partner y) := mem_centralizer_iff2.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [base_scale_input, b, c, ad_zero, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ project2 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := mem_real_span_iff_rho_add_central.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, show ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.partner y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [ad_mul_vec_antisymm, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem baseChangePointMap_sub (x a : Vec2 D.n ℝ) (x' a' : Vec2 D'.n ℝ) : prob e x x' - prob e a a' = prob e (x - a) (x' - a') := funext fun i => by
  simp only [prob, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem baseChangePointMap_inl (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : (fun i => prob e x x' (e (.inl i))) = x := funext fun i => by simp [prob]
theorem baseChangePointMap_inr (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) : (fun i => prob e x x' (e (.inr i))) = x' := funext fun i => by simp [prob]
theorem pairPoint_split (w : Vec2 E.n ℝ) : prob e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [prob]
theorem hProjRight {γ : IntGL E.n} {a : IntGL D.n} {b : IntGL D'.n} (h : γ.1 = shiftedVertexProduct e a.1 b.1) (x : Vec2 D.n ℝ) (x' : Vec2 D'.n ℝ) :
    act2 γ (prob e x x') = prob e (act2 a x) (act2 b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [act2, h, shiftedVertexProduct, prob, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : Vec2 D'.n ℝ}
theorem special_and_comparison_of_lift (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (lieCenter : ad D'.L ℝ z * realMatrix α = 0 ∧ D'.shiftDerivation (D'.partner z) = ⊥)
    {y₁ : Vec2 D.n ℝ} (cm : D.IsSpecialPoint y₁) (mem : realMatrix α *ᵥ y₁ + z ∈ D'.X) {U : RationalSubspace D.n} (hFlat13 : D.IsMinimalLie U y₁) :
    D'.IsSpecialPoint (realMatrix α *ᵥ y₁ + z) ∧ UniformPowerComparison D D' U α y₁ (realMatrix α *ᵥ y₁ + z) := by
  have hAdCompat : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, IsKilledByAd D' z (α *ᵥ x) := fun x => by rw [IsKilledByAd, ← realMatrix_mulVec_cast, mulVec_mulVec, lieCenter.1, zero_mulVec]
  have hBracketClosed : ∀ a ∈ (D.partner y₁).map α.mulVecLin ⊔ D'.partner z, ∀ b ∈ (D.partner y₁).map α.mulVecLin ⊔ D'.partner z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, b1, rfl⟩, b', b2, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, ad_add, add_mulVec, mulVec_add, mulVec_add, ← hAdCompat, mem_centralizer_iff2.1 (shift_derivation_eq_bot_iff.1 cm.2 b1) a a1,
      ad_mul_vec_antisymm _ b', mem_centralizer_iff2.1 (mem_center_of_relation (hz a)) b' b2, mem_centralizer_iff2.1 (mem_center_of_relation (hz b)) a' a2, mem_centralizer_iff2.1 (shift_derivation_eq_bot_iff.1 lieCenter.2 b2) a' a2]
    simp
  have l : D'.partner (realMatrix α *ᵥ y₁ + z) ≤ (D.partner y₁).map α.mulVecLin ⊔ D'.partner z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [hBracketClosed a ha b hb]
      exact zero_mem _
    · rw [realSpan_sup, map_real_span_mem]
      exact Submodule.add_mem_sup ⟨y₁, (admissible_minimal_subspace cm.1).2.2, rfl⟩ (mem_realSpan_sInf_iff.2 fun _ => And.right)
  refine ⟨⟨mem, shift_derivation_eq_bot_iff.2 fun b hb => mem_centralizer_iff2.2 fun a ha => hBracketClosed a (l ha) b (l hb)⟩, hFlat13, mem, fun x _ => ⟨fun x' _ => hAdCompat x x', ?_⟩⟩
  rw [ad_add, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, ad_mul_vec_antisymm, ad_rat_cast_real, mulVec_mulVec, ← ratMatrixToReal_mul, ← lie,
    ratMatrixToReal_mul, ← mulVec_mulVec, ← ad_rat_cast_real, ad_mul_vec_antisymm (countable_algebraicClosure_rat x), mulVec_neg, neg_neg]

theorem countable_fiber (lp : productCompat) (hBaseChange16 : IsProductDatum e) {U : RationalSubspace D.n} {G : RationalSubspace E.n} (hThetaPair : ∀ x x', prob e x x' ∈ project2 G ↔ x ∈ project2 U ∧ x' = realMatrix α *ᵥ x)
    (y₁ x : Vec2 D.n ℝ) : {x' | prob e x x' ∈ orbitSet (E.level2 3) (E.subspaceSlice G (prob e y₁ (realMatrix α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (IntGL n) := fun n =>
    have : Countable (SquareMatrix n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : IntGL D.n × IntGL D'.n => act2 g.2 (realMatrix α *ᵥ act2 g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e hBaseChange16).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, prob e a b = w := ⟨_, _, pairPoint_split e w⟩
  rw [baseChangePointMap_sub, hThetaPair, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [hProjRight e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [baseChangePointMap_inl, baseChangePointMap_inr] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]

theorem productTheta_eq {κ κ' : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (θ' : Vec2 D'.n ℝ → κ' → ℂ) :
    stateAt e θ θ' = fun w => outerProduct (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end PureShimura2.Top.FieldGrowthTransfer
