/- Reading edition
Project Zilber–Pink · P.M08808

For each datum D, the hypotheses of FieldExtensionHeightStep give one
exponent c that works for all A ≥ 2 and all supported y, y′ over k₀ ≤ k.
Either y′ belongs to the level-three orbit of a Lie domain through y
with level parameter at most A^c, or we get a bound on inertia.
For any finite set of primes of k where inertia carries the level-three
theta coordinate ratios of y to those of y′, the sum of the log norms
divided by [k : ℚ] is at most
logRootDiscriminant2 k₀ / A + (A + [k : ℚ])^c.

The induction parameter j must exceed the codimension of b. This makes
the case j = 0 vacuous. At a successor step, chooseFrame uses y, b
and the level N ≤ A^a to produce x and a set Q of possible Galois
images with |Q| ≤ (N + 2)^κ. The powers q and e are chosen to ensure
|Q| + 1 ≤ A^q and W (A^q)^3 A ≤ A^e.

If x is small at scale (A^e)^c₁, its witness U enlarges b strictly
to b ⊔ U. The new level N N′ is at most A^(a + e c₁). The dimension
gain lets us use the induction hypothesis with one less unit of j.
Otherwise smallOrValuation supplies the local estimate needed to
apply the theta ratio alternative. The final application moves y into
R by a congruence action and takes b = ⊥, N = 1.

The first lemma supplies an unramified level for an algebraic number.
The last two theorems extract the discriminant estimate and assemble
the height step from the bundled inputs.
-/

import P.Shimura.L.LocalProductHeightEstimates
import P.Shimura.D.DiscriminantGrowthEstimate
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.MatrixPresentation
open Matrix Module PureShimura2 PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht
  logRootDiscriminant2 LaurentPoly isInertConjugate WeightedTensor GlobalSections2)
open CoordinateAgreement (add_le_pow_of_le_pows pow_le_pow_mul6)

open IntermediateField in
theorem exists_unramified_level : UniformFixingOfAlgebraics := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, hLevelPos, h⟩ := MixedShimura2.Special2.IsUniformizerLike.exists_unramified_level ℚ⟮ζ⟯
  exact ⟨N, hLevelPos, fun O σ a =>
    (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem height_step_of_inputs (wt : WeightedTensor) (h0 : GlobalSections2)
    (f1 : ThetaMatrixArithmetic.pairedRowProduct) (lv : F.CanonicalHeights2)
    (specialLie : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties)
    (lieTransport : F.LieDomainTransportByIsomorphism)
    (symplecticDiagonalization : BoundedSymplecticDiagonalization) : FieldExtensionHeightStep := by
  intro re quadraticProjection galoisTransport m0 hK pt t1 t2 frameOrbitBound
    galoisSupportAndDegree _ _ preservesLeaves rootDiscriminant S smallOrValuation sz D
  obtain ⟨κ, R, hR, chooseFrame⟩ :=
    fix_advice re quadraticProjection m0 pt t1 t2 frameOrbitBound (S.C D)
  obtain ⟨c₁, smallOrValuation⟩ := smallOrValuation D
  obtain ⟨W, la⟩ :=
    exists_uniform_theta_ratio_bound wt h0 f1 exists_unramified_level
      galoisTransport m0 hK preservesLeaves rootDiscriminant sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R,
      ∀ y' (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k],
      (S.C D).Support2 k₀ y → k₀ ≤ k → (S.C D).Support2 k y' → ∀ b (N : ℕ),
      D.IsMinimalLie b y → b ≤ D.partner y → D.PrimePowerOrbitLocalSpec b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (Vec2 D.n ℚ) < finrank ℚ b + j → levelPowerOperator D (A ^ c) y y' ∨
        LaurentPoly k (isInertConjugate (coordinateRatio ((S.C D).θ 3 y))
          (coordinateRatio ((S.C D).θ 3 y')))
          (logRootDiscriminant2 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h =>
        absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)),
        fun A A2 y hy y' k₀ k _ _ i₀ hkLe i' b N tb lb hOrbitB hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, hCardQ, hQ⟩ := chooseFrame y hy b N tb hOrbitB
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases hSmall : H.Small2 D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, hMinimalU, hULePartner, hOrbitU, hN'⟩ := hSmall
        obtain ⟨s1, s2, hStrictJoin, hOrbitJoin⟩ :=
          isMinimalLie_sup_of_rationalSlTwoFrame specialLie minLie symplecticDiagonalization
            tb lb w p hMinimalU hULePartner ne hOrbitB hOrbitU
        refine (ih A A2 y hy y' k₀ k i₀ hkLe i' _ _ s1 s2 hOrbitJoin ?_
          (by have := Submodule.finrank_lt_finrank_of_lt hStrictJoin; omega)).imp
          (fun ⟨V, M, a1, a2, a3, hLevelBound, hOrbitMembership⟩ =>
            ⟨V, M, a1, a2, a3, hLevelBound.trans (pow_le_pow_right₀ A1 (by omega)), hOrbitMembership⟩)
          fun h => localProduct_mono h (fun _ => id)
            (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have hWLePow : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ hkLe i'
        (((minLie D b y).2 tb).1 x w)
        (PrimeFiltrationFamily.lie_domain_eq_of_admissible w.2 ▸
          PrimeFiltrationFamily.mem_own_lie_domain tb.1.1) hQ
        (fun x' E _ ξ h h' =>
          (smallOrValuation _ (A2.trans (le_self_pow₀ A1 (by omega)))
            x x' E ξ h h').resolve_left hSmall)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, hOrbitB, hN.trans (pow_le_pow_right₀ A1 (by omega)),
            PrimeFiltrationFamily.lie_domain_eq_of_admissible w.2 ▸ h⟩)
          fun h => localProduct_mono h (fun _ => id)
            (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ add_le_pow_of_le_pows A2 (le_trans (by exact_mod_cast hCardQ)
          (pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := hWLePow A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (hWLePow _ p2) (by gcongr) (by positivity) (by positivity))
          (add_le_pow_of_le_pows p2
          (pow_le_pow_left₀ d0 (by linarith) 2)
            (pow_le_pow_mul6 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (Vec2 D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ hkLe i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (galoisSupportAndDegree D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ hkLe i' ⊥ 1
    ⟨PrimeFiltrationFamily.bot_compatible i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero,
      fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(theta_eq_iff_mem_congruence_orbit i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := level_power_operator_arithmetic_action_left lv lieTransport (inv_mem hγ) h
  rwa [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel,
    PrimeFiltrationFamily.arithmeticAction_one_apply] at this

theorem aux_statement_of_inputs (a : OptimalSubvarietyInputs) : RootDiscriminantBound :=
  discriminant_estimate_holds a.G.f.fieldTag
theorem height_step_of_bundles (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs)
    (y : AuxiliaryConstructionInputs) (f1 : ThetaMatrixArithmetic.pairedRowProduct) :
    FieldExtensionHeightStep :=
  height_step_of_inputs a.wt a.h0 f1 x.lv x.overflow_le_bucket_capacity x.minLie
    x.map_arithmeticAction2 y.exists_iterated_contraction
end MixedShimura3.MatrixPresentation
