/- Reading edition
Bounds the complexity of independently scaled theta pairs using family equations,
transfers the bound across coordinate changes, and constructs a common field generator.
-/

import P.SpecialPoints.P.ProjectiveModelReductionCriteria
import P.SpecialPoints.H.HomogeneousCoordinateAugmentation
import P.SpecialPoints.H.HomogeneousFormsAndCoordinateEstimates
import P.SpecialPoints.A.AckermannIterateAndEquivalence

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.ScaledThetaPairBounds
open PureShimura2 K ThetaEval
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem dist2 {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : ScaleAtLeast65536 b)
    (l : r + m + n ≤ b) (d : coeffBound2 b (· ∈ Y)) (p : productCoeff b Φ) :
    coeffBound2 (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨show r ≤ b by omega⟩
  have : levelPowerOperator (hFrame7 B) m 0 := ⟨show m ≤ b by omega⟩
  have : levelPowerOperator (hFrame7 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) d).comp
  have := Place2.eval_poly (s := hFrame7 B) p
  exact predicate_bound_ack_six B
theorem scaled_pair_bound_of_family_equation (lv : PureShimura2.F.CanonicalHeights2) (de : existsWeightZeroQuotient) : scaledPairBoundFromFamilyEquation := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d hData ⟨-, -, -, -, tr⟩ ⟨hAux, -⟩
  have lw : ∀ γ ∈ D.level2 M, ∀ y ∈ D.X, θ (act2 γ y) = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have hEvalZeroIff : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, ThetaEval.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (hAux y v s s0)).1
  refine P.predicate_bound_mono (?_ : coeffBound2 (A 1 b) _) ((hcLe3 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := dist2 (n := 0) B (by omega) d hData _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((hEvalZeroIff y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [augmentedCoords]⟩
  obtain ⟨q, hq⟩ := (hEvalZeroIff y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (((lv D M).1 γ).1 g).1 hy
  have w : D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨act2 γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (act2 γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (act2 γ y) p ^ 1 * θ (act2 γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem two_pow_d_le_D {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : ScaleAtLeast65536 b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : coeffBound2 b (· ∈ Y)) (p : ∀ m, productCoeff b (a m)) :
    coeffBound2 (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : levelPowerOperator (hFrame7 B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨show r ≤ b by omega⟩
  have : levelPowerOperator (hFrame7 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) d).comp
  have := fun m => Place2.eval_poly (s := hFrame7 B) (p m)
  exact predicate_bound_ack_six B
theorem scaled_pair_bound_of_coordinate_change : scaledPairBoundTransfer := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.predicate_bound_mono (?_ : coeffBound2 (A 1 b) _) ((hcLe3 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, hFVSpec, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := two_pow_d_le_D (Y := {w | scaledThetaPairs D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [MixedShimura2.toFiltration_smul2 (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, hThetaCoordNe⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have hPowNeZero := pow_ne_zero l hThetaCoordNe
  have x0 := mul_ne_zero hFVSpec (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero hThetaCoordNe hPowNeZero))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) hPowNeZero), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem hControl5 (fl : K.boundedPrimitiveElementStatement) (algebraic_height_properties : K.algebraicHeightProperties) : commonModelFieldGenerator := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | flagWeightsSatisfy ((hcLe3 B).affineLineGrading 3) z} ((hcLe3 B).exists_model_with_given_periods 3) fun _ h => h
  have hHeightNine := AlgebraicHeight.le_ack_iterate2 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (AlgebraicHeight.alg_bound_mono h (AlgebraicHeight.le_ack_iterate2 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have exists_int_polynomial_same_zeros := fun G : MvPolynomial (Fin r) ℂ => termModel.exists_int_polynomial_same_zeros (c := (hcLe3 B).affineLineGrading 4) (G := G) algebraic_height_properties a3 (le_affineLineGrading_of_le (hcLe3 B) _ 9) (le_affineLineGrading_of_le (hcLe3 B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, SizeAtMost2 b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, SizeAtMost2 (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, cartanForm_map_one, complement_mul_add⟩ := Q.H.exists_bounded_polynomial_specialization B h.card (Closure3.Coordinates3.bounded_root_of_integer_equation B p0 p1 p2) u
    (exists_int_polynomial_same_zeros G cartanForm_map_one).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [complement_mul_add])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans hHeightNine, h.form.imp fun _ u => ⟨u.1, u.2.1.trans hHeightNine, u.2.2⟩, h.ne, h.sep,
    termModel.hSizeBound10 (AlgebraicHeight.alg_bound_mono a1 ((hcLe3 B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end PureShimuraBounds2.ProjectiveModelReduction.ScaledThetaPairBounds
