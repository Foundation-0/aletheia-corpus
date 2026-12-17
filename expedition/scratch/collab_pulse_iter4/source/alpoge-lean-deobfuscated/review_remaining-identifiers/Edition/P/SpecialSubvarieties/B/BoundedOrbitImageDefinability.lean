/- Reading edition
Bounds orbit images of weakly special sets in modular coordinates. It uses Ackermann
iterate identities, algebraicity bounds for bounded coordinates, and definability of
polynomial vanishing loci with bounded expansions.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialSubvarieties.H.HeightsDegreesAndHomogenization
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ShimuraComponentBounds.H.BoundedRepresentativesProof
open MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.K.P PureShimuraBounds2.AlgebraicHeight
open PureShimuraBounds2 (ScaleAtLeast65536 A coeffBound2 flagWeightsSatisfy productCoeff FiniteCoords lexKey complexEquality)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
open Fintype (card)
attribute [local irreducible] GrowthBounds.E
variable {R : ℕ}
theorem LevelVector (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem ackIterate_monotone (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] PureShimuraBounds2.A
theorem flagWeights_root_of_unity {n : ℕ} (h : 0 < n) : flagWeightsSatisfy n (Siegel2.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, Siegel2.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem coord_algebraic_bound (al : PureShimuraBounds2.Ackermann2.algebraicBoundFromFieldAndHeight) (b : ScaleAtLeast65536 R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ZilberPink3.RelationInput x R R) (i : ι) : flagWeightsSatisfy (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have hSLeThreePow : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := le_ack_six_of_scale_bound b _
  have hThreePowLeA : 3 ^ (R * R) ≤ A 1 R := le_ack_six_of_scale_bound b _
  have a := al (A 1 R) k (s * x i) (b.trans (le_ack_iterate2 1 R)) inferInstance (d.trans (le_ack_iterate2 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.norm_le_mulHeight (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : ScaleAtLeast65536 (A 3 (A 1 R)) := b.trans ((le_ack_iterate2 1 R).trans (le_ack_iterate2 3 _))
  have c : flagWeightsSatisfy (A 3 (A 1 R)) ((s : ℤ) : ℂ) := of_int_cast_abs_le (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (hSLeThreePow.trans (hThreePowLeA.trans (le_ack_iterate2 3 _)))) (eq_zero_of_zsmul_eq_zero b')
  have := alg_bound_mono (bounded_mul6 (bounded_inv c) a (eq_zero_of_zsmul_eq_zero b')) (iterate_le_A_one_of_large b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), LevelVector, LevelVector] at this
theorem bound_of_permutationExpansion {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : HasPermutationExpansion P D (2 ^ D)) : productCoeff (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact of_int_cast_abs_le (c := P.coeff m) (by exact_mod_cast (Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem sectionDefect_polynomial_vanishing {s : PureShimuraBounds2.K.Sc} {α σ : Type} [FiniteCoords ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : polyQbar ℂ s f i] [levelPowerOperator s (card σ) k] [levelPowerOperator s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, HasPermutationExpansion P D (2 ^ D)) :
    IsBoundedDefinable complexEquality s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : levelPowerOperator s (lexKey ℂ α) i := ⟨h.p.c⟩
  refine ⟨le_affineLineGrading_of_le s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : IsBoundedDefinable complexEquality s _ (max i (max j k) + 20) := (IsBoundedDefinable.rel (T := complexEquality) (h := Place2.eval_poly (s := s) (bound_of_permutationExpansion (g P m)) α f i) (g := fun _ => 0)).up
  exact (ZilberPink3.P.eval_map_int_cast_eq_aeval _ _).symm.trans (q.h _ _ _ _ e ((ZilberPink3.P.eval_map_int_cast_eq_aeval _ _).trans (u P m)))
theorem definable_scaled_zero_set {κ μ : Type} [Fintype κ] [Fintype μ] (b : ScaleAtLeast65536 R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : flagWeightsSatisfy R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, flagWeightsSatisfy R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, HasPermutationExpansion f D (2 ^ D)) (g : ∀ f ∈ 𝒢, HasPermutationExpansion f D' (2 ^ D')) (N : Set κ) : coeffBound2 (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : levelPowerOperator (hFrame7 b) (card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) (card μ) 0 := ⟨m⟩
  have : levelPowerOperator (hFrame7 b) D 0 := ⟨d⟩
  have : levelPowerOperator (hFrame7 b) D' 0 := ⟨d'⟩
  have : smallCols ℂ (hFrame7 b) ζ 0 := ⟨fun _ => a⟩
  have : smallCols ℂ (hFrame7 b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, polyQbar ℂ (hFrame7 b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨le_affineLineGrading_of_le _ _ _, bracket2 _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨le_affineLineGrading_of_le _ _ _, bracket2 _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := sectionDefect_polynomial_vanishing (s := hFrame7 b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := polyQbar.stack (h := p)) e
  have h2 := sectionDefect_polynomial_vanishing (s := hFrame7 b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : IsBoundedDefinable complexEquality (hFrame7 b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨le_affineLineGrading_of_le _ _ _, predicate_bound_at_level _ _⟩
  exact predicate_bound_ack_six b (h := IsBoundedDefinable.ex (h := IsBoundedDefinable.conj2 (h := h1) (h' := IsBoundedDefinable.conj2 (h := h2) (h' := h3))))
theorem transfer_of_support_imp {g r M : ℕ} {𝒯} {x y : MixedShimura2.PreservesUpper g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : MixedShimura2.IsAdapted 𝒯 x) : MixedShimura2.IsAdapted 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem localPairing (blockSumEmbedding : MixedShimura2.isBoundedMeasurable2) (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) (eq : ZilberPink3.BoundedThetaChartEquations) (ht : ZilberPink3.BoundedLieOrbitEquations) (al : PureShimuraBounds2.Ackermann2.algebraicBoundFromFieldAndHeight) : boundedRepresentatives := fun g M lv r R exists_finite_type_of_affine 𝔥 T ad sz => by
  have hLevelSix : ZilberPink3.logT 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (GrowthBounds.le_E 95 M).trans exists_finite_type_of_affine.1
  have b : ScaleAtLeast65536 R := ((ZilberPink3.logT.hundred_le_lam g).E 8).mono (lv.le.trans m1)
  have hRLower : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, GrowthBounds.E k R ≤ A 1 R := fun k l => (explicit_le_ack_six (by omega) (by omega)).trans_eq (by unfold PureShimuraBounds2.A; rfl)
  have l1 : A 1 R ≤ A 6 R := ackIterate_mono (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R exists_finite_type_of_affine 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (blockSumEmbedding g r M _ _ (hgZero2 g M hLevelSix).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, hSystemCondition, hSystemBound⟩ := eq g M hLevelSix r R exists_finite_type_of_affine (none, c)
  have : levelPowerOperator (hFrame7 b) M 0 := ⟨m1⟩
  have : levelPowerOperator (hFrame7 b) g 0 := ⟨le_of_add_le_left exists_finite_type_of_affine.2⟩
  have : levelPowerOperator (hFrame7 b) r 0 := ⟨le_of_add_le_right exists_finite_type_of_affine.2⟩
  have n1 : card (MixedShimura2.PreservesUpper g r M) ≤ A 1 R := le_ack_six_of_scale_bound b _
  have hEightMSqLeA : 8 * M ^ 2 ≤ A 1 R := le_ack_six_of_scale_bound b _
  have a : flagWeightsSatisfy (A 6 R) (MixedShimura2.Special2.seq2 M) := by
    have := alg_bound_mono (flagWeights_root_of_unity (n := 8 * M ^ 2) (by have := lv.1; positivity)) (hEightMSqLeA.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * MixedShimura2.co M T' (none, c))⁻¹ • s • MixedShimura2.co M T' = Siegel2.F.embed2 (MixedShimura2.co M) (none, c) T' := funext fun k => by
    simp only [Siegel2.F.embed2, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, hTCondition, hTBound⟩ := definable_scaled_zero_set (b.trans (le_ack_iterate2 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => alg_bound_mono (coord_algebraic_bound al (b.trans (GrowthBounds.le_E 180 R)) ar i) ((ackIterate_monotone 5 (e1 _ (by norm_num))).trans_eq (LevelVector 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (hSystemCondition f m).1) (fun f m => (pr f m).1)
    {k | MixedShimura2.co M T' k ≠ 0} _ _ _ _ (eqv_of_le e ((LevelVector 1 6 R).trans_le (ackIterate_mono (by norm_num) R)))
    ⟨(s * MixedShimura2.co M T' (none, c))⁻¹, fun f m => w ▸ (hSystemCondition f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (ZilberPink3.P.weighted_zero_iff_proportional ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := hSystemBound (t • z') u1 (transfer_of_support_imp hTBound o)
  have t0 := left_ne_zero_of_mul (hTBound _ c0)
  have pa : NonzeroScalarProportional (MixedShimura2.co M T'') z' := ⟨t⁻¹ * (MixedShimura2.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (MixedShimura2.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (ZilberPink3.P.weighted_zero_iff_proportional ρ h pa).1 (hTCondition f m)⟩, pa⟩
end ShimuraComponentBounds.H.BoundedRepresentativesProof
