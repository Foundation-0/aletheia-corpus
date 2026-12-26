/- Reading edition
Transfers complexity bounds along renamings and sum splittings, lifts polynomial
coefficients to integer polynomials, and shows iterates of an Ackermann-type function
dominate their argument.
-/

import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.HeightInputs3
open MixedShimura3 MvPolynomial
open PureShimuraBounds2 (ScaleAtLeast65536 A flagWeightsSatisfy productCoeff coeffBound2 FiniteCoords)
open PureShimuraBounds2.AlgebraicHeight (alg_bound_mono bounded_zero3 support_card_and_exponent_bounds)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
open GrowthBounds (Le le_E_one_of_Le)
variable {σ τ : Type} {R d : ℕ}

theorem productCoeff_rename3 {P : MvPolynomial σ ℂ} (h : productCoeff R P) (l : R ≤ d) (p : 1 ≤ d) {e : σ → τ} (i : Function.Injective e) : productCoeff d (rename e P) :=
  ⟨((totalDegree_rename_le _ _).trans h.1).trans l, fun m => by
    by_cases z : (rename e P).coeff m = 0
    · rw [z]; exact bounded_zero3 p
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]
    exact alg_bound_mono (h.2 u) l⟩
theorem complexInvariant_sum_split [Fintype σ] [Fintype τ] {S : (σ → ℂ) × (τ → ℂ) → Prop} (h : coeffBound2 R S) (l : R ≤ d) (p : 1 ≤ d) :
    coeffBound2 d fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl, w.2 ∘ .inr) := fun _ w _ w' u => h () _ () _ fun P Q a b => by
  let e : σ × Unit ⊕ τ × Unit → Empty ⊕ (σ ⊕ τ) × Unit := fun x => .inr (x.map Prod.fst Prod.fst, ())
  have i : Function.Injective e := by rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) c <;> simp_all [e]
  have v : ∀ (w : Unit × (σ ⊕ τ → ℂ)) P, PureShimuraBounds2.ev (K := ℂ) w (rename e P) = PureShimuraBounds2.ev (K := ℂ) (w.2 ∘ Sum.inl, w.2 ∘ Sum.inr) P := fun w P =>
    (eval_rename e _ P).trans (congrArg (eval · P) (funext (by rintro (x | x) <;> rfl)))
  rw [← v, ← v, ← v, ← v]
  exact u _ _ (productCoeff_rename3 a l p i) (productCoeff_rename3 b l p i)
theorem lift [Fintype σ] (ζ : ℂ) {N : ℕ} {f : MvPolynomial σ ℂ} (h : f.totalDegree ≤ d) (n : (σ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Unit ⊕ σ) ℤ, HasPermutationExpansion F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (X (.inl ()) ^ i * ∏ k ∈ m.support, X (.inr k) ^ m k),
    fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl ()) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
theorem embed2 (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) {q : ℚ} (h : flagWeightsSatisfy d q) : ∃ n : ℤ, |n| ≤ (d.factorial * d : ℕ) ∧ (n : ℂ) = d.factorial * q := by
  obtain ⟨P, a, b, c, e⟩ := h
  obtain ⟨u, v⟩ := (algebraic_height_properties d q ⟨P, a, b, c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos u
  refine ⟨k * q.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hk ▸ Nat.le_mul_of_pos_left _ q.den_pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
theorem commutant_bound_of_pow_sub (S : SpecialPointSystem) {p : S.A} (m : p ∈ S.X) {u x : S.κ → ℂ} (a : NonzeroScalarProportional (S.θ p) u) (n : ∀ i, u i ≠ 0 → x i ≠ 0)
    (h : ∀ P : MvPolynomial S.κ ℂ, (∀ q ∈ S.X, ∀ y, NonzeroScalarProportional (S.θ q) y → eval y P = 0) → eval x P = 0) : ∃ T ∈ S.X, NonzeroScalarProportional (S.θ T) x := by
  obtain ⟨s, s0, rfl⟩ := a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne p m)
  obtain ⟨T, t1, t2⟩ := S.model.ratIndicator p m
  refine S.model.image x (fun z => n i (mul_ne_zero s0 hi) (congrFun z i)) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun i v =>
    n i (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i v))⟩ fun k P b c => h P ?_
  rintro q v _ ⟨t, -, rfl⟩
  rw [MixedShimura2.toFiltration_smul2 b, c q v, mul_zero]
theorem A_comp_eq_add (m n R : ℕ) : A m (A n R) = A (m + n) R := (Function.iterate_add_apply _ _ _ _).symm
theorem le_ack_iterate2 {a : ℕ} (b : ScaleAtLeast65536 R) (h : Le 99 R a) : a ≤ A 1 R :=
  have : 65536 ≤ R := b
  (le_E_one_of_Le b h).trans (explicit_le_ack_six (by omega) (by omega))
theorem le_ackIter (k R : ℕ) : R ≤ A k R := ackIterate_mono (Nat.zero_le k) R
attribute [local irreducible] PureShimuraBounds2.A

theorem main_height_assembly (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) : GenericParameterFromLattice := fun hBaseInput hMinorsLemma b B => by
  have hBoundedAll : ∀ k, ScaleAtLeast65536 (A k b) := fun k => le_trans B (le_ackIter k b)
  obtain ⟨-, -, ζ, hTraceBounds, hTopGram, hRatioBound, hDerivFourth, hZAux⟩ := hMinorsLemma (A 10 b) {z | flagWeightsSatisfy (A 10 b) z} (hBoundedAll 10) fun _ h => h
  rw [A_comp_eq_add] at hTraceBounds hDerivFourth hZAux
  have l1 : A (1 + 10) b ≤ A 20 b := ackIterate_mono (by norm_num) b
  have hA10LeA11 : A 10 b ≤ A (1 + 10) b := ackIterate_mono (by norm_num) b
  have hA1A11LeA20 : A 1 (A (1 + 10) b) ≤ A 20 b := (A_comp_eq_add _ _ _).trans_le (ackIterate_mono (by norm_num) b)
  have hMinors11 := hBoundedAll (1 + 10)
  generalize A (1 + 10) b = d at *
  refine ⟨ζ, ?_, fun s e x h => ?_, fun S S' hUniformPow c c' hCoeffRel p p' u u' x x' r a a' hf n n' => ?_⟩
  · rw [← hRatioBound] at hZAux
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hTopGram.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, hZAux.1.trans l1, fun _ => rfl, ?_⟩
    have h := PureShimura2.GeometricPointStabilizers.HasBoundedProjectiveCoords.height_bound3 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨hTopGram, fun s => (algebraic_height_properties _ _ ((algebraic_height_properties _ _ hTraceBounds).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [MixedShimura2.Special2.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  · obtain ⟨q, -, -, rfl⟩ := hDerivFourth x (alg_bound_mono h (le_ackIter 10 b))
    exact (Polynomial.aeval_algHom_apply (s : ℂ →+* ℂ).toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) e)
  have c2 : Fintype.card (S.κ ⊕ S'.κ) ≤ A 1 b := le_ack_iterate2 B (by rw [Fintype.card_sum]; exact Le.add (Le.pairSub c) (Le.pairSub c'))
  have id := ((hBaseInput Unit _ (A 1 b) _ () (hBoundedAll 1) (Nat.zero_le _) c2 (complexInvariant_sum_split hCoeffRel (le_ackIter 1 b) (le_trans (by norm_num) (hBoundedAll 1)))).2 _
    (Or.inl rfl)).2 (·.elim)
  rw [A_comp_eq_add] at id
  have key : ∀ f : MvPolynomial (S.κ ⊕ S'.κ) ℂ, (∀ q q' y y', hUniformPow.R q q' → NonzeroScalarProportional (S.θ q) y → NonzeroScalarProportional (S'.θ q') y' →
      eval (Sum.elim y y') f = 0) → eval (Sum.elim x x') f = 0 := fun f h => by
    refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Sum.elim x x'))) fun w ⟨q, q', r, a, a'⟩ =>
      (congrArg (eval · f) (Sum.elim_comp_inl_inr w).symm).trans (h q q' _ _ r a a')
    rintro g ⟨g1, g2, hMemAll⟩
    choose q cartanForm_map_one complement_mul_add theta_structure_properties using fun m => hDerivFourth _ (hMemAll m)
    choose k k1_2 k2 using fun m i => embed2 algebraic_height_properties (complement_mul_add m i)
    obtain ⟨F, f1, f2⟩ := lift ζ (g2.trans hA10LeA11) k d.factorial k1_2 fun m => by
      rw [← theta_structure_properties, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (cartanForm_map_one m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [k2, Rat.smul_def, mul_assoc]
    have hEvalZero : eval (Sum.elim u u') g = 0 := g1 _ ⟨p, p', r, a, a'⟩
    have D : ∀ {j}, Le j d d := Le.pairSub le_rfl
    have := hf F (fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
      exact_mod_cast ((le_ack_iterate2 hMinors11 (Le.mul (Le.of_le2 (support_card_and_exponent_bounds (c2.trans ((ackIterate_mono (by norm_num) b).trans hA10LeA11)) (g2.trans hA10LeA11))
        (Le.pow (Le.add D Le.discriminant_estimates_le_bound) (Le.add D Le.discriminant_estimates_le_bound))) (Le.mul (Le.add D Le.discriminant_estimates_le_bound) (Le.mul (Le.factorial3 D) D)))).trans hA1A11LeA20).trans
        Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 ((le_ack_iterate2 hMinors11 (Le.add D D)).trans hA1A11LeA20)) (by positivity) (by positivity)))
      (by rw [f2, hEvalZero, mul_zero])
    rw [f2] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  obtain ⟨T, t1, t2⟩ := commutant_bound_of_pow_sub S (hUniformPow.mem _ _ r).1 a n fun P h => (eval_rename Sum.inl (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r a _ => (eval_rename _ _ _).trans (h q (hUniformPow.mem _ _ r).1 y a))
  obtain ⟨T', hTargetSpec, hTargetEval⟩ := commutant_bound_of_pow_sub S' (hUniformPow.mem _ _ r).2.1 a' n' fun P h => (eval_rename Sum.inr (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r _ a => (eval_rename _ _ _).trans (h q' (hUniformPow.mem _ _ r).2.1 y' a))
  obtain ⟨𝓡, -, cl⟩ := hUniformPow.cl
  refine ⟨T, T', ?_, t2, hTargetEval⟩
  obtain ⟨s, s0, rfl⟩ := t2
  obtain ⟨s', s1, rfl⟩ := hTargetEval
  refine (cl T t1 T' hTargetSpec s s' s0 s1).1 fun f m => key f ?_
  rintro q q' _ _ r ⟨t, t0, rfl⟩ ⟨t', t1, rfl⟩
  exact (cl q (hUniformPow.mem _ _ r).1 q' (hUniformPow.mem _ _ r).2.1 t t' t0 t1).2 r f m
end ShimuraComponentBounds.HeightInputs3
