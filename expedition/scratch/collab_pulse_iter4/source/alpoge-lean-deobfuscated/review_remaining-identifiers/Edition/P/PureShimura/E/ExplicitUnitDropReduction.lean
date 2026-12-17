/- Reading edition
Combines subdatum construction, automorphy factor pullback and approximable restriction to
give explicit exponents for coordinate bounds on subdata after removing a unit involution.
-/

import P.PureShimura.B.BoundedCoordinateDescentData
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Ab.H
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix)
open Siegel2 (CoordinateFamily MatrixFamily)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : Datum2) (l : SquareMatrix D.n ℚ) (r : Fin D.n → MatrixFamily g ℚ) (τ : Vec2 D.n ℝ → CoordinateFamily g) (𝒥 : Vec2 D.n ℝ → ℂ)
  (Γ : Subgroup (IntGL D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem drop_unit_explicit (hStepBound19 : subdatumConstructionExplicit) (adic_lift_theorem : automorphyFactorPullbackExplicit) (uniform_bound_assembly : approximableRestrictionExplicit) {D₀ H₀ : Datum2} {t₀ φ₀ c₀} (s₀ : isIrreducibleDatum D₀) (i₀ : D₀.EquivariantBasisChanges D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : FixedLocusEmbedding D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 65) PureShimuraBounds2.WeightedTensor.Condition fun (q' : ℚ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 65) PureShimuraBounds2.WeightedTensor.Condition fun (p : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 65) PureShimuraBounds2.WeightedTensor.Condition fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 (PureShimuraBounds2.WeightedTensor.Condition c)))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 66) PureShimuraBounds2.WeightedTensor.Condition fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι (fun _ => t₀) (fun _ => t) → neatCompatibleMonoid D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      withinBounds (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' scale22 Γ', FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) ∧ hasBoundedDenominator 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ AdmissibleExtension H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.EquivariantBasisChanges D l ∧ l * l = 1) ∧
        withinBounds M N b e (p' * a) (q * q') H 1 r' (fun x => τ (reindexRat φ x + reindexRat (α * ι) c₀)) scale22 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, queryKey γ * l = l * queryKey γ → ∃ γ' ∈ Γ', ∀ y, reindexRat φ (act2 γ' y) + reindexRat (α * ι) c₀ = act2 γ (reindexRat φ y + reindexRat (α * ι) c₀)) ∧
        ∀ k c₂, IntegralBasisChange H (fun x => τ (reindexRat φ x + reindexRat (α * ι) c₀)) M (N * (p' * a)) (N * b) (scale22 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          IntegralBasisChange D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', hStepBound19⟩ := hStepBound19 D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, adic_lift_theorem⟩ := adic_lift_theorem n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, uniform_bound_assembly⟩ := uniform_bound_assembly q' n g q
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 (PureShimuraBounds2.WeightedTensor.Condition c)))))))) (PureShimuraBounds2.WeightedTensor.Condition c₁) (PureShimuraBounds2.WeightedTensor.affineLineGrading 65) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  have : PureShimuraBounds2.WeightedTensor.Control ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 (PureShimuraBounds2.WeightedTensor.Condition c)))))))) (PureShimuraBounds2.WeightedTensor.Condition c₃) (PureShimuraBounds2.WeightedTensor.affineLineGrading 65) := ⟨PureShimuraBounds2.WeightedTensor.FieldInequalityAt.le⟩
  obtain ⟨e, he⟩ := PureShimuraBounds2.WeightedTensor.of_exists (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using eval_le_pow (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s hDown hQuarterMin ex ia la hAuxCondition o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, hEmbeddingCondition, kl, hRoutingCondition, hRoutingLowerBound, dl, lv, sp⟩ := hStepBound19 D ι X t X α l s hDown hQuarterMin ex ia la
  obtain ⟨Γ', hGammaLift, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, hJCondition, hJMem, hj⟩ := adic_lift_theorem D H l φ _ hDown s hRoutingCondition hRoutingLowerBound u kl
  generalize reindexRat (α * ι) c₀ = z at *
  obtain ⟨ψ, hPsi⟩ := exists_inverse3 u
  have fx : ∀ y ∈ H.X, reindexRat φ y + z ∈ IsTrivialOn D (realSquareMatrix l) := fun y m => u.commutant_bound_of_pow_sub.le ⟨y, m, rfl⟩
  obtain ⟨hTrivialSetSubset, cm⟩ : IsTrivialOn D (realSquareMatrix l) ⊆ IsTrivialOn D (realSquareMatrix l₀) ∧ ∀ γ, queryKey γ * l = l * queryKey γ → queryKey γ * l₀ = l₀ * queryKey γ := by
    rcases hAuxCondition with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => fixedLocus_one.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have hJNonzero : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (blockMinGram_pos2 bounded_frobenius_prime_holds domain_automorphism_properties3 (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', queryKey γ * φ = φ * queryKey γ' → queryKey γ * l = l * queryKey γ → ∀ y, reindexRat φ (act2 γ' y) + z = act2 γ (reindexRat φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← rationalAction_eq_action, ← rationalAction_mul, ← a, rationalAction_mul, rationalAction_eq_action, act2, act2, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have hTransformedEval : ∀ y i, totalVariationDistance H (fun x => τ (reindexRat φ x + z)) M (N * b) ((fun y => 𝒥 (reindexRat φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * totalVariationDistance D τ M (N * b) (𝒥 ^ N) (reindexRat φ y + z) i := fun y i => by simp only [totalVariationDistance, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', queryKey γ * φ = φ * queryKey γ' → queryKey γ * l = l * queryKey γ → ∀ y ∈ H.X, ∀ k,
      j (act2 γ' y) ^ (a * N * k) * D.idx5 (domainActionMatrix D γ) (reindexRat φ y + z) ^ (N * (p * a) * k) =
        H.idx5 (domainActionMatrix H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (reindexRat φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans hDown), by omega,
    mono42 hEmbeddingCondition (by omega), ⟨hRoutingCondition, hRoutingLowerBound⟩, ⟨mono43 (uniform_bound_assembly D l₀ r τ (X + (3 * X + 2) ^ c₁) hDown s (mono42 hQuarterMin (by omega)).2.2.2.2.1
      (mono43 o.intCast_mulVec_eq (by omega)) l H φ z hTrivialSetSubset hRoutingCondition hRoutingLowerBound (denomBound_mono dl (by omega)) u d1 kl) (by omega),
      ⟨mul_pow2 ((hl _).2 ⟨𝒥, o.hProd5.1, fun _ _ => rfl⟩) hJCondition.1 a, o.hProd5.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨hGammaLift.1, hGammaLift.2.1, hGammaLift.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, hMCondition, F, ⟨f1, f2⟩, hMulFactorialLeScale⟩ => ?_⟩
  · rw [← k.2 _ (hTrivialSetSubset (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine uniform_basis_bound_of_scaled (o.fr γ m' (cm γ a2) _ _ (hTrivialSetSubset (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (hJNonzero _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (hGammaLift.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, hTransformedEval, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hTransformedEval, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.idx5 _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (hJNonzero y m)
  have hProductMem := fun i => (relMatrix H).mul_mem (isModular_iff.1 (f1 i)).1 ((relMatrix H).pow_mem hJMem (a * N * k))
  choose G hOneLe11 G2 using fun i => (hl _).1 (hProductMem i).1
  have hFFactorization : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (reindexRat φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, hMCondition.trans (by exact_mod_cast budget (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨hOneLe11 i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := hProductMem i
    obtain ⟨C', h'⟩ := hSegment ψ (-reindexRat ψ z) C J
    refine ⟨C', J, u.commutant_bound_of_pow_sub ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (hPsi y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.commutant_bound_of_pow_sub ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (hGammaLift.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← hFFactorization i _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (hGammaLift.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← hFFactorization i y v]
    exact (isModular_iff.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := hSegment φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (reindexRat φ y + z)) (isModular_iff.2 ⟨(relMatrix H).mul_mem ((relMatrix H).pow_mem hJCondition _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.commutant_bound_of_pow_sub ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (fixedLocus_one.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => hFFactorization i y m)
  obtain ⟨y, m, rfl⟩ := u.commutant_bound_of_pow_sub.ge ⟨v'.1.1, v⟩
  refine uniform_basis_bound_of_scaled (hMulFactorialLeScale _ y (rationalAction_one y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast budget (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, hTransformedEval, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (hFFactorization i y m)
end PureShimura2.ModularFunctionBounds.Ab.H
