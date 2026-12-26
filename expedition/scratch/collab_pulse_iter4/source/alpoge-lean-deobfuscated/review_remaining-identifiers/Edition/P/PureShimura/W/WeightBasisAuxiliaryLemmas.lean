/- Reading edition
Collects auxiliary facts on polynomial growth bounds, uniform basis degree bounds under
powers and scalings, rational matrix actions, congruence subgroup invariance and
monotonicity of boundedness predicates.
-/

import P.PureShimura.D.DenominatorBoundCalculus
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.A.AutomorphismComponentClosedness
import P.PureShimura.C.CramerKernelSpanAndIntegralBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Ab
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix)
open Siegel2 (CoordinateFamily MatrixFamily EventuallyOnPositiveMultiples)
open NormedSpace (exp)

theorem eval_le_pow (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (scale_le_level_bound a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem budget {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem and8 {P Q : ℕ → Prop} (a : EventuallyOnPositiveMultiples P) (b : EventuallyOnPositiveMultiples Q) : EventuallyOnPositiveMultiples fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem uniform_basis_bound_of_pow (h : HasBoundedRepresentative β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : HasBoundedRepresentative β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.CramerKernelSpan.mono (W.CramerKernelSpan.pow (a j) k) l⟩
theorem uniform_basis_bound_of_scaled (h : HasBoundedRepresentative β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : HasBoundedRepresentative β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.CramerKernelSpan.mono (a i) l⟩
end
theorem hSegment {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : Vec2 a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖reindexRat Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (realMatrix Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖reindexRat Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (reindexRat Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem rationalAction_one {a : ℕ} (y : Vec2 a ℝ) : reindexRat 1 y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem hDist7 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : SquareMatrix n ℝ →ₗ[ℝ] V) {A : SquareMatrix n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : Datum2} {l l' : SquareMatrix D.n ℚ} {y z : Vec2 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : IntGL D.n}
  {t : SquareMatrix D.n ℚ} {B B' : ℕ}
theorem fixedLocus_one : IsTrivialOn D (realSquareMatrix 1) = D.X := Set.ext fun y => and_iff_left (rationalAction_one y)
theorem isAut_unipotent_real (h : γ ∈ D.level2 3) : IsAut2 D.L D.y₀ γ := (((canonical_heights_holds3 D 3).1 γ).1 h).1
theorem equivariant_of_mem_congruence (h : γ ∈ D.level2 3) : D.EquivariantBasisChanges D (queryKey γ) := (canonical_heights_holds3 D 3).2 γ (isAut_unipotent_real h)
theorem rationalAction_eq_action (γ : IntGL D.n) (y : Vec2 D.n ℝ) : reindexRat (queryKey γ) y = act2 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem toRat_mul_inv (γ : IntGL D.n) : queryKey γ * queryKey γ⁻¹ = 1 ∧ queryKey γ⁻¹ * queryKey γ = 1 := cast_integral_matrix_inv_products γ
theorem rationalAction_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : Vec2 c ℝ) : reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec y _ _).symm
theorem action_mem_fixedLocus (h : γ ∈ D.level2 3) (m : y ∈ IsTrivialOn D (realSquareMatrix l)) : act2 γ y ∈ IsTrivialOn D (realSquareMatrix (queryKey γ * l * queryKey γ⁻¹)) := ⟨arithmeticAction_mem_of_terms (isAut_unipotent_real h) m.1, by
  change reindexRat _ _ = _
  rw [← rationalAction_eq_action, ← rationalAction_mul, mul_assoc, (toRat_mul_inv γ).2, mul_one, rationalAction_mul, show reindexRat l y = y from m.2]⟩
theorem subFamily_action (h : γ ∈ D.level2 3) (m : SubFamily D B y) : SubFamily D B (act2 γ y) := by
  simpa only [one_pow, mul_one, rationalAction_eq_action] using subFamily_transport (equivariant_of_mem_congruence h) (denomBound_intCast _) ((congrArg (hasBoundedDenominator 1) (inv_eq_right_inv (toRat_mul_inv γ).1)).mpr (denomBound_intCast γ⁻¹.1)) m
theorem conj3 (gp : QuadraticFieldExtensionBound) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (s : isIrreducibleDatum D) (h : γ ∈ D.level2 3) (m : HasCompatibleGaloisLift D B t l) : HasCompatibleGaloisLift D B t (queryKey γ * l * queryKey γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((canonical_heights_holds3 D 3).1 γ).1 h).2
  have := inner_frame_apply_eq_matrix_sum D _ 1 s (equivariant_of_mem_congruence h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [queryKey, Matrix.one_apply, this])
  exact ⟨queryKey γ * α, ⟨basisChange_mul (equivariant_of_mem_congruence h) a1, (congrArg (· ∈ FrameworkConditions D) (ratMatrixToReal_mul (queryKey γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ denomBound_mul (denomBound_intCast _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (queryKey γ⁻¹), (toRat_mul_inv γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem mono25 (m : HasCompatibleGaloisLift D B t l) (h : B ≤ B') : HasCompatibleGaloisLift D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, denomBound_mono a.1.2.2 h⟩, a.2⟩
theorem isModular_iff {Γ k f} : coefficientSpace D Γ 1 k f ↔ f ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y := by
  simp only [coefficientSpace, SubdataAndModularForms.AsympMonotone, fixedLocus_one, mul_one, one_mul, forall_const]; rfl
theorem mono43 {g r τ q} (h : ApproximableFamily (g := g) D l r τ B q) (a : B ≤ B') : ApproximableFamily D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, denomBound_mono h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.lieCenter.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.trace_height_bound y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (domainPairMatrix_nonneg m.1 v))⟩
theorem mono42 (h : AdmissibleExtension H D φ B B) (a : B ≤ B') : AdmissibleExtension H D φ B' B' :=
  ⟨denomBound_mono h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem mul_pow2 {f g : Vec2 D.n ℝ → ℂ} (a : D.IsHolomorphicAtIdentity f) (b : D.IsHolomorphicAtIdentity g) (k : ℕ) : D.IsHolomorphicAtIdentity fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem bounded_subspace_datum (s : isIrreducibleDatum D) : FixedLocusEmbedding D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [ad_zero]⟩, by simp [rationalAction_one, fixedLocus_one],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem exists_inverse3 (s : FixedLocusEmbedding D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, reindexRat ψ (reindexRat φ y + z) + -reindexRat ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.killingMatrix2
  refine ⟨q⁻¹ • ((killingMatrix2 H.L ℚ)⁻¹ * (φᵀ * killingMatrix2 D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((rationalAction_mul _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (killing_det_ne_zero H.mem).isUnit, rationalAction_one]
theorem hundred_le_lam (s : isIrreducibleDatum D) (b : HasNonscalarAdjointCommutant D) (u : FixedLocusEmbedding D l H φ z) : HasNonscalarAdjointCommutant H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.lieCenter.1 ω m
  obtain ⟨ψ, i⟩ := exists_inverse3 u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [reindexRat] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem cellsFromWires (a : D.EquivariantBasisChanges D l) (b : l * l = 1) (e : IsTrivialOn D (realSquareMatrix l) ⊆ IsTrivialOn D (realSquareMatrix l')) (m : y ∈ IsTrivialOn D (realSquareMatrix l)) :
    realMatrix l' * (ad D.L ℝ y * (1 + realMatrix l)) = ad D.L ℝ y * (1 + realMatrix l) ∧ realMatrix l * realMatrix l = 1 ∧ (realMatrix l)ᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * realMatrix l ∧
      Commute (realMatrix l) (ad D.L ℝ y) := by
  have q : realMatrix l * realMatrix l = 1 := (ratMatrixToReal_mul l l).symm.trans ((congrArg realMatrix b).trans realMatrix_one)
  have c : ∀ v, realMatrix l *ᵥ v = v → Commute (realMatrix l) (ad D.L ℝ v) := fun v h => (realMatrix_mul_ad_eq_ad_mul a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (cast_isAutomorphism a).killingMatrix2], c y m.2⟩
  have k := c ((1 + realMatrix l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + realMatrix l) *ᵥ u = v at k
  refine hDist7 (((realMatrix l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact ad_smul (L := D.L) s v ▸ (exp_ad_preserves_domain D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem target_matches (s : isIrreducibleDatum D) (a : D.EquivariantBasisChanges D l) (a' : D.EquivariantBasisChanges D l') (b : l * l = 1) (b' : l' * l' = 1) (e : IsTrivialOn D (realSquareMatrix l) ⊆ IsTrivialOn D (realSquareMatrix l'))
    (e' : IsTrivialOn D (realSquareMatrix l') ⊆ IsTrivialOn D (realSquareMatrix l)) (m : y ∈ IsTrivialOn D (realSquareMatrix l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := cellsFromWires a b e m
  obtain ⟨p', -, k', c'⟩ := cellsFromWires a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (ad_skew_killing (L := D.L) (R := ℝ) x)
  have t : realMatrix l * (realMatrix l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * killingMatrix2 D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (killingMatrix2 D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * realMatrix l' = realMatrix l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, realMatrix l' *ᵥ x = realMatrix l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.fourPermutations D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (realMatrix l * realMatrix l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((cast_isAutomorphism a').mul (cast_isAutomorphism a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (realMatrix l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (realMatrix l) (realMatrix l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show realMatrix l' *ᵥ y = y from (e m).2, show realMatrix l *ᵥ y = y from m.2]
  let U : RationalSubspace D.n :=
    { carrier := {w | ∀ x ∈ D.X, countable_algebraicClosure_rat w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [countable_algebraicClosure_rat, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show countable_algebraicClosure_rat (v + w) = countable_algebraicClosure_rat v + countable_algebraicClosure_rat w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [ratCast_smul, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun i => ?_))).elim
  · rw [← ad_cast_mulVec_cast, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact hDist7 (dotProductBilin ℝ ℝ (countable_algebraicClosure_rat w) ∘ₗ (killingMatrix2 D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (ad_smul (L := D.L) r (countable_algebraicClosure_rat v) ▸ (exp_ad_preserves_domain D (r • countable_algebraicClosure_rat v)).2 x o)
  · rw [show countable_algebraicClosure_rat (l *ᵥ v - l' *ᵥ v) = countable_algebraicClosure_rat (l *ᵥ v) - countable_algebraicClosure_rat (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← realMatrix_mulVec_cast, ← realMatrix_mulVec_cast, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (realMatrix l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [countable_algebraicClosure_rat, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ base_point_mem_domain
theorem conj_action_eq2 (h : queryKey γ * l = l * queryKey γ) : queryKey γ * l * queryKey γ⁻¹ = l := by rw [h, mul_assoc, (toRat_mul_inv γ).1, mul_one]
theorem stabilizer_proj_eq_of_cond_indep (s : isIrreducibleDatum D) (a : D.EquivariantBasisChanges D l) (b : l * l = 1) (h : γ ∈ D.level2 3) (e : act2 γ '' IsTrivialOn D (realSquareMatrix l) = IsTrivialOn D (realSquareMatrix l)) (m : y ∈ IsTrivialOn D (realSquareMatrix l)) :
    queryKey γ * l = l * queryKey γ := by
  have c : ∀ A, queryKey γ⁻¹ * (queryKey γ * A) = A := fun A => by rw [← mul_assoc, (toRat_mul_inv γ).2, one_mul]
  have := target_matches s a (basisChange_mul (basisChange_mul (equivariant_of_mem_congruence h) a) (equivariant_of_mem_congruence (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (toRat_mul_inv γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => action_mem_fixedLocus h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (toRat_mul_inv γ).2, mul_one] using action_mem_fixedLocus (inv_mem h) o, by
          rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, mul_inv_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply]⟩) m
  rw [← mul_one (_ * l), ← (toRat_mul_inv γ).2, ← mul_assoc, ← this]
theorem congruenceSubgroup_antitone {M N : ℕ} (d : M ∣ N) : D.level2 N ≤ D.level2 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem grading_rep {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : GradingRep D (D.level2 M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.level2 M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.level2 3 := Subgroup.ext fun γ => by
    have : sameValueAt M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((canonical_heights_holds3 D M).1 γ).1 h).2, congruenceSubgroup_antitone d h⟩, fun h => ((canonical_heights_holds3 D M).1 γ).2 ⟨isAut_unipotent_real h.2, this.2 h.1⟩⟩
  rw [GradingRep, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end PureShimura2.ModularFunctionBounds.Ab
