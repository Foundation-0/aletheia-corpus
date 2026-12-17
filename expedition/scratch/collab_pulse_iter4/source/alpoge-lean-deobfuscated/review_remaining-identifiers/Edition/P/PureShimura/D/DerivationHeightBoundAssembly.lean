/- Reading edition
Combines degree and coefficient bounds for integer polynomials, monomial bounds, and
integrality of monomial quotients to bound the projective height of algebraic points by an
Ackermann-type constant times discriminant plus degree.
-/

import P.PureShimura.U.UltraproductAuxiliaryHeightSmallness
import P.SpecialPoints.A.AlgebraicFramesAndSpecializationLifts
import P.SpecialPoints.N.NonarchimedeanRationalRepresentations
import P.SpecialPoints.D.DiscriminantLiftingCriterionStatement

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Z.IsNoetherNormal
open Matrix MvPolynomial Function Filter Topology
open Siegel2.F (AlgNumbers definingIdealOver)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma exists_derivations_localProductExpansion {κ : Type} [Finite κ] (e : κ → K) (I : Fin s → κ) (h : AlgebraicIndependent ℚ (e ∘ I)) :
    ∃ δ : Fin s → Derivation ℚ K K, HasLocalProductExpansion δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) := by
  classical
  choose δ hδ using fun a => MixedShimura2.K.exists_derivation_of_algebraic_independent ℚ K _ _ h ((1 : Matrix (Fin s) (Fin s) K) a)
  exact ⟨δ, (Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
lemma CoordinateFamily.degree_le_of_bounded_shear {F : Type} [Field F] [CharZero F] {y : L → F} (h : CoordinateFamily y) (a b c : L) (k e m : ℕ) :
    ev y (a.1 ^ k * b.1 ^ e * c.1 ^ m) = y a ^ k * y b ^ e * y c ^ m := by
  have := h.right_base_of_compatible_forms (X a ^ k * X b ^ e * X c ^ m)
  rwa [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, aeval_X,
    aeval_X, aeval_X] at this
variable [Fintype L] {ι : Type} [Fintype ι] (j : K →+* ℂ)
lemma exists_rep_of_unit_power_monomial (p1 : Siegel2.F.hMulBound6) (hZero5 : TameAnalyticIsRational) (ib : BoundedQuotientIntegralOver) (S : HasLocalProductExpansion δ L₀ w) (hL : BoxOutputIndex δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (hStepAux5 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ definingIdealOver AlgNumbers fun a : L => j a, ∃ y ∈ combinedVector fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ combinedVector fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ combinedVector (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (lowerUnit y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ lowerUnit y (x₁ a) ≤ B) →
        ‖f y‖ * lowerUnit y (u c) ^ k * lowerUnit y (coeffwiseDerivative3 δ x₁) ^ e ≤ C * B ^ e' * lowerUnit y (coeffwiseDerivative3 δ x) ^ a) :
    ∃ A ∉ definingIdealOver AlgNumbers fun a : L => j a, ∃ b ∉ definingIdealOver AlgNumbers fun a : L => j a,
      (∀ y ∈ combinedVector fun a : L => j a, eval y b ≠ 0 → ‖eval y A / eval y b‖ ≤ C * (1 + ‖y‖) ^ (e' + a)) ∧
      ∀ (R : Set L) (x x₁ : Fin s → L) c (p q : L), withinBounds δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) → p.1 = coeffwiseDerivative3 δ (x₁ ·) →
        q.1 = (coeffwiseDerivative3 δ (x ·))⁻¹ → ∃ Q, PureShimuraBounds2.Z.MonicRelationForRatio (fun a : L => j a) (A * (X (u c) ^ k * X p ^ e * X q ^ a)) b R Q := by
  classical
  have pr := (p1 L AlgNumbers fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ BoxOutputIndex δ L₀ (n + 1), q ∈ generatedSubalgebra L := fun q c => mem_ratAdjoin_of_mem (hL c)
  have le : ∀ y ∈ combinedVector fun a : L => j a, ∀ q ∈ L, lowerUnit y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((wittFamily_of_mem_frameVariable j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  have hNormGrowth : ∀ y ∈ combinedVector fun a : L => j a, eval y g ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ (e' + a) := fun y hy g1 => by
    obtain ⟨x, t, rowSchedule⟩ := (H y hy g1).2
    have V := (wittFamily_of_mem_frameVariable j hy).eigenvalue_integral_of_conj (NormedField.toAbsoluteValue ℂ)
    have := rowSchedule c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.one2, show lowerUnit y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.derivCoeffs_mem_succ fun a => (t.1 a).1))) a)
      (by positivity))
  obtain ⟨A, b, hASpec, hb⟩ := hZero5 L _ g f (e' + a) C pr (not_mem_definingIdeal self_mem_frameVariety hStepAux5) fun y hy g1 => ⟨hNormGrowth y hy g1, (H y hy g1).1⟩
  refine ⟨A, ?_, b, hASpec, fun y hy b1 => (hb y hy b1).2 ▸ hNormGrowth y hy (hb y hy b1).1, fun R x' x₁ c p q o hp hq =>
    ib L _ _ b R pr hASpec fun B => ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy b1 hB => ?_⟩⟩
  · obtain ⟨y, hy, b1, f1⟩ := nz b hASpec
    exact not_mem_definingIdeal hy fun c => f1 (by rw [(hb y hy b1).2, c, zero_div])
  obtain ⟨x, hXMem, rowSchedule⟩ := (H y hy (hb y hy b1).1).2
  have pt := wittFamily_of_mem_frameVariable j hy
  have V := pt.eigenvalue_integral_of_conj (NormedField.toAbsoluteValue ℂ)
  have hB' : ∀ q ∈ Subtype.val '' R, lowerUnit y q ≤ max 1 B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg norm (pt.val q)).trans_le ((hB q hq).trans (le_max_right _ _))
  obtain ⟨f1, f2⟩ := S.wronskian_flip_inverse V r1 (fun a => x a ∉ Subtype.val '' R) fun a => (hXMem.1 a).1
  have hAuxBound := hB' _ (o.hMax2 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, o.sg _ (hXMem.1 a).1 c]⟩)
  rw [div_eq_mul_inv, show lowerUnit y _ = _ from V.mul _ (r1 _ (S.derivCoeffs_mem_succ f1)) _ (r1 _ (S.inv' _ _ (S.derivCoeffs_mem_succ fun a => (o.m a).1)))] at hAuxBound
  have hMulBound := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
    (fun a _ => by split_ifs <;> positivity) fun a _ => by
      split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (hXMem.1 a).2]))) (V.nn _)).trans hAuxBound
  rw [map_mul, mul_div_right_comm, ← (hb y hy b1).2]
  simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← mul_assoc]
  rw [← pt.val p, ← pt.val q, ← pt.val (u c), hp, hq]
  refine (mul_le_mul_of_nonneg_right (rowSchedule c _ _ (le_max_left 1 B) fun a => ⟨(o.m a).2.1, hB' _ (o.m a).2.2⟩)
    (pow_nonneg (norm_nonneg _) a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (norm_nonneg _)) hMulBound a) (by positivity)
end PureShimura2.Z.IsNoetherNormal

namespace PureShimuraBounds2.Z.FrameHeightCriterion
open PureShimura2 PureShimura2.Z PureShimura2.H MvPolynomial
open Siegel2.F (AlgNumbers definingIdealOver)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
variable {κ σ : Type} {η : κ → ℂ} {R : ℕ}
theorem translateWitt [Finite κ] (pr : (definingIdealOver AlgNumbers η).IsPrime) {a b a' b' : MvPolynomial κ ℂ} {S Q} (n : b ∉ definingIdealOver AlgNumbers η)
    (e : a * b' - a' * b ∈ definingIdealOver AlgNumbers η) (h : MonicRelationForRatio η a b S Q) : MonicRelationForRatio η a' b' S Q := by
  refine ⟨h.1, fun y hy b1 => ?_⟩
  obtain ⟨W, N, k⟩ : ∃ (W : MvPolynomial κ ℂ) (N : ℕ), ∀ x : κ → ℂ, eval x b' ≠ 0 →
      eval x W = eval x b' ^ N * Q.eval₂ (eval fun j : S => x j) (eval x a' / eval x b') := by
    refine ⟨((Q.map (rename Subtype.val).toRingHom).scaleRoots b').eval a', (Q.map (rename Subtype.val).toRingHom).natDegree, fun x u => ?_⟩
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename (Subtype.val : S → κ)).toRingHom) (eval x) (eval x a' / eval x b') b'
    rw [mul_div_cancel₀ _ u, Polynomial.eval₂_hom, Polynomial.eval₂_map] at this
    exact this.trans (congrArg (_ * Q.eval₂ · _) (RingHom.ext fun P => eval_rename _ _ P))
  have m : b * (b' * W) ∈ definingIdealOver AlgNumbers η := by
    rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.2 fun x hx => show eval x _ = 0 from by_contra fun c => ?_
    rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have v : eval x (a * b' - a' * b) = 0 := hx _ e
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff c.1 c.2.1] at v
    exact c.2.2 (by rw [k x c.2.1, ← v, h.2 x hx c.1, mul_zero])
  have v : eval y (b' * W) = 0 := hy _ ((pr.mem_or_mem m).resolve_left n)
  rw [map_mul, k y b1] at v
  exact (mul_eq_zero.1 ((mul_eq_zero.1 v).resolve_left b1)).resolve_left (pow_ne_zero _ b1)
theorem eval_map_int_eq_aeval (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map (algebraMap ℤ ℂ) P) = aeval x P := eval_map _ _ _
theorem polynomial_bound_map_int {P : MvPolynomial σ ℤ} (h : productCoeff R P) : productCoeff R (map (algebraMap ℤ ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) h.1, fun m => by rw [coeff_map]; exact K.P.height_bound_map _ (h.2 m)⟩
theorem coe_aeval_subfield {k : ComplexSubfield} (x : σ → k) (P : MvPolynomial σ ℤ) : ((aeval x P : k) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
attribute [local irreducible] A
variable (b : ScaleAtLeast65536 R)
include b
theorem le_A_one_of_eq_three_pow_mul {m i e s t E : ℕ} (l : m + i + e ≤ R) (l' : s ≤ R) (hE : E = 3 ^ i * e) (ht : t = 2 * E * s + s + 1) :
    t * i + 1 + (2 * s * E + (m * t + E)) + (t + E + (m * t + E)) ≤ A 1 R := by
  subst ht hE
  have : K.levelPowerOperator (K.hFrame7 b) m 0 := ⟨show m ≤ R by omega⟩
  have : K.levelPowerOperator (K.hFrame7 b) i 0 := ⟨show i ≤ R by omega⟩
  have : K.levelPowerOperator (K.hFrame7 b) e 0 := ⟨show e ≤ R by omega⟩
  have : K.levelPowerOperator (K.hFrame7 b) s 0 := ⟨l'⟩
  exact K.le_ack_six_of_scale_bound b _
theorem fourfold_add_le_A_one : R + R + R + R ≤ A 1 R := K.le_ack_six_of_scale_bound b _
variable [Fintype σ]
theorem projective_chart_result_of_embedding (n : Fintype.card σ ≤ R) {p : Set σ × σ × σ × σ → Prop} [Fintype {u // p u}] : Fintype.card {u // p u} ≤ A 1 R := by
  classical
  have : K.levelPowerOperator (K.hFrame7 b) (Fintype.card σ) 0 := ⟨n⟩
  refine (Fintype.card_subtype_le p).trans ?_
  simp only [Fintype.card_prod, Fintype.card_set]
  exact K.le_ack_six_of_scale_bound b _
variable (s1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6)
include s1
theorem coeff_bound_map_of_expansion {P : MvPolynomial σ ℤ} {D B : ℕ} (h : HasPermutationExpansion P D B) (d : D ≤ R) (l : B ≤ R) : productCoeff R (map (algebraMap ℤ ℂ) P) :=
  polynomial_bound_map_int ⟨(s1 σ P D B h).1.trans d, fun m => AlgebraicHeight.of_int_cast_abs_le (K := ℤ) (c := P.coeff m)
    (by exact_mod_cast ((s1 σ P D B h).2 m).trans (Nat.cast_le.2 l)) (K.P.eq_zero_of_zsmul_eq_zero b)⟩
theorem bound_mul_three_X_pow (x y z : σ) {i j k : ℕ} (l : i + j + k ≤ R) : productCoeff R (X x ^ i * X y ^ j * X z ^ k : MvPolynomial σ ℂ) := by
  have := coeff_bound_map_of_expansion b s1 (P := X x ^ i * X y ^ j * X z ^ k) (B := 1) (fun t ρ p u => by
    have : 0 ≤ ρ := zero_le_one.trans p
    simp only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, pow_add, Nat.cast_one, one_mul]
    gcongr <;> exact u _) l (K.P.eq_zero_of_zsmul_eq_zero b)
  simpa only [map_mul, map_pow, map_X] using this
theorem bound_map_rename_pderiv (mulVec_eq_zero_of_det_ne_zero : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2) {Q : MvPolynomial κ ℤ} (h : HasPermutationExpansion Q R (2 ^ R)) (f : κ → σ) (c : κ) :
    productCoeff (A 1 R) (map (algebraMap ℤ ℂ) (rename f (pderiv c Q))) :=
  coeff_bound_map_of_expansion (linear_log_le_sq b (le_ack_iterate2 1 R)) s1 (B := 2 ^ R * 2 ^ R) (fun t ρ p u => by
    rw [aeval_rename]; push_cast; exact (mulVec_eq_zero_of_det_ne_zero _ _ _ _ c).1 h _ ρ p fun i => u _) (le_ack_iterate2 1 R) (K.le_ack_six_of_scale_bound b _)
end PureShimuraBounds2.Z.FrameHeightCriterion

namespace PureShimuraBounds2.Z.FrameHeightCriterion
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix MvPolynomial
open Siegel2.F (AlgNumbers definingIdealOver)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion Indep)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
open Height (logHeight logHeight₁)
open IsNoetherNormal (HasLocalProductExpansion BoxOutputIndex coeffwiseDerivative3 transpose_killing_mul)
attribute [local irreducible] A
theorem top (h0 : MixedShimura2.Special2.GlobalSections2) (hAux51 : discLiftingCriterion) {k : ComplexSubfield} [NumberField k] {ι : Type} [Fintype ι] {s n R t E a m : ℕ}
    {δ : Fin s → Derivation ℚ ℂ ℂ} {L L₀ : Set ℂ} [Fintype L] {I : Fin s → L} (S : HasLocalProductExpansion δ L₀ (Subtype.val ∘ I)) (hL : BoxOutputIndex δ L₀ (n + 1) ⊆ L)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) {Y : L → k} (hx : (fun q => (Y q : ℂ)) ∈ combinedVector fun a : L => RingHom.id ℂ a)
    (hI : ∀ a, I a ∈ Set.range u) {Q : L → MvPolynomial (Option (Fin s)) ℤ} (hQ : ∀ q, HasPermutationExpansion (Q q) R (2 ^ R) ∧
      aeval (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q) = 0 ∧ aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv none (Q q)) ≠ 0)
    {z : k} (z0 : z ≠ 0) (ht : t = 2 * E * s + s + 1) (b : ScaleAtLeast65536 R) (l : s + Fintype.card L + a + m ≤ R) (ind : Indep (Y ∘ I) (A 4 R))
    (H : ∀ (v : AbsoluteValue k ℝ) (τ : ℝ), 0 ≤ τ → (∀ p q, v (p + q) ≤ Real.exp τ * max (v p) (v q)) → ∀ (x x₁ : Fin s → L) c (p q : L),
      IsNoetherNormal.withinBounds δ L₀ n (Subtype.val '' {q | v (Y q) ≤ 1}) (x ·) (x₁ ·) → p.1 = coeffwiseDerivative3 δ (x₁ ·) → q.1 = (coeffwiseDerivative3 δ (x ·))⁻¹ →
        v (z * (Y (u c) ^ t * Y p ^ E * Y q ^ a)) ≤ Real.exp (m * τ)) :
    projectiveHeight (fun c => (Y (u c) : ℂ)) ≤ A 4 R * (logRootDiscriminant2 k + finrank ℚ k) := by
  classical
  have pt : IsNoetherNormal.CoordinateFamily Y := fun P hP => k.val.injective ((MixedShimura2.Special2.aeval_comp_alg_hom2 k.val Y P).symm.trans (IsNoetherNormal.wittFamily_of_mem_frameVariable (RingHom.id ℂ) hx P hP))
  have hAevalZeroTransfer : ∀ P : MvPolynomial L ℤ, aeval Subtype.val P = 0 → aeval Y P = 0 := fun P e => Subtype.ext ((coe_aeval_subfield Y P).trans (aeval_int_eq_zero_of_specialization hx P e))
  let D : Option (Fin s) → L → k := fun c q => aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv c (Q q))
  have de : ∀ c (q : L), q.1 ∈ BoxOutputIndex δ L₀ n → IsNoetherNormal.ev Y (δ c q) = -D (some c) q / D none q := fun c q h => by
    have := hAevalZeroTransfer (X ⟨_, hL (S.deriv_mem_succ h c)⟩ * rename (fun o : Option _ => o.elim q I) (pderiv none (Q q)) +
      rename (fun o : Option _ => o.elim q I) (pderiv (some c) (Q q))) (by
        have := Estimates32.chain_of_normal (d := δ c) (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q)
        have e : ∀ b, δ c ((Subtype.val ∘ I) b) = if c = b then 1 else 0 := fun b => (congrFun₂ S.dual c b).trans one_apply
        rw [(hQ q).2.1, map_zero, Fintype.sum_option] at this
        simp only [Option.elim_some, Option.elim_none, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        rw [map_add, map_mul, aeval_rename_option_elim, aeval_rename_option_elim, aeval_X, mul_comm]; exact this.symm)
    rw [map_add, map_mul, aeval_rename_option_elim, aeval_rename_option_elim, aeval_X] at this
    exact (pt.val ⟨_, hL (S.deriv_mem_succ h c)⟩).trans (eq_div_of_mul_eq (hQ q).2.2 (eq_neg_of_add_eq_zero_left this))
  let x : ∀ b, transpose_killing_mul ι (s := s) b → k := Option.rec (fun c => Y (u c)) fun b => ![b.elim z fun a => Y (I a), b.elim z fun _ => 1]
  have theta_mem_projective_cone : Y (u c₀) = 1 := by rw [← pt.val, u0]; simpa using pt.right_base_of_compatible_forms 1
  have hXNeZero : ∀ b, x b ≠ 0 := by
    rintro (_ | _ | a) c
    exacts [one_ne_zero (theta_mem_projective_cone.symm.trans (congrFun c c₀)), z0 (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := hAux51 k s R a m L _ (transpose_killing_mul ι) (Y ∘ I) Y (fun c q => -D (some c) q / D none q) Q x
    (fun b => b.elim t fun b => b.elim 1 fun _ => -(2 * E)) b l
    (fun q => ⟨(hQ q).1, (aeval_rename_option_elim Y q _).symm.trans (hAevalZeroTransfer _ ((aeval_rename_option_elim _ q _).trans (hQ q).2.1)), (hQ q).2.2, fun c =>
      (congrArg (· + _) (div_mul_cancel₀ _ (hQ q).2.2)).trans (neg_add_cancel _)⟩) ind hXNeZero fun v τ t0 hTauCond => by
      obtain ⟨y, theta_mem_projective_cone, y2, hYSpec⟩ := IsNoetherNormal.exists_small_point S hL pt u u0 v z0 (E := m * τ) (t := t) (e := E) (a := a) (r := 1) fun y y₁ c o => by
        have := H v τ t0 hTauCond y y₁ c ⟨_, hL (S.derivCoeffs_mem_succ fun a => IsNoetherNormal.mono (Nat.zero_le _) (o.m a).2.1)⟩
          ⟨_, hL (S.inv' _ _ (S.derivCoeffs_mem_succ fun a => (o.m a).1))⟩ o rfl rfl
        rw [← pt.degree_le_of_bounded_shear] at this
        rwa [pow_one]
      have e : IsNoetherNormal.ev Y (coeffwiseDerivative3 δ (y ·)) = (of fun a b => -D (some a) (y b) / D none (y b)).det :=
        (pt.det fun a b => IsNoetherNormal.mem_ratAdjoin_of_mem (hL (S.deriv_mem_succ (theta_mem_projective_cone b).1 a))).trans (congrArg det (Matrix.ext fun a b => de a _ (theta_mem_projective_cone b).1))
      have hPosLogZero : ∀ b, Real.posLog (v (Y (y b))) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (theta_mem_projective_cone b).2)
      have s1 : ∀ b, ⨆ c, v (x (some b) c) = _ := fun b => IsNoetherNormal.iSup_pair_eq_max v _ _
      refine ⟨y, e ▸ y2, ?_⟩
      simp only [e, Function.comp_apply, pt.val, Nat.cast_one, one_mul, mul_one] at hYSpec
      simp only [Fintype.sum_option, s1, hPosLogZero, Option.elim_some, Option.elim_none, max_self, map_one, mul_zero, Finset.sum_const_zero, sub_zero]
      push_cast
      rw [one_mul]
      exact hYSpec
  have a1 := Height.logHeight_nonneg (x (some none))
  have a2 : ∀ a, logHeight (x (some (some a))) ≤ logHeight (x none) := fun a => by
    obtain ⟨c, hc⟩ := hI a
    exact (congrArg (logHeight (ι := Fin 2)) (funext (Fin.forall_fin_two.2 ⟨congrArg Y hc.symm, theta_mem_projective_cone.symm⟩))).trans_le
      (Height.logHeight_comp_le ![c, c₀] fun c => Y (u c))
  have a3 : ∑ a, logHeight (x (some (some a))) ≤ s * logHeight (x none) :=
    (Finset.sum_le_card_nsmul _ _ _ fun a _ => a2 a).trans_eq (by simp)
  have hHeightSumEq : ∑ c, logHeight₁ ((Y ∘ I) c) = ∑ a, logHeight (x (some (some a))) :=
    Finset.sum_congr rfl fun a _ => Height.logHeight₁_eq_logHeight _
  rw [hHeightSumEq, ht] at key
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, ← Finset.mul_sum] at key
  push_cast at key
  refine (MixedShimura2.Special2.logHeight_complex_eq h0 (hXNeZero none)).trans_le ((div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2 ?_)
  linarith [mul_le_mul_of_nonneg_left a3 E.cast_nonneg]
end PureShimuraBounds2.Z.FrameHeightCriterion
