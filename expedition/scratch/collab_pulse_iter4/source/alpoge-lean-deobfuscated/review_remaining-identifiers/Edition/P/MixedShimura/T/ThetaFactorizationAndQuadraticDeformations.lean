/- Reading edition
Factors block theta coordinates into a lower theta function times an exponential, defines
quadratic deformations of period matrices, and computes their derivatives via logarithmic
derivatives and a derivation-compatible function subring.
-/

import P.MixedShimura.M.MinorDeterminantBoundsAndGermHeights
import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs
import P.MixedShimura.T.ThetaStatementsViaLevelThetaIdentity
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ}

def flattenMatrix (o : UpperIndex r) : Fin r → ℂ := fun j => (pairIndicator o j : ℂ)
def localLift (T : CoordinateFamily (g + r)) (o : UpperIndex r) : Fin g → ℂ := traceOrthogonalCenter T *ᵥ flattenMatrix o
def halfQuadraticForm (S : CoordinateFamily r) (o : UpperIndex r) : ℂ := flattenMatrix o ⬝ᵥ S *ᵥ flattenMatrix o / 2
def lowerBlockMinor (T : CoordinateFamily (g + r)) (o : UpperIndex r) : ℂ := halfQuadraticForm (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) o

theorem quadratic_form_append_of_symm {T : CoordinateFamily (g + r)} (h : T.IsSymm) (p : Fin g → ℂ) (q : Fin r → ℂ) :
    Fin.append p q ⬝ᵥ T *ᵥ Fin.append p q = p ⬝ᵥ tau2 T *ᵥ p + 2 * (p ⬝ᵥ traceOrthogonalCenter T *ᵥ q) +
      q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q := by
  have e : ∑ i, q i * ∑ j, T (Fin.natAdd g i) (Fin.castAdd r j) * p j =
      ∑ j, p j * ∑ i, T (Fin.castAdd r j) (Fin.natAdd g i) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h.apply (Fin.castAdd r j)]; ring
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib,
    tau2, traceOrthogonalCenter, submatrix_apply, e]
  ring
theorem dot_append_zero_eq (p b : Fin g → ℂ) (q : Fin r → ℂ) : Fin.append p q ⬝ᵥ Fin.append b 0 = p ⬝ᵥ b := by
  simp [dotProduct, Fin.sum_univ_add]
theorem term {T : CoordinateFamily (g + r)} (h : T.IsSymm) {u a b : Fin (g + r) → ℂ} {p a' b' : Fin g → ℂ} {q : Fin r → ℂ}
    (hu : u = Fin.append p q) (ha : a = Fin.append a' q) (hb : b = Fin.append b' 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (p ⬝ᵥ tau2 T *ᵥ p / 2 + p ⬝ᵥ (b' + traceOrthogonalCenter T *ᵥ q) - a' ⬝ᵥ b' / 2) *
      ex (q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q / 2) := by
  rw [hu, ha, hb, quadratic_form_append_of_symm h, dot_append_zero_eq, dot_append_zero_eq, ← GaloisActionOnDomainPoints.ex_add, dotProduct_add]
  congr 1
  ring
theorem co_eq_theta_mul_exp {T : CoordinateFamily (g + r)} (h : T.IsSymm) (o : UpperIndex r) (c : LayeredIndex g M) :
    MixedShimura2.co M T (o, c) = thetaCharAtLevel M (tau2 T) c (localLift T o) * ex (lowerBlockMinor T o) := by
  have e : ∀ j, -((o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0 : ℚ) : ℂ) = flattenMatrix o j := fun j => by
    rcases o with _ | p
    · simp [flattenMatrix, pairIndicator]
    · simp only [flattenMatrix, pairIndicator, Option.elim]
      split_ifs <;> simp
  rw [thetaCharAtLevel, thetaChar2, ← tsum_mul_right]
  refine tsum_congr fun n => term h (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, e,
      zero_add, Rat.cast_zero, Pi.zero_apply]
theorem differentiable_theta_line {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (c : LayeredIndex g M) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => thetaCharAtLevel M τ c (z + s • v) := by
  rw [IsKeyConsistent.thetaFun_eq]
  exact IsKeyConsistent.differentiable_thetaChar_line h _ z v
theorem co_none_eq_theta_constant2 {T : CoordinateFamily (g + r)} (h : T.IsSymm) (c : LayeredIndex g M) : MixedShimura2.co M T (none, c) = thetaConstantAtLevel M (tau2 T) c := by
  have : flattenMatrix (none : UpperIndex r) = 0 := funext fun _ => Rat.cast_zero
  rw [co_eq_theta_mul_exp h, lowerBlockMinor, halfQuadraticForm, localLift, this, mulVec_zero, mulVec_zero, dotProduct_zero, zero_div, GaloisActionOnDomainPoints.ex_zero, mul_one]
  simp only [thetaCharAtLevel, thetaChar2, add_zero]
  rfl

def arithmetic_action_preserves_curve (T Δ : CoordinateFamily (g + r)) (S : CoordinateFamily r) (s : ℂ) : CoordinateFamily (g + r) := T + s • Δ + s ^ 2 • idempotent_combination_mul g S
theorem deform_zero_quadratic (T Δ : CoordinateFamily (g + r)) (s : ℂ) : arithmetic_action_preserves_curve T Δ 0 s = T + s • Δ := by simp [arithmetic_action_preserves_curve, idempotent_combination_mul]
theorem deform_zero_linear_at_one (T : CoordinateFamily (g + r)) (S : CoordinateFamily r) : arithmetic_action_preserves_curve T 0 S 1 = T + idempotent_combination_mul g S := by simp [arithmetic_action_preserves_curve]
theorem deform_at_zero (T Δ : CoordinateFamily (g + r)) (S : CoordinateFamily r) : arithmetic_action_preserves_curve T Δ S 0 = T := by simp [arithmetic_action_preserves_curve]
theorem deform_mem_and_coord_eq {T Δ : CoordinateFamily (g + r)} {S : CoordinateFamily r} (hT : T ∈ siegelBlockMatrices g r) (hΔ : Δ.IsSymm) (h0 : tau2 Δ = 0) (hS : S.IsSymm) (s : ℂ) :
    arithmetic_action_preserves_curve T Δ S s ∈ siegelBlockMatrices g r ∧ ∀ o (c : LayeredIndex g M), MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c) =
      thetaCharAtLevel M (tau2 T) c (localLift T o + s • localLift Δ o) * ex (lowerBlockMinor T o + s * lowerBlockMinor Δ o + s ^ 2 * halfQuadraticForm S o) := by
  have a0 : (arithmetic_action_preserves_curve T Δ S s).IsSymm := (hT.1.add (hΔ.smul s)).add
    (((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _).smul _)
  have a1 : tau2 (arithmetic_action_preserves_curve T Δ S s) = tau2 T := by
    ext i j
    have : Δ (Fin.castAdd r i) (Fin.castAdd r j) = 0 := congrFun (congrFun h0 i) j
    simp [tau2, arithmetic_action_preserves_curve, idempotent_combination_mul, this]
  have a2 : traceOrthogonalCenter (arithmetic_action_preserves_curve T Δ S s) = traceOrthogonalCenter T + s • traceOrthogonalCenter Δ := by
    ext i j
    simp [traceOrthogonalCenter, arithmetic_action_preserves_curve, idempotent_combination_mul]
  have a3 : (arithmetic_action_preserves_curve T Δ S s).submatrix (Fin.natAdd g) (Fin.natAdd g) = T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
      s • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + s ^ 2 • S := by
    ext i j
    simp [arithmetic_action_preserves_curve, idempotent_combination_mul]
  refine ⟨⟨a0, (show tau2 _ ∈ siegelProof g from a1.symm ▸ hT.2)⟩, fun o c => ?_⟩
  rw [co_eq_theta_mul_exp a0, a1, localLift, a2, lowerBlockMinor, a3]
  simp only [localLift, lowerBlockMinor, halfQuadraticForm, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

theorem exists_symm_with_halfQuad (a : UpperIndex r → ℂ) (h : a none = 0) : ∃ S : CoordinateFamily r, S.IsSymm ∧ ∀ o, halfQuadraticForm S o = a o := by
  let b : Fin r → Fin r → ℂ := fun i j => a (some ⟨(min i j, max i j), min_le_max⟩)
  have bs : ∀ i j, b j i = b i j := fun i j => congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
  refine ⟨Matrix.of fun i j => if i = j then 2 * b i i else b i j - b i i - b j j, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e]; rfl
    · simp only [transpose_apply, of_apply, if_neg e, if_neg (Ne.symm e), bs i j]
      ring
  rintro (_ | ⟨⟨i, j⟩, hij⟩)
  · rw [h, halfQuadraticForm, show flattenMatrix (none : UpperIndex r) = 0 from funext fun _ => Rat.cast_zero, zero_dotProduct, zero_div]
  have e0 : a (some ⟨(i, j), hij⟩) = b i j :=
    congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_eq_left hij).symm (max_eq_right hij).symm))
  rw [e0, halfQuadraticForm]
  clear_value b
  by_cases e : i = j
  · subst e
    have : flattenMatrix (some ⟨(i, i), hij⟩) = Pi.single i 1 := funext fun l => by
      by_cases h : l = i <;> simp [flattenMatrix, pairIndicator, h]
    rw [this]
    simp
  · have : flattenMatrix (some ⟨(i, j), hij⟩) = Pi.single i 1 + Pi.single j 1 := funext fun l => by
      by_cases h : l = i <;> by_cases h' : l = j <;> simp_all [flattenMatrix, pairIndicator]
    rw [this]
    simp only [mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, Pi.add_apply, col_apply, of_apply, one_mul,
      if_true, if_neg e, if_neg (Ne.symm e), bs i j]
    ring

section line
variable {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {c₁ : LayeredIndex g M} (z v : Fin g → ℂ)
def thetaLineLogDeriv (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) (z v : Fin g → ℂ) : ℂ → ℂ := logDeriv fun s : ℂ => thetaCharAtLevel M τ c (z + s • v)
include h
theorem hasDerivAt_theta_ratio {s : ℂ} (h0 : thetaCharAtLevel M τ c₁ (z + s • v) ≠ 0) (e : LayeredIndex g M) :
    HasDerivAt (fun s : ℂ => thetaCharAtLevel M τ e (z + s • v) / thetaCharAtLevel M τ c₁ (z + s • v)) (thetaRatioDirectionalDeriv M τ c₁ (z + s • v) v e) s := by
  unfold thetaRatioDirectionalDeriv
  rw [IsKeyConsistent.thetaFun_eq] at h0 ⊢
  exact IsKeyConsistent.hasDerivAt_theta_ratio h v h0 e
theorem eventually_ne_zero_along_line (h0 : thetaCharAtLevel M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), thetaCharAtLevel M τ c₁ (z + s • v) ≠ 0 :=
  (differentiable_theta_line h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
theorem analyticAt_logDeriv_theta {s : ℂ} (h0 : thetaCharAtLevel M τ c₁ (z + s • v) ≠ 0) : AnalyticAt ℂ (thetaLineLogDeriv M τ c₁ z v) s :=
  ((differentiable_theta_line h c₁ z v).analyticAt s).deriv.div ((differentiable_theta_line h c₁ z v).analyticAt s) h0
theorem hasDerivAt_logDeriv_theta {s : ℂ} (h0 : thetaCharAtLevel M τ c₁ (z + s • v) ≠ 0) : HasDerivAt (thetaLineLogDeriv M τ c₁ z v) (thetaDirectionalDerivLogDeriv M τ c₁ (z + s • v) v) s := by
  refine (analyticAt_logDeriv_theta h z v h0).differentiableAt.hasDerivAt.congr_deriv (Eq.symm ?_)
  have e : (logDeriv fun t : ℂ => thetaCharAtLevel M τ c₁ (z + s • v + t • v)) = fun t => thetaLineLogDeriv M τ c₁ z v (s + t) := funext fun t => by
    simp only [add_assoc, ← add_smul]
    exact congrArg (· / _) (deriv_comp_const_add (fun s : ℂ => thetaCharAtLevel M τ c₁ (z + s • v)) s t)
  rw [thetaDirectionalDerivLogDeriv, e, deriv_comp_const_add, add_zero]
theorem ratio_inv_mul_deriv_eq_sub {s : ℂ} (h0 : thetaCharAtLevel M τ c₁ (z + s • v) ≠ 0) {e : LayeredIndex g M} (h1 : thetaCharAtLevel M τ e (z + s • v) ≠ 0) :
    (thetaCharAtLevel M τ e (z + s • v) / thetaCharAtLevel M τ c₁ (z + s • v))⁻¹ * thetaRatioDirectionalDeriv M τ c₁ (z + s • v) v e = thetaLineLogDeriv M τ e z v s - thetaLineLogDeriv M τ c₁ z v s := by
  rw [← (hasDerivAt_theta_ratio h z v h0 e).deriv, ← div_eq_inv_mul]
  exact logDeriv_div s h1 h0 (differentiable_theta_line h e z v s) (differentiable_theta_line h c₁ z v s)
theorem hasDerivAt_theta_mul_exp {s : ℂ} (h0 : thetaCharAtLevel M τ c₁ (z + s • v) ≠ 0) (a b c : ℂ) :
    HasDerivAt (fun s : ℂ => thetaCharAtLevel M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c))
      (thetaCharAtLevel M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c) * (thetaLineLogDeriv M τ c₁ z v s + 2 * Real.pi * I * (b + 2 * s * c))) s := by
  have a1 : HasDerivAt (fun s : ℂ => a + s * b + s ^ 2 * c) (b + 2 * s * c) s :=
    ((((hasDerivAt_id s).mul_const b).const_add a).add ((hasDerivAt_pow 2 s).mul_const c)).congr_deriv (by simp)
  refine ((differentiable_theta_line h c₁ z v s).hasDerivAt.mul (a1.const_mul (2 * Real.pi * I)).cexp).congr_deriv ?_
  rw [thetaLineLogDeriv, logDeriv_apply, ex]
  field_simp
end line

theorem hasDerivAt_prod_zpow {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (e : ι → ℤ) (L : ι → ℂ) {s : ℂ} (h0 : ∀ i, f i s ≠ 0)
    (h : ∀ i, HasDerivAt (f i) (f i s * L i) s) :
    HasDerivAt (fun s => ∏ i ∈ t, f i s ^ e i) ((∏ i ∈ t, f i s ^ e i) * ∑ i ∈ t, e i * L i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (((hasDerivAt_zpow (e a) (f a s) (.inl (h0 a))).comp s (h a)).mul ih).congr_deriv ?_
    rw [zpow_sub_one₀ (h0 a), Function.comp_apply]
    have := h0 a
    field_simp

section tr
variable {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
abbrev germRingHom2 (𝒰 : Ultrafilter ℕ) : (ℕ → ℂ) →+* Germ (𝒰 : Filter ℕ) ℂ := Germ.coeRingHom _
def derivationLiftSubring (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) : Subring (ℂ → ℕ → ℂ) where
  carrier := {φ | ∃ d : ℕ → ℂ, δ (germRingHom2 𝒰 (φ 0)) = germRingHom2 𝒰 d ∧ ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0}
  mul_mem' := fun {φ ψ} ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * ψ 0 + φ 0 * d', by
    rw [Pi.mul_apply, map_mul, δ.leibniz, a, a', map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]; ring,
    (b.and b').mono fun _ h => h.1.mul h.2⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d + d', by rw [Pi.add_apply, map_add, map_add, a, a', map_add],
    (b.and b').mono fun _ h => h.1.add h.2⟩
  neg_mem' := fun ⟨d, a, b⟩ => ⟨-d, by rw [Pi.neg_apply, map_neg, map_neg, a, map_neg], b.mono fun _ h => h.neg⟩
  one_mem' := ⟨0, by rw [Pi.one_apply, map_one, δ.map_one_eq_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
  zero_mem' := ⟨0, by rw [Pi.zero_apply, map_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
variable {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)}
theorem const_mem_liftRing {a : ℕ → ℂ} (h : δ (germRingHom2 𝒰 a) = 0) : (fun _ => a) ∈ derivationLiftSubring δ :=
  ⟨0, h.trans (map_zero _).symm, .of_forall fun _ => hasDerivAt_const _ _⟩
theorem aeval_mem_liftRing {ι : Type} {x : ι → ℂ → ℕ → ℂ} (h : ∀ i, x i ∈ derivationLiftSubring δ) (P : MvPolynomial ι ℚ) :
    (fun s m => aeval (fun i => x i s m) P) ∈ derivationLiftSubring δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact const_mem_liftRing ((congrArg δ ((germRingHom2 𝒰).map_rat_algebraMap a)).trans
      (δ.map_algebraMap ⟨algebraMap ℚ _ a, by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a⟩))
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem derivation_eq_of_mem_liftRing {φ : ℂ → ℕ → ℂ} (h : φ ∈ derivationLiftSubring δ) {d : ℕ → ℂ} (hd : ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0) :
    δ (germRingHom2 𝒰 (φ 0)) = germRingHom2 𝒰 d :=
  let ⟨_, a, b⟩ := h
  a.trans (Germ.coe_eq.2 ((b.and hd).mono fun _ h => h.1.unique h.2))
theorem germ_map_aeval {ι : Type} (x : ι → ℕ → ℂ) (P : MvPolynomial ι ℚ) :
    germRingHom2 𝒰 (fun m => aeval (fun i => x i m) P) = aeval (fun i => germRingHom2 𝒰 (x i)) P := by
  rw [← map_aeval_rat2]
  exact congrArg _ (funext fun m => (map_aeval_rat2 (Pi.evalRingHom (fun _ => ℂ) m) x P).symm)
end tr

def hNormSmul {X : Type} (c₀ : UpperIndex r → LayeredIndex g M) (e : X → UpperIndex r → ℤ) (T : CoordinateFamily (g + r)) : PreservesUpper g r M ⊕ X → ℂ :=
  Sum.elim (fun p => MixedShimura2.co M T p / MixedShimura2.co M T (p.1, c₀ p.1)) fun χ => ∏ o, MixedShimura2.co M T (o, c₀ o) ^ e χ o
def IsBalancedRelation (𝔲 : Sub r) (e : UpperIndex r → ℤ) : Prop := ∑ o, e o = 0 ∧ ∀ S ∈ 𝔲, ∑ o, (e o : ℚ) * o.elim 0 (pairIndicatorQuadraticValue S) = 0
def PolynomialRelationsAndFlowInvariance : Prop := ∀ g r M (𝔲 : Sub r) (D : AsympMonotone g r M 𝔲) (E : ComplexSubfield) V (c₀ : UpperIndex r → LayeredIndex g M),
  F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ E) V → ∃ (e : Fin D.n → UpperIndex r → ℤ)
    (𝒢 : Set (MvPolynomial (PreservesUpper g r M ⊕ Fin D.n) E.toSubfield)), (∀ i, IsBalancedRelation 𝔲 (e i)) ∧ ∀ T ∈ V,
    (∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) → (∀ f ∈ 𝒢, aeval (hNormSmul c₀ e T) f = 0) ∧ ∀ (Δ : CoordinateFamily (g + r)) (S : CoordinateFamily r), Δ.IsSymm →
      tau2 Δ = 0 → S.IsSymm → analyticCurvesStayInSpecial 𝔲 V T → (∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s)) f = 0) →
      ∀ (X : Type) (e' : X → UpperIndex r → ℤ), (∀ χ, IsBalancedRelation 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), hNormSmul c₀ e' (arithmetic_action_preserves_curve T Δ S s) j = hNormSmul c₀ e' T j
def ExistsSeparatingRelations : Prop := ∀ r (𝔲 : Sub r) (s : Finset (weights5 r)), Function.Bijective (fun (S : 𝔲) (m : s) => pairIndicatorQuadraticValue S.1 m.1) →
  ∃ e : weights5 r → UpperIndex r → ℤ, ∀ μ, IsBalancedRelation 𝔲 (e μ) ∧ (μ ∉ s → e μ (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e μ (some μ') = 0

end MixedShimura2.Special2.ResidueBox
