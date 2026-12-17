/- Reading edition
Sets up fraction-field descent data for automorphic forms, with weighted lifts through a
Wronskian-type determinant, cocycle identities, homogeneity transfer and existence of
weighted structures from cofinite data.
-/

import P.PureShimura.A.AutomorphicFunctionFrameworkInterfaces
import P.PureShimura.H.HomogeneousPolysAndTaylorExpansions

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.FrobeniusNorm.W
open MvPolynomial Set Function Matrix PureShimura2.DerivationTools PureShimura2.MatrixGroup
variable {a : gramBoundConstant} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed AlgNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem eq_zero_of_ev_eq_zero (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem exists_point5 (a : gramBoundConstant) : Nonempty a.Y := by_contra fun n => one_ne_zero (eq_zero_of_ev_eq_zero (f := 1) fun y => (n ⟨y⟩).elim)
theorem homogeneousCoefficients_mul (u : a.HasAutomorphyWeight A w f) (v : a.HasAutomorphyWeight A w' g) : a.HasAutomorphyWeight A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem homogeneousCoefficients_pow (u : a.HasAutomorphyWeight A w f) (n : ℕ) : a.HasAutomorphyWeight A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem homogeneousCoefficients_of_le (u : a.HasAutomorphyWeight A w f) (l : B ≤ A) : a.HasAutomorphyWeight B w f := fun γ m => u γ (l m)
theorem automorphic_aeval_homogeneous [Finite κ] (u : ∀ i, a.HasAutomorphyWeight A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.HasAutomorphyWeight A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← aeval_mul_const_of_homogeneous p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem automorphic_of_expansion (b : a.ExpansionTermIndex A w θ) (i : κ) : a.HasAutomorphyWeight A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def IsWeightedRatio (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.HasAutomorphyWeight A w g ∧ g ≠ 0) ∧ a.HasAutomorphyWeight A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ AlgNumbers
theorem IsWeightedRatio.mul (u : IsWeightedRatio A w f g) (v : IsWeightedRatio B w' f' g') : IsWeightedRatio (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, homogeneousCoefficients_mul (homogeneousCoefficients_of_le u.1.2.1 inf_le_left) (homogeneousCoefficients_of_le v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    homogeneousCoefficients_mul (homogeneousCoefficients_of_le u.2.1 inf_le_left) (homogeneousCoefficients_of_le v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem descent_self (u : A ∈ a.Op ∧ a.HasAutomorphyWeight A w g ∧ g ≠ 0) : IsWeightedRatio A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem IsWeightedRatio.add (u : IsWeightedRatio A w f g) (v : IsWeightedRatio A w f' g) : IsWeightedRatio A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure HasLocalProductExpansion (a : gramBoundConstant) where
  M : Type
  [fieldM : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [complexAdjoint : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [instField8 : Field F]
  [algF : Algebra AlgNumbers F]
  [algFM : Algebra F M]
  [t2 : IsScalarTower AlgNumbers F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, IsWeightedRatio A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  shiftDerivation : ∀ p, IsDerivationAlong2 (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  hRhoComm : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] HasLocalProductExpansion.fieldM HasLocalProductExpansion.aH HasLocalProductExpansion.fr HasLocalProductExpansion.complexAdjoint HasLocalProductExpansion.t1 HasLocalProductExpansion.instField8 HasLocalProductExpansion.algF HasLocalProductExpansion.algFM HasLocalProductExpansion.t2
theorem nonempty_localProductExpansion (o : A ∈ a.Op) : Nonempty (HasLocalProductExpansion a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => IsDerivationAlong2.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => exists_derivation_extension8 n (ψ p) fun f => (e p f).1
  let F : Subalgebra AlgNumbers M :=
    { carrier := {x | ∃ A w f g, IsWeightedRatio A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (descent_self v.1)).add ((descent_self u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace HasLocalProductExpansion
variable (S : HasLocalProductExpansion a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem discriminant_ne_zero_of_adjoint (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap AlgNumbers S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.HasAutomorphyWeight A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, IsWeightedRatio A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((descent_self u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (descent_self u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (descent_self v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem iota_smul2 (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem psi_smul (c : AlgNumbers) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom AlgNumbers S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem blockProjectionMatrix (Λ : ℂ →ₗ[AlgNumbers] AlgNumbers) : ∃ L : S.M →ₗ[S.F] S.F, IsCompatibleFunctional Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.iota_smul2, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v hWitness using fun i (b : i ∈ s) => show ∃ v : AlgNumbers, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, hWitness i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.discriminant_ne_zero_of_adjoint u.2.2)).1 ?_)
  simp only [map_sum, psi_smul, ← r, this, map_zero, zero_mul]) Λ
theorem map_aeval10 (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem dependsOn (c : a.IsAdmissibleWeight3 k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent AlgNumbers x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := exists_functional_aeval_ne_zero (k := AlgNumbers) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.blockProjectionMatrix Λ
  refine dehomogenize_ne_zero7 (isHomogeneous_coeffFunctional Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.apply_aeval_eq_aeval_coeffFunctional, (mul_eq_zero_iff_right (pow_ne_zero j (S.discriminant_ne_zero_of_adjoint u.2.2))).1 ((aeval_mul_const_of_homogeneous p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.map_aeval10 _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def logDeriv2 (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem exists_finiteCoords (c : a.IsAdmissibleWeight3 k) {t : Fin a.n → S.F} (h : S.logDeriv2 (fun b => S.ψ (t b)) ≠ 0) : ∃ D, FiniteCoords AlgNumbers t D := by
  have i : AlgebraicIndependent AlgNumbers t := .of_comp (IsScalarTower.toAlgHom AlgNumbers S.F S.M) (algebraicIndependent_of_derivations2
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.shiftDerivation _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.shiftDerivation _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.shiftDerivation p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => IsDerivationAlong2.hom (i := (aeval (R := AlgNumbers) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => exists_derivation_extension8 (i := (aeval (R := AlgNumbers) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.dependsOn c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem wronskian_action (γ : a.G) (t : Fin a.n → S.M) : S.logDeriv2 (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.logDeriv2 t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [logDeriv2, logDeriv2, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (IsDerivationAlong2.curve_valuation_ratio_cases (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.shiftDerivation _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.shiftDerivation _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.hRhoComm, (S.shiftDerivation _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem wronskian_eq_pow_mul {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.firstJetDet f) = S.ι (f 0) ^ (a.n + 1) * S.logDeriv2 fun b => S.ψ (u b.succ) := by
  rw [logDeriv2, ← det_cons_mul_eq_pow_mul_det S.δ (fun p => (S.shiftDerivation p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.discriminant_ne_zero_of_adjoint n)).1 (h 0)), gramBoundConstant.firstJetDet, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.shiftDerivation _).2])
theorem embed2 (b : a.ExpansionTermIndex A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, automorphic_of_expansion b l, n⟩, automorphic_of_expansion b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.discriminant_ne_zero_of_adjoint n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.discriminant_ne_zero_of_adjoint n)]
end HasLocalProductExpansion

structure WeightedMaximum (a : gramBoundConstant) (k : ℕ) extends HasLocalProductExpansion a where
  cof : a.IsAdmissibleWeight3 k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : FiniteCoords AlgNumbers t D
  ω : M
  omega_spec : ω ≠ 0 ∧ ω = toHasLocalProductExpansion.logDeriv2 fun b => toHasLocalProductExpansion.ψ (t b)
  spliceComm : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  psi_equivariant : ∀ γ x, toHasLocalProductExpansion.ψ (π γ x) = ρ γ (toHasLocalProductExpansion.ψ x)
theorem exists_nonvanishing_index (b : a.ExpansionTermIndex A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.firstJetDet (θ ∘ I) ≠ 0 := (exists_point5 a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem ev_cocycle_ne_zero (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem ev_action_eq (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.hPiCompat γ f, smul_inv_smul]
theorem nonempty_weighted_data (c : a.IsAdmissibleWeight3 k) : Nonempty (WeightedMaximum a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := nonempty_localProductExpansion b.op.1
  obtain ⟨I, n, n'⟩ := exists_nonvanishing_index b
  choose u hu using S.embed2 b n
  have o := right_ne_zero_of_mul ((S.wronskian_eq_pow_mul (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.discriminant_ne_zero_of_adjoint n'))
  obtain ⟨D, co⟩ := S.exists_finiteCoords c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.wronskian_action 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.wronskian_action, map_mul S.ρ, map_mul, ← S.hRhoComm, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.wronskian_action, ← S.wronskian_action]
      rfl))⟩
  have s : ∀ γ A w f, a.HasAutomorphyWeight A w f → a.HasAutomorphyWeight (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => branchSelector S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (exists_point5 a).elim fun y => ev_cocycle_ne_zero q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (ev_cocycle_ne_zero q γ y)), ev_action_eq, ev_action_eq]
      exact v.2.2 _ (a.hInvariant10 _ y m)
    · rw [map_mul, map_mul, ← S.hRhoComm, ← S.hRhoComm, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace WeightedMaximum
variable (S : WeightedMaximum a k)
def jacobianDet (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def base_scale_input (π : S.F →+* S.F) : S.F := S.jacobianDet fun b => π (S.t b)
theorem jacobian_map_eq (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.jacobianDet (fun b => π (y b)) = S.base_scale_input π * π (S.jacobianDet y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.shiftDerivation p).1], by simp [(S.co.shiftDerivation p).2]⟩) π.injective y
theorem cocycle_eq_one_of_fix {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.base_scale_input π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem wronskian_eq_omega_mul (y : Fin a.n → S.F) : S.logDeriv2 (fun b => S.ψ (y b)) = S.ω * S.ψ (S.jacobianDet y) := S.omega_spec.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.shiftDerivation p).1.1], by simp [(S.shiftDerivation p).1.2]⟩) S.ψ.injective y
def isWeightedLift (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem isWeightedLift.mul (u : S.isWeightedLift w x f) (v : S.isWeightedLift w' x' g) : S.isWeightedLift (w + w') (x * x') (f * g) := by
  rw [isWeightedLift, map_mul, map_mul, u, v]; ring
theorem isWeightedLift.pow (u : S.isWeightedLift w x f) (n : ℕ) : S.isWeightedLift (w * n) (x ^ n) (f ^ n) := by rw [isWeightedLift, map_pow, map_pow, u]; ring
theorem isWeightedLift.sub2 (u : S.isWeightedLift w x f) (v : S.isWeightedLift w x' g) : S.isWeightedLift w (x - x') (f - g) := by rw [isWeightedLift, map_sub, map_sub, u, v, sub_mul]
theorem isWeightedLift.eq (u : S.isWeightedLift w x f) (v : S.isWeightedLift w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.omega_spec.1), S.ψ.injective.eq_iff]
theorem isWeightedLift.z (u : S.isWeightedLift w x f) : f = 0 ↔ x = 0 := u.eq (by simp [isWeightedLift])
theorem map_linear_comb (u : ∀ i, S.isWeightedLift w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.iota_smul2, u, mul_assoc]
theorem weighted_linear_comb (u : ∀ i, S.isWeightedLift w (v i) (θ i)) (s : Finset κ) (c : κ → AlgNumbers) :
    S.isWeightedLift w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap AlgNumbers ℂ (c i) • θ i) := (map_linear_comb u s _).trans (by
  simp only [map_sum, S.psi_smul]; rfl)
theorem map_aeval_homogeneous [Finite κ] (u : ∀ i, S.isWeightedLift w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.map_aeval10, pow_mul, ← aeval_mul_const_of_homogeneous p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem aeval_map_algebraic (v : κ → S.F) (Q : MvPolynomial κ AlgNumbers) : aeval (fun i => S.ψ (v i)) (map (algebraMap AlgNumbers ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom AlgNumbers S.F S.M) Q).symm
theorem isWeightedLift.certificateBoxes (u : S.isWeightedLift w x f) (γ : a.G) : S.isWeightedLift w (S.π γ x * S.base_scale_input (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.wronskian_action γ fun b => S.ψ (S.t b)
  simp only [← S.psi_equivariant, S.wronskian_eq_omega_mul fun b => S.π γ (S.t b), ← S.omega_spec.2] at this
  rw [isWeightedLift, map_mul, map_pow, ← S.hRhoComm, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.psi_equivariant, base_scale_input]
  ring
theorem linear_relation_transfer (u : ∀ i, S.isWeightedLift w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[AlgNumbers] AlgNumbers) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.blockProjectionMatrix Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.omega_spec.1)).1
    ((map_linear_comb u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem standardProductBasis [Finite κ] (b : a.ExpansionTermIndex A w θ) : ∃ v : κ → S.F, (∀ i, S.isWeightedLift w (v i) (θ i)) ∧ ∃ E : Finset AlgNumbers, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap AlgNumbers _ c) = algebraMap AlgNumbers _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.base_scale_input π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := exists_nonvanishing_index b
  choose u hu using S.embed2 b n
  obtain ⟨Q, q, e⟩ := b.exists_homogeneous_form I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.wronskian_eq_pow_mul (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.map_aeval10, ← _root_.funext hu, aeval_mul_const_of_homogeneous (q.map _), aeval_map_algebraic, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.discriminant_ne_zero_of_adjoint n')))
  rw [e1, S.wronskian_eq_omega_mul, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.discriminant_ne_zero_of_adjoint n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.jacobianDet (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [isWeightedLift, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.base_scale_input π), ← S.jacobian_map_eq, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem nu2 : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.isWeightedLift k x h ∧ a.HasAutomorphyWeight Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.standardProductBasis b
  obtain ⟨I, n, -⟩ := exists_nonvanishing_index b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, homogeneousCoefficients_pow (automorphic_of_expansion b _) _⟩
theorem composeLeft (o : A ∈ a.Op) (m : a.HasAutomorphyWeight A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.isWeightedLift (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.nu2
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.standardProductBasis b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := homogeneousCoefficients_of_le m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ homogeneousCoefficients_pow m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert homogeneousCoefficients_mul m (homogeneousCoefficients_pow (homogeneousCoefficients_of_le m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have omega_spec := S.omega_spec.1
  have := evalRight S.blockProjectionMatrix (G := {x | ∃ h, S.isWeightedLift (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (map_aeval_homogeneous u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ omega_spec) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) omega_spec) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, map_aeval_homogeneous u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ omega_spec), q.apply_aeval_eq_aeval_coeffFunctional] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← aeval_map_algebraic, ← map_aeval_homogeneous u ((isHomogeneous_coeffFunctional Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [map_linear_comb q, ← div_eq_iff (pow_ne_zero _ omega_spec), ← z]
  simp only [q', Algebra.smul_def]
theorem exists_invariant_basis_decomposition (o : A ∈ a.Op) (m : a.HasAutomorphyWeight A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.isWeightedLift (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.base_scale_input (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.composeLeft o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (smul_sum_mem_span_functionals (k := AlgNumbers) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨weighted_linear_comb q Finset.univ fun l => Λ i (c l), fun γ u => (((weighted_linear_comb q _ _).certificateBoxes γ).eq
    (weighted_linear_comb q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).certificateBoxes γ).sub2 (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (weighted_linear_comb r _ _).z.2
    (linear_relation_transfer r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem exists_weighted_denominator (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.isWeightedLift (k * j) b h) ∧ ∃ h, S.isWeightedLift (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.nu2.1
  obtain ⟨l, c, y, h, q, z⟩ := S.composeLeft u.1.1 (j := w) (mul_comm w _ ▸ homogeneousCoefficients_pow u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.composeLeft u.1.1 (j := w) (f := f * g ^ k) (by
    convert homogeneousCoefficients_mul u.2.1 (homogeneousCoefficients_pow u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := exists_functional_sum_ne_zero (k := AlgNumbers) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.blockProjectionMatrix Λ
  refine ⟨w, _, mt (weighted_linear_comb q _ _).z.2 n, ⟨_, weighted_linear_comb q _ _⟩, _, (congrArg (S.isWeightedLift _ · _) ?_).mp (weighted_linear_comb q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.omega_spec.1) ?_)
  rw [mul_assoc, ← map_linear_comb q, ← map_linear_comb q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end WeightedMaximum

end PureShimura2.FrobeniusNorm.W
