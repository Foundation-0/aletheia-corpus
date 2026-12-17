/- Reading edition
Builds a new field construction from the integral closure of the coordinate ring.
Derivation bases extend along algebraic extensions, degree-zero quotients form a subfield,
and volume forms, invariants and canonical actions transfer to it.
-/

import P.PureShimura.I.IntegralClosureOfFunctionRings
import P.PureShimura.M.ModelReductionAndFrobeniusLiftSpecs

set_option autoImplicit false

noncomputable section
namespace PureShimura2.Lattice3.AdmissibleData3
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

abbrev DerivationBasis (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem derivation_sum_apply8 {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem exists_derivationBasis_extension {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : DerivationBasis n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : DerivationBasis n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := DerivationTools.IsDerivationAlong2.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := DerivationTools.exists_derivation_extension8 (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    DerivationTools.IsDerivationAlong2.curve_valuation_ratio_cases (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((derivation_sum_apply8 _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (derivation_sum_apply8 _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, derivation_sum_apply8, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem det_ringEquiv_eq_mul_det {F : Type} [Field F] {n : ℕ} (D : DerivationBasis n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (derivation_sum_apply8 ..)))

theorem exists_ringEquiv_lifting_action (T : AuxiliaryBounds) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.extendedDegree j f ∧ T.extendedDegree j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.mem_const_range_iff _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.mem_const_range_iff _).2 ⟨j, _, _, homogeneous_rho p, homogeneous_rho q, by rw [e, map_div₀, ext_iota, ext_iota]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.mem_const_range_iff _).2 ⟨j, _, _, homogeneous_rho (g := g⁻¹) p, homogeneous_rho (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, ext_iota, ext_iota]; exact congrArg₂ (T.ι · / T.ι ·) (rho_rho_inv g f) (rho_rho_inv g f')))⟩

theorem isCanonicalAction_of_volume_equivariant (T : AuxiliaryBounds) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.detPowerForm t' = T.ext (T.ρ g).toRingEquiv (T.detPowerForm t₀)) : T.IsCanonicalAction := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => homogeneous_rho, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := exists_ringEquiv_lifting_action T g
  obtain ⟨c, q⟩ := det_ringEquiv_eq_mul_det T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [detPowerForm, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem mem_valuationSubring_of_isIntegral5 {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact AsympMonotone.T.mem_valuation_subring_of_integral3 (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : AuxiliaryBounds} {m : T.termModel}

theorem projective_chart_result_of_embedding (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.mem_const_range_iff _).2 ⟨1, _, _, m.hOneLeZ2 _, m.hOneLeZ2 _, rfl⟩

theorem exists_nonzero_derivation_det (m : T.termModel) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := HasEqualityFactorization.exists_point5 T
  obtain ⟨I, n, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  refine (projective_chart_result_of_embedding I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [detPowerForm, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ iota_injective] at this
  simp [this]

namespace HasEqualityFactorization
variable (h : HasEqualityFactorization m)
abbrev SampleDomain := FractionRing h.integralClosureRing
abbrev pairing2 : h.integralClosureRing →+* h.SampleDomain := algebraMap _ _
abbrev IsHomogeneousElement (j : ℕ) (f : h.integralClosureRing) : Prop := harm j (h.evalClosure · f)

theorem homogeneous_mul5 {j j' f f'} (a : h.IsHomogeneousElement j f) (b : h.IsHomogeneousElement j' f') : h.IsHomogeneousElement (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem evalClosure_algebraMap (f : T.R) (x : T.X) : h.evalClosure x (algebraMap T.R h.integralClosureRing f) = T.ev x f :=
  h.ev_algebraMap4 f x

theorem homogeneous_algebraMap2 {j f} (a : T.extendedDegree j f) : h.IsHomogeneousElement j (algebraMap T.R h.integralClosureRing f) := fun s x => by
  simpa only [evalClosure_algebraMap] using a s x

theorem algebraMap_injective_closure : Function.Injective (algebraMap T.R h.integralClosureRing) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def liftPair : Subfield h.SampleDomain where
  carrier := {a | ∃ j f g, h.IsHomogeneousElement j f ∧ h.IsHomogeneousElement j g ∧ a = h.pairing2 f / h.pairing2 g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.homogeneous_mul5 a a', h.homogeneous_mul5 b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.pairing2 g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.pairing2 g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.homogeneous_mul5 a b' s x, h.homogeneous_mul5 b a' s x, mul_add],
      h.homogeneous_mul5 b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def fractionFieldLift : T.Ω →+* h.SampleDomain := IsFractionRing.lift (g := h.pairing2.comp (algebraMap T.R h.integralClosureRing))
  ((IsFractionRing.injective h.integralClosureRing h.SampleDomain).comp h.algebraMap_injective_closure)

theorem splice_iota_eq (f : T.R) : h.fractionFieldLift (T.ι f) = h.pairing2 (algebraMap T.R h.integralClosureRing f) :=
  IsFractionRing.lift_algebraMap _ f

theorem lift_mem_liftPair (a : T.F) : h.fractionFieldLift (T.φ a) ∈ h.liftPair :=
  let ⟨j, _, _, p, q, e⟩ := (T.mem_const_range_iff _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.homogeneous_algebraMap2 p, h.homogeneous_algebraMap2 q, (congrArg h.fractionFieldLift e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.splice_iota_eq _) (h.splice_iota_eq _)))⟩

instance : Algebra T.F h.liftPair := ((h.fractionFieldLift.comp T.φ).codRestrict h.liftPair h.lift_mem_liftPair).toAlgebra

theorem isAlgebraic_liftPair : Algebra.IsAlgebraic T.F h.liftPair := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.indicatorWeight
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.SampleDomain →+* K), ∀ f, κ (h.pairing2 f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.integralClosureRing.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.fractionFieldLift.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.splice_iota_eq _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ iota_injective).2 T.hNeZeroUnit.1))))
  have k : ∀ f, h.IsHomogeneousElement j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => AsympMonotone.T.isIntegral_of_valuation fun U u => by
    have := mem_valuationSubring_of_isIntegral5 ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.mem_const_range_iff _).2 ⟨l, _, _, coeff_torusCoaction_homogeneous r l, one_mul l ▸ extended_degree_pow T.hNeZeroUnit.2 l, rfl⟩
      have : κ (h.fractionFieldLift (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, splice_iota_eq, splice_iota_eq, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.liftPair.subtype, fun _ => rfl⟩ : h.liftPair →ₐ[T.F] K) (κ.comp h.liftPair.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.pairing2 f / h.pairing2 g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem right_independent_of_basis_change : ∃ D : DerivationBasis T.n h.liftPair, ∀ a x, D a (algebraMap T.F h.liftPair x) = algebraMap T.F h.liftPair (T.d a x) :=
  have := h.isAlgebraic_liftPair
  have := T.φ.charZero
  (exists_nonzero_derivation_det m).elim (exists_derivationBasis_extension T.d)

attribute [local instance] Polynomial.algebra in
theorem group_compatibility_of_lifts (f : h.integralClosureRing) : ∃ (N : ℕ) (g : ℕ → h.integralClosureRing), (∀ j, h.IsHomogeneousElement j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, hEval⟩ := h.indicatorWeight
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.indicatorWeight : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (hEval f).2.1, Subtype.ext ((hEval f).2.2.trans (map_sum h.integralClosureRing.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem indicator2 (s : Set h.integralClosureRing) (i : LinearIndepOn AlgNumbers id s) : LinearIndepOn ℂ (fun f x => h.evalClosure x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff AlgNumbers _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.sum_linear_functional_eq_zero _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.openStabilizerSubgroups, (∀ B, A ≤ B → B ∈ h.openStabilizerSubgroups) ∧ (∀ B ∈ h.openStabilizerSubgroups, A ⊓ B ∈ h.openStabilizerSubgroups) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.openStabilizerSubgroups := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def slotDegree : AuxiliaryBounds where
  X := T.X
  R := h.integralClosureRing
  ev := h.evalClosure
  inducedMap := h.group_compatibility_of_lifts
  ind := h.indicator2
  Ω := h.SampleDomain
  F := h.liftPair
  φ := h.liftPair.subtype
  mem_const_range_iff a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  stabilizer_proj_eq_of_cond_indep := T.stabilizer_proj_eq_of_cond_indep
  ρ := MulSemiringAction.toAlgAut T.G AlgNumbers h.integralClosureRing
  ev_smul_action g f x := (h.ev_smul_eq_ev_inv_smul g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.openStabilizerSubgroups
  up := h.up
  exists_finite_valuation_conditions f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.right_independent_of_basis_change.choose
  ν := algebraMap T.R _ T.ν
  hNeZeroUnit := ⟨(map_ne_zero_iff _ h.algebraMap_injective_closure).2 T.hNeZeroUnit.1, h.homogeneous_algebraMap2 T.hNeZeroUnit.2⟩
  h := Units.map (algebraMap T.F h.liftPair).toMonoidHom T.h

theorem det_extended_derivation_eq_algebraMap (t : Fin T.n → T.F) : (of fun a b => h.right_independent_of_basis_change.choose a (algebraMap T.F h.liftPair (t b))).det =
    algebraMap T.F h.liftPair (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.right_independent_of_basis_change.choose_spec a (t b))).trans ((algebraMap T.F h.liftPair).map_det _).symm

theorem volume_closure_eq_splice (t : Fin T.n → T.F) (t' : Fin T.n → h.liftPair) (e : ∀ b, (t' b).1 = h.fractionFieldLift (T.φ (t b))) : h.slotDegree.detPowerForm t' = h.fractionFieldLift (T.detPowerForm t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.liftPair (t b) := funext fun b => Subtype.ext (e b)
  show h.pairing2 (algebraMap T.R _ T.ν) * (algebraMap T.F h.liftPair T.h * (of fun a b => h.right_independent_of_basis_change.choose a (algebraMap T.F h.liftPair (t b))).det ^ T.k).1 = _
  rw [det_extended_derivation_eq_algebraMap, ← map_pow, ← map_mul (algebraMap T.F h.liftPair), detPowerForm, map_mul h.fractionFieldLift, splice_iota_eq]
  rfl

theorem smul_algebraMap_eq_algebraMap_act (g : T.G) (f : T.R) : g • algebraMap T.R h.integralClosureRing f = algebraMap T.R h.integralClosureRing (T.ρ g f) :=
  Subtype.ext (h.smul_algebraMap2 g f)

theorem evaluation_eq_and_mem_of_height_bounds (c : T.IsCanonicalAction) : h.slotDegree.IsCanonicalAction := by
  obtain ⟨t, n⟩ := exists_nonzero_derivation_det m
  refine isCanonicalAction_of_volume_equivariant h.slotDegree (fun b => algebraMap T.F h.liftPair (t b)) ((h.det_extended_derivation_eq_algebraMap t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.slotDegree.ext (h.slotDegree.ρ g).toRingEquiv (h.fractionFieldLift a) = h.fractionFieldLift (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.slotDegree.ext (h.slotDegree.ρ g).toRingEquiv).toRingHom.comp h.fractionFieldLift)
      (g := h.fractionFieldLift.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.splice_iota_eq f)).trans ((ext_iota (T := h.slotDegree) _ _).trans (congrArg h.pairing2 (h.smul_algebraMap_eq_algebraMap_act g f)))).trans
          ((congrArg h.fractionFieldLift (ext_iota _ f)).trans (h.splice_iota_eq _)).symm)
  obtain ⟨π, p⟩ := exists_ringEquiv_lifting_action T g
  exact (h.volume_closure_eq_splice (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.fractionFieldLift (p _).symm))).trans
    ((congrArg h.fractionFieldLift ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.volume_closure_eq_splice t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[AlgNumbers] h.integralClosureRing := IsScalarTower.toAlgHom AlgNumbers T.R h.integralClosureRing

theorem theta_tangent_eq_zero_of_proportional (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.IsLocalExpansion x t₀ t τ) :
    ∃! τ, h.slotDegree.IsLocalExpansion x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.integralClosureRing := (faithfulSMul_iff_algebraMap_injective ..).2 h.algebraMap_injective_closure
  obtain ⟨ψ, p, q⟩ := exists_formal_embedding_of_local (σ := Fin T.n) (fun f => (a f).trans (h.evalClosure_algebraMap f x).symm) (h.compare_of_coordinate_dependence x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap AlgNumbers T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.evalClosure_algebraMap _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.evalClosure_algebraMap _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.evalClosure_algebraMap f x),
    b'.trans (congrArg _ (h.evalClosure_algebraMap _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.evalClosure_algebraMap _ x))⟩)⟩ a') f

theorem mem_invariants_closure_iff {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.slotDegree.fixedPoints A ↔ f ∈ T.fixedPoints A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.smul_algebraMap_eq_algebraMap_act g f)).trans h.algebraMap_injective_closure.eq_iff

def hFinMod : h.slotDegree.termModel where
  κ := m.κ
  z i := h.r (m.z i)
  hOneLeZ2 i := h.homogeneous_algebraMap2 (m.hOneLeZ2 i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.stepIndex⟩
  full f := by
    have e : Algebra.adjoin AlgNumbers (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin AlgNumbers (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.hRestFixed fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.mem_invariants_closure_iff.1
      (t.symm.subst (motive := (· ∈ h.slotDegree.fixedPoints m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.slotDegree.fixedPoints m.Γ)) (h.mem_invariants_closure_iff.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.evalClosure_algebraMap f x').symm.trans ((k _ (h.mem_invariants_closure_iff.2 fun g b => c g (l b))).trans (h.evalClosure_algebraMap f x))
    exact ⟨g, h.sector_and_auxiliary_inputs o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  mapSub := m.mapSub
  periodPoints2 w := (exists_congr fun x => Eq.congr_right (funext fun i => h.evalClosure_algebraMap _ x)).trans ((m.periodPoints2 w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.algebraMap_injective_closure).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := projective_chart_result_of_embedding (m := m) I
    have := congrArg h.fractionFieldLift (m.jac I t k)
    rw [map_mul, map_pow, splice_iota_eq, splice_iota_eq, ← h.volume_closure_eq_splice t t' fun b => (e b).trans (by rw [k, map_div₀, splice_iota_eq, splice_iota_eq]; rfl)] at this
    exact this
  hJMem5 I := h.mem_invariants_closure_iff.2 (m.hJMem5 I)
  theta_tangent_eq_zero_of_proportional x := (m.theta_tangent_eq_zero_of_proportional x).imp fun I k => ⟨((congrArg (h.evalClosure x) (map_mul h.r _ _).symm).trans (h.evalClosure_algebraMap _ x)).trans_ne k.1, h.theta_tangent_eq_zero_of_proportional x _ _ k.2⟩
def ext : Ext m h.hFinMod where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.evalClosure_algebraMap · y)⟩
  hFinMod := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end HasEqualityFactorization
end PureShimura2.Lattice3.AdmissibleData3
