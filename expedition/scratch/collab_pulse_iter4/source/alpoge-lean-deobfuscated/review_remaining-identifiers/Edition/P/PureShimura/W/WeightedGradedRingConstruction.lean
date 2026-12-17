/- Reading edition
Constructs an integrally closed graded ring of weighted polynomial lifts with an
equivariant group action by twisted ring maps, and packages it with evaluation,
derivations and volume into an abstract model.
-/

import P.PureShimura.F.FunctionFieldDescentStructures

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.FrobeniusNorm.W
open Polynomial Set Function PureShimura2.DerivationTools PureShimura2.MatrixGroup
variable {a : gramBoundConstant} {k j : ℕ} {h : a.H} {γ : a.G}

def mapScaleRingHom {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem coeff_twistMap {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (mapScaleRingHom π u P).coeff i = π (P.coeff i) * u ^ i := by simp [mapScaleRingHom]
theorem twistMap_monomial {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    mapScaleRingHom π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [coeff_twistMap, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem eq_zero_of_eval2_eq_zero {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => eq_zero_of_ev_eq_zero fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace WeightedMaximum
variable (S : WeightedMaximum a k)
theorem weighted_algebraMap (c : AlgNumbers) : S.isWeightedLift (k * 0) (algebraMap AlgNumbers _ c) (algebraMap ℂ _ c.1) := by
  rw [isWeightedLift, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra AlgNumbers S.F[X] :=
  { (mapRingHom S.ι).range.comap (mapScaleRingHom S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.weighted_algebraMap c).trans (by
      rw [pow_mul]))).trans (twistMap_monomial _ _ _ 0).symm)⟩ }
theorem exists_ringHom_lift : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = mapScaleRingHom S.ψ (S.ω ^ k) P.1 :=
  branchSelector (α := mapRingHom S.ι) (map_injective _ S.inj) ((mapScaleRingHom S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.exists_ringHom_lift.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem mem_iff_coeff_weighted {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.isWeightedLift (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [coeff_twistMap, ← pow_mul]; rfl)
theorem weighted_coeff (P : S.R) (i : ℕ) : S.isWeightedLift (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [isWeightedLift, ← coeff_map, pow_mul, ← coeff_twistMap]; exact congrArg (·.coeff i) (S.exists_ringHom_lift.choose_spec P)
theorem isWeightedLift.co (u : S.isWeightedLift (k * j) x h) (i : ℕ) : S.isWeightedLift (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [isWeightedLift]]
def isWeightedLift.toMonomial (u : S.isWeightedLift (k * j) x h) : S.R := ⟨monomial j x, mem_iff_coeff_weighted.2 fun i => ⟨_, u.co i⟩⟩
theorem eq_sum_range_shear (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (weighted_coeff P i).toMonomial :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (weighted_coeff P i).toMonomial) _).symm)
theorem mem_of_isIntegral5 {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := mem_iff_coeff_weighted.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (mapScaleRingHom S.ψ (S.ω ^ k)) (RingHom.ext S.exists_ringHom_lift.choose_spec)).coeff i
  rw [coeff_twistMap, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem exists_mul_mem_ring (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, hgMem5, u⟩ := u
    obtain ⟨f, hAtZero3, v⟩ := v
    exact ⟨g * f, mul_ne_zero hgMem5 hAtZero3, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, hyPos, r, -⟩ := S.nu2
    obtain ⟨i, b, exists_injective_family_of_distinct_fibers, ⟨_, u⟩, _, v⟩ := S.exists_weighted_denominator (x / y ^ j)
    refine ⟨u.toMonomial, (monomial_eq_zero_iff _ _).not.2 exists_injective_family_of_distinct_fibers, ?_⟩
    convert mul_mem (r.pow j).toMonomial.2 v.toMonomial.2 using 1
    simp only [isWeightedLift.toMonomial, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j hyPos)]
variable (S)
def X (_ : WeightedMaximum a k) : Type := ℂˣ × a.Y
def modular_uniform_below_budget (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (ev_cocycle_ne_zero S.spliceComm γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem automorphyFactor_mul3 (γ β : a.G) (y : a.Y) : S.modular_uniform_below_budget (γ * β) y = S.modular_uniform_below_budget β y * S.modular_uniform_below_budget γ (β • y) := Units.ext (by
  simp [modular_uniform_below_budget, S.spliceComm.2, mul_smul, a.hPiCompat, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.modular_uniform_below_budget γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [modular_uniform_below_budget, S.spliceComm.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.automorphyFactor_mul3 _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem lift_monomial (u : S.isWeightedLift (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((weighted_coeff P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[AlgNumbers] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (lift_monomial (S.weighted_algebraMap c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem ev_monomial3 (u : S.isWeightedLift (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (lift_monomial u e)).trans (eval₂_monomial _ _)
theorem degree4 : harm j (ev · P) ↔ ∃ x h, S.isWeightedLift (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, weighted_coeff P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (eq_zero_of_eval2_eq_zero (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (weighted_coeff P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [ev_monomial3 u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem indicator2 (s : Set S.R) (h : LinearIndepOn AlgNumbers id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff AlgNumbers _).1 fun Λ => by
    have := eq_zero_of_eval2_eq_zero (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using linear_relation_transfer (fun b => weighted_coeff b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev slotDegree (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := mapScaleRingHom π (S.base_scale_input π ^ k)
theorem slotDegree_comp2 {comp8 : S.F →+* S.F} (e : ∀ x, π (π' x) = comp8 x) (P : S.F[X]) : slotDegree π (slotDegree π' P) = slotDegree comp8 P :=
  Polynomial.ext fun i => by
    rw [coeff_twistMap, coeff_twistMap, coeff_twistMap, show S.base_scale_input comp8 = S.base_scale_input π * π (S.base_scale_input π') by simp only [base_scale_input, ← e]; exact S.jacobian_map_eq π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem twist_eq_self_of_fix {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : slotDegree π P = P :=
  Polynomial.ext fun i => by simp [coeff_twistMap, S.cocycle_eq_one_of_fix e, e']
def isAut_unipotent_real (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, slotDegree π P ∈ S.R) (m' : ∀ P ∈ S.R, slotDegree π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((slotDegree π).restrict _ _ m) ((slotDegree π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((slotDegree_comp2 (comp8 := .id _) e P.1).trans (twist_eq_self_of_fix (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((slotDegree_comp2 (comp8 := .id _) e' P.1).trans (twist_eq_self_of_fix (fun _ => rfl) fun _ => rfl)))
theorem pi_comp_mul (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.psi_equivariant])
theorem pi_one_apply (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.psi_equivariant])
theorem pi_algebraMap (γ : a.G) (c : AlgNumbers) : S.π γ (algebraMap AlgNumbers _ c) = algebraMap AlgNumbers _ c := S.ψ.injective (by
  rw [S.psi_equivariant, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem twist_mem_ring (γ : a.G) : ∀ P ∈ S.R, slotDegree (S.π γ) P ∈ S.R := fun P u => mem_iff_coeff_weighted.2 fun i => ⟨_, by
  rw [coeff_twistMap, ← pow_mul]; exact (weighted_coeff ⟨P, u⟩ i).certificateBoxes γ⟩
theorem slotDegree_algebraMap (c : AlgNumbers) : slotDegree π (algebraMap AlgNumbers _ c) = C (π (algebraMap AlgNumbers _ c)) := (twistMap_monomial _ _ _ 0).trans (by simp)
theorem pi_fix_of_invariant {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.HasAutomorphyWeight A w f) (v : a.HasAutomorphyWeight A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.discriminant_ne_zero_of_adjoint n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.hRhoComm, ← S.hRhoComm, ← e, map_mul, S.psi_equivariant, mul_left_comm]))
variable (S)
def liftedEquations2 : a.G →* (S.R ≃ₐ[AlgNumbers] S.R) := .mk' (fun γ => .ofRingEquiv (f := isAut_unipotent_real (fun x => by rw [pi_comp_mul, mul_inv_cancel, pi_one_apply])
  (fun x => by rw [pi_comp_mul, inv_mul_cancel, pi_one_apply]) (twist_mem_ring γ) (twist_mem_ring γ⁻¹)) fun c => Subtype.ext ((slotDegree_algebraMap c).trans
    (congrArg C (pi_algebraMap γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (slotDegree_comp2 (pi_comp_mul γ β) P.1).symm
theorem action_monomial (γ : a.G) (e : P.1 = monomial j x) : (S.liftedEquations2 γ P).1 = monomial j (S.π γ x * S.base_scale_input (S.π γ) ^ (k * j)) :=
  (congrArg (slotDegree (S.π γ)) e).trans (by rw [twistMap_monomial, pow_mul])
theorem ev_smul_action (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.liftedEquations2 γ P) = ev y P := by
  rw [eq_sum_range_shear P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev_monomial3 ((weighted_coeff P i).certificateBoxes γ) (S.action_monomial γ rfl), ev_monomial3 (weighted_coeff P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.modular_uniform_below_budget γ y.2).1 ^ i = _
  have := ev_cocycle_ne_zero S.spliceComm γ (γ • y.2)
  simp only [map_mul, map_pow, a.hPiCompat, modular_uniform_below_budget, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem exists_finite_valuation_conditions (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.liftedEquations2 γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => pi_fix_of_invariant e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (twist_eq_self_of_fix (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem e_ne_zero3 {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem rescaleUnit : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, hAtZero3, u⟩ := exists_mul_mem_ring p
  obtain ⟨g, hgMem5, v⟩ := exists_mul_mem_ring q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.e_ne_zero3 (mul_ne_zero hAtZero3 hgMem5))]
theorem norm2 : IsIntegrallyClosed S.R := by
  have := S.rescaleUnit
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, mem_of_isIntegral5 (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem monomial_div_eq_const (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.e_ne_zero3 (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem mem_const_range_iff (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), harm j (ev · f) ∧ harm j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, exists_injective_family_of_distinct_fibers, ⟨_, u⟩, _, v⟩ := S.exists_weighted_denominator x
    exact ⟨j, v.toMonomial, u.toMonomial, degree4.2 ⟨_, _, v, rfl⟩, degree4.2 ⟨_, _, u, rfl⟩, ((S.monomial_div_eq_const j _ b).trans (by
      rw [mul_div_cancel_right₀ _ exists_injective_family_of_distinct_fibers])).symm⟩
  obtain ⟨x, -, -, u⟩ := degree4.1 u
  obtain ⟨y, -, -, v⟩ := degree4.1 v
  exact ⟨x / y, by rw [e, u, v, monomial_div_eq_const]⟩
theorem right_independent_of_basis_change : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.shiftDerivation p).1).toIntLinearMap
    fun x y => ((S.co.shiftDerivation p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.chain_of_normal (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem exists_uniformizer_X : ∃ q : S.R × S.Fˣ, harm 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, hyPos, r, -⟩ := S.nu2
  exact ⟨((r.pow 1).toMonomial, (Units.mk0 y hyPos)⁻¹), degree4.2 ⟨_, _, r.pow 1, rfl⟩, by simp [isWeightedLift.toMonomial, monomial_mul_C, hyPos]; rfl⟩
def T : AuxiliaryBounds where
  X := S.X
  R := S.R
  norm2 := S.norm2
  ev := ev
  inducedMap f := ⟨_, _, fun i => degree4.2 ⟨_, _, weighted_coeff f i, rfl⟩, eq_sum_range_shear f⟩
  ind := indicator2
  Ω := S.Ω
  rescaleUnit := S.rescaleUnit
  F := S.F
  φ := S.e.comp C
  mem_const_range_iff := S.mem_const_range_iff
  G := a.G
  stabilizer_proj_eq_of_cond_indep _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.liftedEquations2
  ev_smul_action := S.ev_smul_action
  Op := a.Op
  up := a.up
  exists_finite_valuation_conditions := S.exists_finite_valuation_conditions
  n := a.n
  k := k
  kpos := S.nu2.1
  d := S.right_independent_of_basis_change.choose
  ν := S.exists_uniformizer_X.choose.1
  hNeZeroUnit := ⟨fun z => X_ne_zero (S.exists_uniformizer_X.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.exists_uniformizer_X.choose_spec.1⟩
  h := S.exists_uniformizer_X.choose.2
theorem detPowerForm (y : Fin a.n → S.F) : S.T.detPowerForm y = S.e (monomial 1 (S.jacobianDet y ^ k)) := by
  show S.e S.exists_uniformizer_X.choose.1.1 * S.e (C (S.exists_uniformizer_X.choose.2.1 * (Matrix.of fun p b => S.right_independent_of_basis_change.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.exists_uniformizer_X.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.right_independent_of_basis_change.choose_spec, jacobianDet]
theorem semilinear_of_twist {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = slotDegree π P.1)
    (c : ∀ c : AlgNumbers, ∃ c' : AlgNumbers, c'.1 = σ c ∧ π (algebraMap AlgNumbers _ c) = algebraMap AlgNumbers _ c') : S.T.IsFrobeniusMatrix σ Φ := by
  have := S.rescaleUnit
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (slotDegree π P) := fun P => by
    obtain ⟨g, hgMem5, u⟩ := exists_mul_mem_ring P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (slotDegree π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.e_ne_zero3 hgMem5)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((slotDegree_algebraMap b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := degree4.1 u
    have e := (h f).trans ((congrArg _ u).trans (twistMap_monomial _ _ _ _))
    exact degree4.2 ⟨_, _, weighted_coeff (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((twistMap_monomial _ _ _ 0).trans (by simp)))))
  refine (S.detPowerForm _).trans (Eq.trans ?_ ((congrArg _ (S.detPowerForm y)).trans (q _)).symm)
  rw [twistMap_monomial, jacobian_map_eq, mul_pow, map_pow, pow_one, mul_comm]
end WeightedMaximum

end PureShimura2.FrobeniusNorm.W
