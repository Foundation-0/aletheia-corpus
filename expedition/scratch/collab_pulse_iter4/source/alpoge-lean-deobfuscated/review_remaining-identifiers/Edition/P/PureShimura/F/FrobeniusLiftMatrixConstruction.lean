/- Reading edition
Uses integral closure descent and Frobenius matrix commutation on charts to construct
local Frobenius lift matrices, verify their Hodge weight and divisibility properties, and
assemble the global Frobenius reduction structure.
-/

import P.PureShimura.F.FrobeniusDoubleCosetChartTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement.N
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness
open normProduct (Place2 GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey Over RestrictsAlong ThetaRatioCoordinates)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : HasLocalProductExpansion C p} {d M : ℕ} {a b : GaussianRayAgreement e.v C e.s 3} {α β : SquareMatrix D.n ℚ}
  {x : a.R →+* e.v.V} {k : SquareMatrix e.s.N e.v.V} {y y' : Vec2 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : SquareMatrix e.s.N a.R}

variable (a) in
def BoundedGraphInput {B : Type} [CommRing B] (ι : a.R →+* B) (On2 : (B →+* e.v.V) → Vec2 D.n ℝ → SquareMatrix D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.level2 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.On2 x y E → On2 (x.comp s) y (e.δ * queryKey γ.1) → normProduct.Frame2 e.v C (e.δ * queryKey γ.1) y
variable (e) in
def CoordStepRel : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ On2 g κ ε, ThetaRatioCoordinates a i f ∧
  normProduct.LocalPowers a ι On2 g κ ε i (heightSubmodule e) ∧ normProduct.transitionCompatible a a ι On2 g i f ∧ BoundedGraphInput a ι On2 g i f
theorem mem_range_of_isIntegral_of_mul_mem {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem frob_matrix_compat_of_comm (o : (selectCoordinateBlock a φ G).withinBounds p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : FrobeniusCompatible a φ G x k :=
  ⟨1, h.1 ▸ transport_replace_frobenius_data (e.K.one2 o (posDef_succ_smul_sub_of_form_le (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem exists_scaled_mem_iff_mem {g : SquareMatrix e.s.N ℂ} : (∃ g' ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), hCofWeight p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.scale2 e.μ u ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : hCofWeight p e.H e.μ ℂ = (p : ℂ) • e.H.scale2 e.μ (Units.mk0 _ n)⁻¹ := by
    rw [Transfer4.WeightedLieData.scale2, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (Witness.coe_add_le_add2 e.toTaggedSlotIndex i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.scale2 e.μ (Units.mk0 _ n) * e.H.scale2 e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : GaussianFiltrationData e) (cr : CoordStepRel e)
include t cr
theorem exponentVector_of_criteria : ExponentVector e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, On2, g, κ, ε, co, coordStepRel_spec, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := exists_bounded_frobenius_lift_data t m co coordStepRel_spec cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (selectCoordinateBlock a φ 0) _ η (withinBounds_zero m) hsCompat (hFlatRep m) h o
    ⟨prime_condition_of_descent, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((frob_matrix_compat_of_comm o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (transport_replace_frobenius_data w _ _)).comp_of_intertwine m' m lc.1.2 c (map_mul_one_eq_iff.2 q)
theorem isUnit_det_of_polynomialAction : isWeightTriangular e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, PolynomialAction a x k → ∀ φ, Lift p φ → IsUnit (x (weightOneMinor e.H e.μ (constrainedValue a φ))) := by
  have ex := exponentVector_of_criteria t cr
  obtain ⟨i, f, B, _, ι, On2, g, κ, ε, co, coordStepRel_spec, cg, -⟩ := cr _ e.initialMem.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := exists_bounded_frobenius_lift_data t e.initialMem.1 co coordStepRel_spec cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (paired_common_condition_proof m').not_dvd_one
  have v := z.isAut_unipotent_real m'
  have i : IsMorphismInvariant e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (weightOneMinor e.H e.μ (constrainedValue a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (exists_frobenius_lift m).elim fun φ l' => (isUnit_det_iff_of_over ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (exists_frobenius_lift m').elim fun ψ l' => (isUnit_det_iff_of_over ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (iff_base_of_invariant i m w).2 ((iff_base_of_invariant i e.initialMem.1 (z.map m' e.initialMem.1 (Nat.coprime_one_left p) absoluteHeight_self lc.1.2)).1
    fun φ l => (isUnit_det_iff_of_over ex m' e.initialMem.1 (Nat.coprime_one_left p) absoluteHeight_self lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (bounded_det2 (map_ringHom2 v.1 e.σ')), ← (u x k z).2]
    exact isWeightTriangular_mul (inv10 (isWeightTriangular_map v.2 _) (bounded_det2 (map_ringHom2 v.1 e.σ'))) (isWeightTriangular_mul (isWeightTriangular_map fl x) v.2)
  · rw [(of_lift ex m' o.pad.2).model_hom_ext_of_projection m' ⟨o, 1, (paired_common_condition_proof m').not_dvd_one, fun x k z _ => frob_matrix_compat_of_comm o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem exists_congruence_frame_height_bound (fl : isWeightTriangular e.H e.μ (constrainedValue a φ)) (h : a.On2 x y E) :
    ∃ γ ∈ D.level2 3, normProduct.Frame2 e.v C (e.δ * queryKey γ.1) y ∧ normProduct.FieldInequalityAt a a p φ (constrainedValue a φ) (e.δ * queryKey γ.1) x y := by
  have ex := exponentVector_of_criteria t cr
  obtain ⟨i, f, B, _, ι, On2, g, κ, ε, co, coordStepRel_spec, cg, hChartSpec⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, hLocalCondition, c1⟩, o, -, z, -⟩ := exists_bounded_frobenius_lift_data t m co coordStepRel_spec cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 hNormLeR prime_condition_of_descent fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (frobenius_comp_and_matrix_eq ex m ⟨(isUnit_det_of_polynomialAction t cr).1, t.localShiftPoint.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) absoluteHeight_self lc.1.2)).1 r).symm
  obtain rfl := ((of_lift ex m l).pull m' m c lc.1 o.pad.2).model_hom_ext_of_projection m' ⟨o, 1, (paired_common_condition_proof m').not_dvd_one, fun x k q _ => frob_matrix_compat_of_comm o (z x k q)⟩
  obtain ⟨-, hNormCondition, hNormSpec, -, -, hDependsOne⟩ := e.norm2 p _ _ _ Fact.out (hFlatRep m)
  have hEtaCondition := (hDependsOne _ η _ ⟨prime_condition_of_descent, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => mem_range_of_isIntegral_of_mul_mem hEtaCondition v2 v1 (v3 z) (s1 ▸ (coordStepRel_spec.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, hEtaCondition (by simp [hs])⟩, fun _ _ => hEtaCondition (by simp [hs])⟩, hEtaCondition (by simp [hs]),
    fun _ _ => hEtaCondition (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => hEtaCondition (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => hEtaCondition ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.On2 ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := exists_height_mem_on_congruence coordStepRel_spec h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show castMap2 _ = _ * queryKey _ from castGL_mul _ γ', inv_mul_cancel, intMatrix_cast_one, one_mul] at q
  obtain ⟨s', j⟩ := exists_scalar_theta_translate_eq coordStepRel_spec q
  obtain ⟨E', h₂⟩ := exists_on_of_theta_proportional (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) intMatrix_cast_one).trans (one_mul _)).symm⟩).1.2.1.2 y (inChart_of_onChart h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, hChartSpec s₀ φ x y E γ g1 s1 l (embed2 co coordStepRel_spec q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * constrainedValue a φ i j := hEtaCondition (by simpa [Matrix.sum_apply, c'] using congrFun₂ hLocalCondition i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem exists_congruence_height_bound (congruence_invariant_frame_rigidity : congruenceInvariantFrameRigidity) (hStep57 : FixesInvariantVectors D e.δ) (fl : isWeightTriangular e.H e.μ (constrainedValue a φ)) (c : d.Coprime p) (u : IsBoundedIsogeny D D d α) (h : a.On2 x (translateWitt α e.c) E) :
    ∃ γ ∈ D.level2 3, ∃ β', IsBoundedIsogeny D D d β' ∧ e.δ * queryKey γ.1 * α = β' * e.δ ∧ normProduct.FieldInequalityAt a a p φ (constrainedValue a φ) (e.δ * queryKey γ.1) x (translateWitt α e.c) := by
  obtain ⟨k, o⟩ := exists_conditionAt m c u h
  have o' : PolynomialAction a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, hCard20, E₁, E', o₁, o₂, q⟩ := t.relfinrank_bounds_of_orbit_card a m x d α k c u o
  obtain ⟨r1, r2⟩ := frobenius_comp_and_matrix_eq (exponentVector_of_criteria t cr) m ⟨(isUnit_det_of_polynomialAction t cr).1, t.localShiftPoint.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', hECondition, hECompat, q'⟩ := exists_congruence_frame_height_bound t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 hECompat
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (bounded_det2 (o'.isAut_unipotent_real m).1), model_hom_ext_of_projection m o₁ hECondition, ← complexCast_castInt, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec] at q
  have tm : ∀ {α β}, FixesInvariantVectors D α → FixesInvariantVectors D β → FixesInvariantVectors D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (congruence_invariant_frame_rigidity D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ hECompat).2.1 (isogeny_trans (height_of_mem_congruence g₂) hCard20.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) intMatrix_cast_one).trans (one_mul _)).symm⟩).1 (tm ((congruence_invariant_frame_rigidity D C).1 _ g₂) a3) (tm hStep57 ((congruence_invariant_frame_rigidity D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, castMap2 γ₂ * α', one_mul d ▸ isogeny_trans (height_of_mem_congruence g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', hECondition, hECompat, q'⟩
theorem exists_integral_scaled_matrix (ind : InducedHomFamilyExists) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    TorsionApproximation p R → Lie.isAutomorphismMatrix e.H.L g → g.map x ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → g.map x' ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) :
    ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), matrixToComplex e ((constrainedValue a φ).map x) = (p : ℂ) • g := by
  have ex := exponentVector_of_criteria t cr
  obtain ⟨g, u, q⟩ := (of_lift ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, matrixToComplex e ((constrainedValue a φ).map x) = hCofWeight p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [pScaling_map]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (paired_common_condition_proof m).not_dvd_one
  have := (e.norm2 p _ _ _ Fact.out (hFlatRep m)).2.1
  refine z x ▸ exists_scaled_mem_iff_mem.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g prime_condition_of_descent u.1 (exists_scaled_mem_iff_mem.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.frobeniusCompatible ex m l
  have v := (withinBounds_zero m).transport_weight_and_congr Fact.out (posDef_succ_smul_sub_of_form_le (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => hNormLeR (isUnit_of_dvd_unit (v.2 i j) n))
  have r := bounded_det2 (o.isAut_unipotent_real m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, hCard20, E, E', o₁, o₂, q⟩ := t.relfinrank_bounds_of_orbit_card a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.inner_frame_apply_eq_matrix_sum _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ hCard20.1) hCard20.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * ratMatrixToComplex β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, left_cancel_of_onChart o₁ q, ← mul_nonsing_inv_cancel_right k ((constrainedValue a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem exists_lift_coords (congruence_invariant_frame_rigidity : congruenceInvariantFrameRigidity) (hStep57 : FixesInvariantVectors D e.δ) (ind : InducedHomFamilyExists) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, TorsionApproximation p R → Lie.isAutomorphismMatrix e.H.L g → g.map x ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → g.map x' ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) :
    normProduct.LiftSystemAxioms e.v C e.s e.H e.𝒜 constrainedValue e.c e.δ :=
  have ex := exponentVector_of_criteria t cr
  { comp_zero_vec := fun _ _ m _ => comp_zero_vec ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => first_joint_of_inputs ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => exists_aux_bound_of_ack_estimates ex m m' w v o
    ord := fun _ m _ l f _ _ _ => exists_congruence_frame_height_bound t cr m l (isWeightTriangular_iff2.1 f)
    can := fun _ _ m _ _ _ _ l o h => evaluation_eq_and_mem_of_height_bounds ex m l o (det_weight_two_submatrix_eq (e := e) ▸ h)
    binomialMatrix := fun _ _ m _ _ => binomialMatrix ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (exists_conditionAt m c u o).elim fun _ z => det_weight_two_submatrix_eq (e := e) ▸ (isUnit_det_of_polynomialAction t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    exists_congruence_height_bound := fun _ m _ _ _ _ _ l f => exists_congruence_height_bound t cr m l congruence_invariant_frame_rigidity hStep57 (isWeightTriangular_iff2.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.level2 M a m
      obtain ⟨ψ, h⟩ := exists_conj_ringHom j φ
      have l' := lift_of_ringEquiv_conj j l h
      change ∃ g ∈ _, matrixToComplex e ((constrainedValue a φ).map x) = _
      rw [(of_lift ex m l).model_hom_ext_of_projection m ((of_lift ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact exists_integral_scaled_matrix t cr m' l' (x := x.comp j.toRingHom) ind inc }

end PureShimura2.HeightCountStatement.N
