/- Reading edition
Defines double cosets of the level three congruence subgroup around a Frobenius element
and chart-level compatibility conditions, then proves that Frobenius relations and period
vectors transfer between charts under these cosets.
-/

import P.PureShimura.C.CanonicalFrobeniusMatrixOnCharts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement.N
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness
open normProduct (Place2 GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey Over RestrictsAlong ThetaRatioCoordinates)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : HasLocalProductExpansion C p} {d : ℕ} {a b : GaussianRayAgreement e.v C e.s 3} {α β : SquareMatrix D.n ℚ}
  {x ψ : a.R →+* e.v.V} {k : SquareMatrix e.s.N e.v.V} {y y' : Vec2 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)}
  {f : Fin (C.r 3) → a.R} {B : Type} [CommRing B] {ι : a.R →+* B} {On2 : (B →+* e.v.V) → Vec2 D.n ℝ → SquareMatrix D.n ℚ → Prop}
  {g : Fin (C.r 3) → B} {κ ε : ℕ} {x' : B →+* e.v.V}

variable (e) in
def heightSubmodule : Set (SquareMatrix D.n ℚ) := {β | ∃ γ ∈ D.level2 3, ∃ γ' ∈ D.level2 3, β = queryKey γ'.1 * (e.δ * queryKey γ.1)}
variable (a x y k β) in
def natSmulCancels : Prop := β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p 3 e.δ ∧ ∃ E E', a.On2 x y E ∧ a.On2 (e.σ'.comp x) (translateWitt β y) E' ∧
  (p : ℂ) • (E' * ratMatrixToComplex β) = matrixToComplex e (k.map e.σ' * e.G₀ * k⁻¹) * E
variable (e y) in
def hNeg : Prop := ∃ γ ∈ D.level2 3, ∀ β ∈ SquareMatrix3.coprimeIntertwinedIsogenySet D p 3 e.δ, SquareMatrix3.IsThetaFrobCongruent e.v C y (translateWitt β y) → ∃ γ' ∈ D.level2 3, β = queryKey γ'.1 * (e.δ * queryKey γ.1)
variable (e) in
structure GaussianFiltrationData : Prop where
  ext : ∃ h : IsPrimrecBoundedIndex.ResiduePowerLifting, rowSchedule h e.toTaggedSlotIndex < p
  sec : IsPrimrecBoundedIndex.AnalyticCurveStatement
  etale_chart_unique_lift : etaleChartUniqueLiftInput
  exists_symmetric_section : residueEtaleJacobianSelection
  relfinrank_bounds_of_orbit_card : ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → IsBoundedIsogeny D D d α → TranslatedFrameRelation a x α k → ∃ α' β, IsBoundedIsogeny D D d α' ∧ β * α = α' * e.δ ∧ FixesInvariantVectors D β ∧
    natSmulCancels a β x k (translateWitt α e.c)
  localShiftPoint : IsRegular e.G₀.det ∧ ∃ g, e.G₀ = hCofWeight p e.H e.μ _ * g
  one : ∀ a ∈ e.𝒜 3, ∀ i f, ThetaRatioCoordinates a i f → ∃ r, ¬ (p : a.R) ∣ r ∧ ∀ x y E, a.On2 x y E → IsUnit (x r) → hNeg e y
  hh : heightSubmodule e ⊆ SquareMatrix3.coprimeIntertwinedIsogenySet D p 3 e.δ
theorem exists_theta_ne_zero2 (h : y ∈ D.X) : ∃ l, C.θ 3 y l ≠ 0 := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.1 y h)
theorem exists_scalar_theta_translate_eq (coordStepRel_spec : normProduct.LocalPowers a ι On2 g κ ε i (heightSubmodule e)) (o : On2 x' y β) : ∃ s : ℂ, ∀ l, C.θ 3 (translateWitt β y) l = s * x' (g l) :=
  ⟨_ / p ^ ε, fun l => by
    rw [div_mul_eq_mul_div, mul_comm, coordStepRel_spec.2.2.2.2.2.2.1 x' y β o l, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
variable (co : ThetaRatioCoordinates a i f)
include co
theorem exists_on_of_theta_proportional (m : a ∈ e.𝒜 3) (X : y ∈ D.X) {s : ℂ} (h : ∀ l, C.θ 3 y l = s * ψ (f l)) : ∃ E, a.On2 ψ y E := by
  obtain ⟨z, F, o⟩ := e.F.all a m ψ
  obtain ⟨⟨X', n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨l, u⟩ := exists_theta_ne_zero2 (C := C) X
  obtain ⟨γ, c, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep z X' y X).1 ⟨s / C.θ 3 z i,
    div_ne_zero (left_ne_zero_of_mul (h l ▸ u)) n, funext fun j => by rw [h, t, Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨_, onChart_action_of_congruence c o⟩
theorem separated_of_theta_ratio_not_isUnit (o : a.On2 x y E) (X : y' ∈ D.X) (n : C.θ 3 y' i ≠ 0) (h : ∀ j, ∃ F : e.v.V, C.θ 3 y' j / C.θ 3 y' i = F ∧
    ¬ IsUnit (F - x (f j ^ p))) : SquareMatrix3.IsThetaFrobCongruent e.v C y y' := by
  obtain ⟨c, t⟩ := co _ _ _ o
  choose F u w using h
  have z : ∀ j, e.v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1 := fun j => by
    simpa [u, t] using nu2.1 (w j)
  exact ⟨i, c, ⟨X, n, fun j => u j ▸ (F j).2, c.2.2.2.imp fun T s => ⟨s.1, fun j q => by
    have := congrArg (· ^ p) (s.2 j q)
    simp only [← map_pow, one_pow] at this
    exact (Valuation.map_eq_of_sub_lt _ (this ▸ z j)).trans this⟩⟩, z⟩
variable (coordStepRel_spec : normProduct.LocalPowers a ι On2 g κ ε i (heightSubmodule e))
include coordStepRel_spec
theorem embed2 (o : On2 x' y β) (o' : a.On2 ψ (translateWitt β y) E') : x' (g i) ≠ 0 ∧ ∀ l, x' (g l) = x' (g i) * ψ (f l) := by
  obtain ⟨s, h⟩ := exists_scalar_theta_translate_eq coordStepRel_spec o
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o'
  rw [h] at n
  have := right_ne_zero_of_mul n
  refine ⟨fun z => this (congrArg _ z), fun l => Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, t, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul n), mul_div_cancel₀ _ this]
omit co in
theorem exists_height_mem_on_congruence (o : a.On2 (x'.comp ι) y E) : ∃ β ∈ heightSubmodule e, On2 x' y β ∧ ∀ γ ∈ D.level2 3, On2 x' y (castMap2 γ * β) :=
  (coordStepRel_spec.2.2.2.2.2.1 x' y E o).imp fun β h => ⟨h.1, (h.2 β).2 ⟨1, one_mem _, ((congrArg (· * β) intMatrix_cast_one).trans (one_mul β)).symm⟩,
    fun γ c => (h.2 _).2 ⟨γ, c, rfl⟩⟩
theorem mem_height_and_frameworkConditions_iff (t : GaussianFiltrationData e) (u : hNeg e y) (c : natSmulCancels a β x k y) :
    β ∈ heightSubmodule e ∧ ∀ x', RingHom.comp x' ι = x → (IsPrimrecBoundedIndex.FrameworkConditions ι g i (f · ^ p) x' ↔ On2 x' y β) := by
  obtain ⟨γ, v, u⟩ := u
  obtain ⟨h, E, E', o, o', -⟩ := c
  obtain ⟨⟨X, n, -⟩, s⟩ := co _ _ _ o'
  have z : ∀ j, ¬ IsUnit (e.σ'.comp x (f j) - x (f j ^ p)) := fun j => nu2.2 (by simpa [e.hTransfer5.2] using e.hTransfer5.1 _ (x (f j)).2)
  obtain ⟨γ₁, v₁, rfl⟩ := u β h (separated_of_theta_ratio_not_isUnit co o X n fun j => ⟨_, (s j).symm, z j⟩)
  refine ⟨⟨γ, v, γ₁, v₁, rfl⟩, ?_⟩
  rintro x' rfl
  refine ⟨fun w => ?_, fun w => (embed2 co coordStepRel_spec w o').imp_right fun q j => ⟨_, q j, z j⟩⟩
  obtain ⟨β, h₂, o₂, q⟩ := exists_height_mem_on_congruence coordStepRel_spec o
  obtain ⟨s, r⟩ := exists_scalar_theta_translate_eq coordStepRel_spec o₂
  have X₂ := (t.hh h₂).1.2.1.2 y (inChart_of_onChart o).choose_spec.1
  obtain ⟨l, n₂⟩ := exists_theta_ne_zero2 (C := C) X₂
  have n₃ : C.θ 3 (translateWitt β y) i ≠ 0 := r i ▸ mul_ne_zero (left_ne_zero_of_mul ((r l ▸ n₂ :) : s * _ ≠ 0)) fun z => w.1 (Subtype.ext z)
  obtain ⟨γ₂, v₂, rfl⟩ := u β (t.hh h₂) (separated_of_theta_ratio_not_isUnit co o X₂ n₃ fun j => (w.2 j).imp fun F c => ⟨by
    rw [div_eq_iff n₃, r, r, c.1, MulMemClass.coe_mul]; ring, c.2⟩)
  have := q _ (mul_mem v₁ (inv_mem v₂))
  rwa [← mul_assoc, ← show castMap2 _ = _ * queryKey _ from castGL_mul _ γ₂, inv_mul_cancel_right] at this
omit co coordStepRel_spec

theorem boundedAnnihilating_of_generated {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [CharZero S] {η : R →+* S} (j : Function.Injective η)
    {ψ : a.R →+* S} {r} (h : normProduct.algebraicOverCoordinates a f r) (q : ∀ z ∈ Set.range f ∪ {c | ∀ i, a.d i c = 0}, IsPrimrecBoundedIndex.HasBoundedAnnihilatingPolynomial η (ψ z)) : IsPrimrecBoundedIndex.HasBoundedAnnihilatingPolynomial η (ψ r) := by
  letI := η.toAlgebra
  let F := FractionRing S
  have i := IsFractionRing.injective S F
  have l : Subring.closure ((algebraMap S F).comp ψ '' (Set.range f ∪ {c | ∀ i, a.d i c = 0})) ≤
      (Subalgebra.algebraicClosure R F).toSubring := Subring.closure_le.2 (by
    rintro _ ⟨z, u, rfl⟩
    exact IsAlgebraic.algebraMap (q z u))
  obtain ⟨P, n, w⟩ := h F ((algebraMap S F).comp ψ)
  have u : IsAlgebraic (Subalgebra.algebraicClosure R F) (algebraMap S F (ψ r)) := ⟨P.map (Subring.inclusion l),
    (Polynomial.map_ne_zero_iff (Subring.inclusion_injective l)).2 n, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact w⟩
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 (i.comp j)
  exact (isAlgebraic_algebraMap_iff i).1 (u.restrictScalars R)
theorem constantLift (m : a ∈ e.𝒜 3) {S : Type} [CommRing S] (c : TorsionApproximation p S) {ξ baseHom2 : a.R →+* S} (h : AsympMonotone (.span {(p : S)}) ξ baseHom2) {z}
    (u : ∀ i, a.d i z = 0) : baseHom2 z = ξ z := by
  obtain ⟨v, -, rfl, -⟩ := (withinBounds_zero (φ := .id _) (G := 0) m).exists_unique_coords Fact.out (posDef_succ_smul_sub_of_form_le (e := e) c) h
  exact (IsPrimrecBoundedIndex.natSmulCancels.taylor_eq_of_derivative _ _ ξ v (s := ∅) u).trans (add_zero _)
theorem det_mul_self_eq_one {z : SquareMatrix e.s.N e.v.V} (h : L.harm e.H.L z) (n : z.det ≠ 0) : z.det * z.det = 1 := by
  have n' : (matrixToComplex e z).det ≠ 0 := (e.v.V.subtype.map_det z) ▸ fun q => n (Subtype.ext q)
  have := congrArg det (L.harm.killingMatrix2 (g := matrixToComplex e z) (fun v => by
    simpa using map_smul_mul_ad_eq e.v.V.subtype (c := 1) (fun x => (one_smul _ _).trans (h x)) v) (mul_nonsing_inv _ n'.isUnit))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, ← e.v.V.subtype.map_det, ← map_mul] at this
  exact Subtype.ext ((((e.K.hRelation3 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).map e.v.V.subtype).k.mul_eq_right).1 this)

variable (a ι On2 g i f) in
def tailComplementSum (b : GaussianRayAgreement e.v C e.s 3) (η : a.R →+* b.R) (φ : b.R →+* b.R) (G : SquareMatrix e.s.N b.R) : Prop := ∃ (s : B →+* b.R) (ε n : ℕ)
  (u : Fin n → B) (w : Fin n → SquareMatrix e.s.N a.R), s.comp ι = η ∧ (∀ l, s (g l) = s (g i) * φ (η (f l))) ∧
  (∃ v ∈ η.range ⊔ .closure (.range fun l => φ (η (f l))), IsRegular v ∧
    ∀ z, v * s z ∈ η.range ⊔ .closure (.range fun l => φ (η (f l)))) ∧
  (p : b.R) • ∑ k, s (u k) • (w k).map (φ.comp η) = (p : b.R) ^ ε • G ∧ ∀ x' ψ y β E E', On2 x' y β → a.On2 (x'.comp ι) y E →
    a.On2 ψ (translateWitt β y) E' → ((p : ℂ) ^ ε) • (E' * ratMatrixToComplex β) = matrixToComplex e (∑ k, x' (u k) • (w k).map ψ) * E
theorem exists_bounded_frobenius_lift_data (t : GaussianFiltrationData e) (m : a ∈ e.𝒜 3) (co : ThetaRatioCoordinates a i f) (coordStepRel_spec : normProduct.LocalPowers a ι On2 g κ ε i (heightSubmodule e)) (cg : normProduct.transitionCompatible a a ι On2 g i f) :
    ∃ b ∈ e.𝒜 3, ∃ h η φ G, ¬ (p : a.R) ∣ h ∧ normProduct.paddedTensor a b h η ∧ tailComplementSum a i f ι On2 g b η φ G ∧ (selectCoordinateBlock b φ G).withinBounds p e.H e.μ ⊤ ∧ isWeightTriangular e.H e.μ G ∧
      (∀ x k, PolynomialAction b x k → x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) ∧
      (∀ i, IsPrimrecBoundedIndex.HasBoundedAnnihilatingPolynomial η (φ (b.t i))) ∧ ∀ i j, IsPrimrecBoundedIndex.HasBoundedAnnihilatingPolynomial η (G i j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hrMem, u1⟩ := t.one a m i f co
  obtain ⟨h₀, e1, e2⟩ := e.F.eta 3 a m i f co
  obtain ⟨J, hJSpec⟩ := t.exists_symmetric_section p _ _ _ _ hp (hFlatRep m) a.dt _ f h₀ e1 e2
  have key : ∀ x k, PolynomialAction a x k → IsUnit (x r) → ∃ y β, natSmulCancels a β x k y ∧ β ∈ heightSubmodule e ∧
      ∀ x', RingHom.comp x' ι = x → (IsPrimrecBoundedIndex.FrameworkConditions ι g i (f · ^ p) x' ↔ On2 x' y β) := fun x k ⟨d, α, c, u, o⟩ n =>
    let ⟨_, β, _, _, _, w⟩ := t.relfinrank_bounds_of_orbit_card a m x d α k c u o; ⟨_, β, w, mem_height_and_frameworkConditions_iff co coordStepRel_spec t (u1 _ _ _ o.choose_spec.1 n) w⟩
  obtain ⟨h, hhSpec, sc⟩ := t.sec p _ _ _ ι g i (f · ^ p) e.v.V _ hp prime_condition_of_descent (paired_common_condition_proof m) e.v.lt coordStepRel_spec.1 coordStepRel_spec.2.1 coordStepRel_spec.2.2.1 (fun x' => by
    obtain ⟨y, E, o⟩ := e.F.all a m (x'.comp ι)
    obtain ⟨β, h, o₂, -⟩ := exists_height_mem_on_congruence coordStepRel_spec o
    obtain ⟨s, q⟩ := exists_scalar_theta_translate_eq coordStepRel_spec o₂
    exact (exists_theta_ne_zero2 (C := C) ((t.hh h).1.2.1.2 y (inChart_of_onChart o).choose_spec.1)).imp fun l n z => n ((q l).trans (by rw [z]; exact mul_zero s)))
    ((den m).compare_of_coordinate_dependence (paired_common_condition_proof m) hrMem) fun x ⟨⟨k, o⟩, n⟩ => by
      obtain ⟨y, β, ⟨-, E, -, w, -⟩, c, q⟩ := key x k o n
      exact (existsUnique_congr fun x' => and_congr_right (q x')).2 (coordStepRel_spec.2.2.2.2.1 x y E w β c)
  have hDvdCases := fun d => ((paired_common_condition_proof m).dvd_or_dvd d).elim hhSpec fun d => ((paired_common_condition_proof m).dvd_or_dvd d).elim hJSpec hrMem
  obtain ⟨b, m', η, lc⟩ := e.F.loc 3 a m _ hDvdCases
  have un := lc.2.1
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at un
  have hPolyComp : ∀ x k, PolynomialAction b x k → PolynomialAction a (x.comp η) k := fun x k ⟨d, α, c, u, E, o, q⟩ => ⟨d, α, c, u, E, on_comp_of_over_one m' lc.1.2 o, q⟩
  obtain ⟨s, F, s1, s2, hsProp, hsExtra⟩ := sc _ η prime_condition_of_descent un.1 fun z n => (den m' z n).imp fun x u => ⟨⟨u.1.imp (hPolyComp x), un.2.2.map x⟩, u.2⟩
  have := b.torsion_bound_of_projection_inputs
  have hpMem := Ideal.mem_span_singleton_self (p : b.R)
  obtain ⟨intervalProj, hProjSpec⟩ := t.etale_chart_unique_lift p _ _ _ _ hp (hFlatRep m') b.dt (fun j => η (f (J j))) (by
    convert un.2.1 using 1
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j => ((withinBounds_zero (φ := .id _) (G := 0) m).chain_of_normal hpMem (b.d i) _).trans (by
      simp [selectCoordinateBlock, fun j => (lc.1.1 j).1, b.dt])))
  obtain ⟨φ₁, l₁⟩ := exists_frobenius_lift m'
  obtain ⟨φ, ⟨f1, f2⟩, -⟩ := intervalProj _ _ b.torsion_bound_of_projection_inputs hpMem φ₁ (fun j => F (J j)) fun j => by
    have := sub_mem (Ideal.mem_span_singleton.2 (s2 (J j)).2) (l₁ (η (f (J j))))
    rwa [map_pow, sub_sub_sub_cancel_right] at this
  have l : Lift p φ := fun z => sub_add_sub_cancel (φ z) (φ₁ z) _ ▸ add_mem (f1 z) (l₁ z)
  have pt : ∀ x k, PolynomialAction b x k → (x.comp φ = e.σ'.comp x ∧ ∀ l, x (F l) = e.σ' (x (η (f l)))) ∧ x (s (g i)) ≠ 0 ∧
      ∃ y β, natSmulCancels a β (x.comp η) k y ∧ On2 (x.comp s) y β := fun x k o => by
    obtain ⟨y, β, c, -, q⟩ := key _ k (hPolyComp x k o) (un.2.2.map x)
    have w := (q (x.comp s) (congrArg x.comp s1)).1 (hsProp x ⟨⟨k, hPolyComp x k o⟩, un.2.2.map x⟩)
    obtain ⟨n, z⟩ := embed2 co coordStepRel_spec w c.2.choose_spec.choose_spec.2.1
    have z' : ∀ l, x (F l) = e.σ' (x (η (f l))) := fun l => mul_left_cancel₀ n
      (((congrArg x (s2 l).1).trans (map_mul x _ _)).symm.trans (z l))
    exact ⟨⟨hProjSpec _ _ _ e.pad.2.toIsHausdorff (not_isUnit_sub_frobenius l (congMod_refl _)) fun j => (congrArg x (f2 j)).trans (z' _), z'⟩, n, y, β, c, w⟩
  obtain rfl : F = fun l => φ (η (f l)) := funext fun j => (den m').eq e.pad.1 hNormLeR prime_condition_of_descent fun x ⟨k, o⟩ =>
    ((pt x k o).1.2 j).trans (DFunLike.congr_fun (pt x k o).1.1 _).symm
  obtain ⟨ε', n, u, w, al, c1, c2⟩ := cg
  obtain ⟨constA, slotLabels, hConstSpec⟩ := c2 _ s (φ.comp η) b.eq_one_of_pow_eq_one_of_reduction inferInstance (fun l => (s2 l).1) _ rfl
  set c := ∑ k, s (u k) • (w k).map (φ.comp η) with hc
  obtain ⟨baseElem, g₀, q₀⟩ := t.localShiftPoint
  have hRelation3 := e.K.hRelation3 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)
  have v1 : ∀ x k, PolynomialAction b x k → ((p : b.R) • c).map x = (p : e.v.V) ^ ε' • (k.map e.σ' * e.G₀ * k⁻¹) := fun x k o => by
    obtain ⟨⟨q, -⟩, -, y, β, ⟨-, E, E', o₁, o₂, z⟩, v⟩ := pt x k o
    have := c1 _ _ y β E E' v ((show (x.comp s).comp ι = x.comp η from congrArg x.comp s1).symm ▸ o₁) o₂
    rw [← RingHom.comp_assoc, ← q] at this
    have := (smul_comm _ _ _).trans (congrArg ((p : ℂ) • ·) this)
    simp only [z, ← Matrix.smul_mul] at this
    ext i j
    simpa [c, Matrix.sum_apply] using (congrFun₂ (left_cancel_of_onChart o₁ this) i j).symm
  have : ∀ i j, (p : b.R) ^ (ε' + (1 - e.H.wt i ⬝ᵥ e.μ).toNat) ∣ ((p : b.R) • c) i j := fun i j =>
    (den m').factor_regular e.pad.1 hNormLeR _ fun x ⟨k, o⟩ => by
      have := congrFun₂ (v1 x k o) i j
      rw [q₀, ← mul_assoc, hRelation3.mul_index_eq_index_mul_shift (isWeightTriangular_map (o.isAut_unipotent_real m').2 _), mul_assoc, mul_assoc, Matrix.smul_apply, hCofWeight, diagonal_mul, smul_eq_mul,
        ← mul_assoc, ← pow_add] at this
      exact ⟨_, this⟩
  choose z hz using this
  have v2 : (p : b.R) • c = (p : b.R) ^ ε' • (hCofWeight p e.H e.μ _ * of z) := Matrix.ext fun i j => (hz i j).trans (by
    rw [Matrix.smul_apply, hCofWeight, diagonal_mul, smul_eq_mul, pow_add, mul_assoc]; rfl)
  set G := hCofWeight p e.H e.μ _ * of z with hG
  have hPow := b.eq_one_of_pow_eq_one_of_reduction.pow ε'
  have v3 : ∀ x k, PolynomialAction b x k → G.map x * k = k.map e.σ' * e.G₀ := fun x k o => by
    rw [smul_left_cancel_of_isRegular (e.pad.1.pow ε') (Eq.trans (Matrix.ext fun i j => by simp : _ • G.map x = _) (v2 ▸ v1 x k o)),
      nonsing_inv_mul_cancel_right _ _ (bounded_det2 (o.isAut_unipotent_real m').1)]
  have hRel : L.harm e.H.L (of z) := hasHomogeneousRep_of_ad_identity (Witness.coe_add_le_add2 e.toTaggedSlotIndex) b.eq_one_of_pow_eq_one_of_reduction fun y => smul_left_cancel_of_isRegular hPow (smul_left_cancel_of_isRegular hPow (by
    have : (p : b.R) ^ ε' • (p : b.R) • ((p : b.R) • c * ad e.H.L _ y) = ad e.H.L _ (((p : b.R) • c) *ᵥ y) * (p : b.R) • c := by
      rw [smul_mulVec, L.ad_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, e.hH.2.1, ← slotLabels y, smul_comm,
        smul_comm _ (p : b.R) (c * _)]
    rwa [v2, smul_mulVec, L.ad_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_comm (p : b.R)] at this))
  have hMapSmul : ∀ (d : right2 b.R) (j : ℕ) (M : SquareMatrix e.s.N b.R), ((p : b.R) ^ j • M).map d = (p : b.R) ^ j • M.map d := fun d j M =>
    Matrix.ext fun _ _ => by simp
  obtain ⟨-, hNormSpec, -, -, -, hNormLast⟩ := e.norm2 p _ _ _ hp (hFlatRep m)
  have hEtaCondition := (hNormLast _ η _ ⟨prime_condition_of_descent, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have hNormPart := (e.norm2 p _ _ _ hp (hFlatRep m')).2.1
  obtain ⟨x₁, ⟨k₁, o₁⟩, -⟩ := den m' 1 (paired_common_condition_proof m').not_dvd_one
  have := (e.v.V.subtype.comp x₁).charZero
  letI := η.toAlgebra
  have a1 : ∀ z, IsAlgebraic a.R (s z) := fun z => IsIntegral.isAlgebraic (s1 ▸ (coordStepRel_spec.1.to_isIntegral z).map s : η.IsIntegralElem _)
  obtain ⟨φ₀, l₀⟩ := exists_frobenius_lift m
  have a2 := fun r h => boundedAnnihilating_of_generated (ψ := φ.comp η) (r := r) hEtaCondition h (by
    rintro _ (⟨j, rfl⟩ | u)
    · exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (ne_zero_of_map (pt _ _ o₁).2.1)) (a1 (g i))
        ((s2 j).1 ▸ a1 (g j))
    · exact constantLift m prime_condition_of_descent (frobeniusLift_comp_congr_mod_p (x := η) l₀ l) u ▸ isAlgebraic_algebraMap _)
  refine ⟨b, m', _, η, φ, G, hDvdCases, lc, ⟨s, ε', n, u, w, s1, fun l => (s2 l).1, hsExtra, v2, c1⟩, selectCoordinateBlock_withinBounds m' l ⟨of z, ⟨⟨(isUnit_iff_isUnit_det _).2
    (.of_mul_eq_one (of z).det ((den m').eq e.pad.1 hNormLeR prime_condition_of_descent fun x ⟨k, o⟩ => ?_)), hRel⟩, fun _ _ _ => trivial⟩, rfl⟩ fun j => smul_left_cancel_of_isRegular hPow ?_,
    fun i j q => hPow.left ((congrFun₂ v2 i j).symm.trans (by simp [isWeightTriangular_iff2.1 constA i j q])), fun x k o => ⟨(pt x k o).1.1, v3 x k o⟩,
    fun j => (lc.1.1 j).1 ▸ a2 _ (al.2 j), fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hPow.ne_zero)
      ((isAlgebraic_nat p).pow ε') ?_⟩
  · rw [map_mul, map_one, RingHom.map_det]
    refine det_mul_self_eq_one (fun v => by simpa using map_smul_mul_ad_eq x (c := 1) (fun x => (one_smul _ _).trans (hRel x)) v) fun q => ?_
    have := congrArg det (v3 x k o)
    rw [hG, Matrix.map_mul, det_mul, det_mul, det_mul, show det ((of z).map x) = 0 from q, mul_zero, zero_mul] at this
    exact ((bounded_det2 (map_ringHom2 (o.isAut_unipotent_real m').1 e.σ')).isRegular.mul baseElem).ne_zero this.symm
  · have := congrArg ((p : b.R) ^ 1 • ·) (hConstSpec (b.d j))
    simp only [smul_add, ← hMapSmul, ← smul_mul_assoc _ c, ← mul_smul_comm _ _ c, show ∀ z, s (ι z) = η z from DFunLike.congr_fun s1,
      RingHom.comp_apply, fun j => (lc.1.1 j).1, fun j => (lc.1.1 j).2, ← e.hH.2.1] at this
    rw [pow_one, v2, hMapSmul, smul_mul_assoc, mul_smul_comm, ← smul_add] at this
    exact this
  · rw [show _ * G i j = p * c i j from (congrFun₂ v2 i j).symm, hc, Matrix.sum_apply]
    exact (isAlgebraic_nat p).mul ((Subalgebra.algebraicClosure a.R b.R).sum_mem fun k _ => (a1 (u k)).mul (a2 _ (al.1 k i j)))

end PureShimura2.HeightCountStatement.N
