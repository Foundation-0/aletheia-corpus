/- Reading edition
A variant copy of the translated modular vector development, giving the same cocycle,
invariance, uniqueness, invertibility, inversion and composition statements for
Galois-compatible congruence correspondences, with a different structure projection.
-/

import P.PureShimura.C.CongruenceReductionSeparation
import P.PureShimura.T.TransportOfSlashedFunctionsAlongMoves
import P.PureShimura.M.ModularDescentOfCorrespondences
import P.SpecialPoints.T.TorsionValueReductionStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ChartAssembly.Assembly8
open Matrix Complex Filter Topology ProjectionAlgebra KillingDualReconstruction
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix finite_coord_valuations_below_one arithmeticAction_mul_apply arithmeticAction_one_apply arithmeticAction_mem_of_terms integral_automorph_props)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
open EntrywiseAnalyticAt (domainActionMatrix)
open Siegel2 (NonzeroScalarProportional)
open ModularDescentOfCorrespondences (jetCorrespondence_congr jetCorrespondence_smul proportional_theta_at_correspondence slash_eq_of_congruence)
variable {D : Datum2} (K : LocalAlgebraicChart D) (Y : PureShimuraBounds2.ThetaCoordinateBounds.depth4 D)
def shiftedBasisValues2 (N : ℕ) (γ : IntGL D.n) (x : Vec2 D.n ℝ) (i : Fin (Y.r N)) : ℂ := EntrywiseAnalyticAt.certificateBoxes D γ (Y.w N) (Y.η N · i) x
def ShiftedBasisRel (c : HasBoundedDuplicationModel D) (N : ℕ) (B : SquareMatrix (Y.r N) ℂ) (γ : IntGL D.n) (A : SquareMatrix (Y.r N) ℂ) (β : IntGL D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ shiftedBasisValues2 Y N γ x) i) fun x => (A *ᵥ shiftedBasisValues2 Y N β x) i
def UniformPowerComparison (c : HasBoundedDuplicationModel D) (N : ℕ) (u : SquareMatrix D.n ℤ) (A : SquareMatrix (Y.r N) ℂ) (γ β : IntGL D.n) : Prop :=
  queryKey (ZMod N) u * queryKey (ZMod N) γ.1 = queryKey (ZMod N) β.1 * queryKey (ZMod N) u ∧ ShiftedBasisRel K Y c N 1 γ A β
structure CombinedMaskIndex (ζ : ℂ) (c : HasBoundedDuplicationModel D) (u : ℕ → SquareMatrix D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  eta_compat : K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3)
  one : sameValueAt 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')
  wr : ∀ N, 0 < N → IsGoodSection (queryKey (ZMod N) (u N))
  hIgnore : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.level2 3, ∃ β ∈ D.level2 3, UniformPowerComparison K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.level2 3, ∃ γ ∈ D.level2 3, UniformPowerComparison K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : IntGL D.n} {x y : Vec2 D.n ℝ} {c d : HasBoundedDuplicationModel D} {A B A' B' : SquareMatrix (Y.r N) ℂ} {f g : ComplexFunction2 D} {ζ : ℂ}
  {u v : ℕ → SquareMatrix D.n ℤ} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws) (it : ChartAnalyticityLaws) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (c2 : F.hTwoLeC) (hPos13 : 0 < N) (ModularTransformationAxioms : 3 ∣ N)

include it in
theorem eqOn_of_eventuallyEq2 (a : f ∈ D.polynomialGrowthFunctions) (b : g ∈ D.polynomialGrowthFunctions) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ ModularDescentOfCorrespondences.nhdsWithin_self isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include hBlockEnd in
theorem ShiftedBasisRel.mul (h : ShiftedBasisRel K Y c N B γ A β) (C : SquareMatrix (Y.r N) ℂ) : ShiftedBasisRel K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ shiftedBasisValues2 Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ shiftedBasisValues2 Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using jetCorrespondence_smul hBlockEnd (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((hBlockEnd D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine jetCorrespondence_congr hBlockEnd (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include hPos13 ModularTransformationAxioms
theorem exists_matrix_representation {F : Fin (Y.r N) → ComplexFunction2 D} (h : ∀ i, D.IsAutomorphicForm N (Y.w N) (F i)) : ∃ A : SquareMatrix (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N hPos13 ModularTransformationAxioms).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include haStep in
theorem coordForm (h : β ∈ D.level2 3) (A : SquareMatrix (Y.r N) ℂ) (i) : D.IsAutomorphicForm N (Y.w N) fun x => (A *ᵥ shiftedBasisValues2 Y N β x) i := by
  have := fun j => ((haStep D).2.2 β _ _ (isAut_of_mem_congruence h)).2.1 N ((Y.bs N hPos13 ModularTransformationAxioms).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := relMatrix D) fun j (_ : j ∈ Finset.univ) => (relMatrix D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show shiftedBasisValues2 Y N β (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ Y.w N • shiftedBasisValues2 Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit hPos13 ModularTransformationAxioms in
theorem shifted_mul_eq_smul_action (h : γ ∈ D.level2 3) (hx : x ∈ D.X) : shiftedBasisValues2 Y N (β * γ) x = (D.idx5 (domainActionMatrix D γ) x ^ Y.w N)⁻¹ • shiftedBasisValues2 Y N β (act2 γ x) :=
  funext fun _ => (Ab.certificateBoxes_comp cn h hx).symm.trans (div_eq_inv_mul _ _)
omit hPos13 ModularTransformationAxioms in
theorem action_mulVec_compose (h : γ ∈ D.level2 3) (hx : x ∈ D.X) (i) :
    EntrywiseAnalyticAt.certificateBoxes D γ (Y.w N) (fun x => (A *ᵥ shiftedBasisValues2 Y N β x) i) x = (A *ᵥ shiftedBasisValues2 Y N (β * γ) x) i := by
  rw [shifted_mul_eq_smul_action cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem shifted_eq_of_principal (h : δ ∈ D.level2 N) (hx : x ∈ D.X) : shiftedBasisValues2 Y N δ x = Y.η N x :=
  funext fun i => slash_eq_of_congruence cn ((Y.bs N hPos13 ModularTransformationAxioms).2.2.2.1 i) h hx
theorem shifted_eq_of_reduce_eq (h : γ ∈ D.level2 3) (h' : β ∈ D.level2 3) (e : queryKey (ZMod N) γ.1 = queryKey (ZMod N) β.1) (hx : x ∈ D.X) : shiftedBasisValues2 Y N γ x = shiftedBasisValues2 Y N β x :=
  funext fun i => ModularDescentOfCorrespondences.slash_eq_of_coset cn ((Y.bs N hPos13 ModularTransformationAxioms).2.2.2.1 i) h (mem_congruenceSubgroup_of (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem indicator2 (h : γ ∈ D.level2 3) (e : ∀ x ∈ D.X, A *ᵥ shiftedBasisValues2 Y N γ x = A' *ᵥ shiftedBasisValues2 Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N hPos13 ModularTransformationAxioms).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.idx5 (domainActionMatrix D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← shifted_mul_eq_smul_action cn (inv_mem h) x.2, mul_inv_cancel, shifted_eq_of_principal cn hPos13 ModularTransformationAxioms (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem sector_and_auxiliary_inputs (h : γ ∈ D.level2 3) (h' : β ∈ D.level2 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ shiftedBasisValues2 Y N γ x = A *ᵥ shiftedBasisValues2 Y N β x) :
    queryKey (ZMod N) γ.1 = queryKey (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N hPos13 ModularTransformationAxioms).2.1
  have hPowNeZero := pow_ne_zero (Y.w N) (finite_coord_valuations_below_one cn (isAut_of_mem_congruence h) hx).1
  have hOtherPowNeZero := pow_ne_zero (Y.w N) (finite_coord_valuations_below_one cn (isAut_of_mem_congruence h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence h) hx) _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence h') hx)).1 ⟨_, div_ne_zero hOtherPowNeZero hPowNeZero, funext fun i =>
    ((div_eq_iff hOtherPowNeZero).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [shiftedBasisValues2, EntrywiseAnalyticAt.certificateBoxes, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (linear_combination_not_torsion c2 (mul_mem (inv_mem h') (mul_mem (roundedWeight_le_scaled ModularTransformationAxioms d1) h)) hx (by
    rw [arithmeticAction_mul_apply, arithmeticAction_mul_apply, ← d2, Ab.arithmeticAction_inv_apply])), Units.val_mul, map_mul, congr_one_of_mem_congruence d1, one_mul]
include hBlockEnd it haStep
omit cn in
theorem ShiftedBasisRel.mulVec_eq_of_shifts2 (h : γ ∈ D.level2 3) (h' : γ' ∈ D.level2 3) (a : ShiftedBasisRel K Y c N B γ A β) (b : ShiftedBasisRel K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ shiftedBasisValues2 Y N γ x = B' *ᵥ shiftedBasisValues2 Y N γ' x := fun x m => funext fun i =>
  eqOn_of_eventuallyEq2 it (coordForm haStep hPos13 ModularTransformationAxioms h B i).1 (coordForm haStep hPos13 ModularTransformationAxioms h' B' i).1 c.ok.1 ((Ab.j_left_iff_eventuallyEq K hBlockEnd (a i)).1 (b i)) x m
omit cn in
theorem ShiftedBasisRel.r (h : β ∈ D.level2 3) (h' : β' ∈ D.level2 3) (a : ShiftedBasisRel K Y c N B γ A β) (b : ShiftedBasisRel K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ shiftedBasisValues2 Y N β x = A' *ᵥ shiftedBasisValues2 Y N β' x := fun x m => funext fun i =>
  eqOn_of_eventuallyEq2 it (coordForm haStep hPos13 ModularTransformationAxioms h A i).1 (coordForm haStep hPos13 ModularTransformationAxioms h' A' i).1 c.ok.2.1 ((Transport4.huSpec3 hBlockEnd (a i)).1 (b i)) x m
theorem ShiftedBasisRel.det (h : γ ∈ D.level2 3) (a : ShiftedBasisRel K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul hBlockEnd (of fun _ j => c.σ.symm (v j))
  have b' := a.mul hBlockEnd 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : SquareMatrix (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := indicator2 cn hPos13 ModularTransformationAxioms h (b.mulVec_eq_of_shifts2 hBlockEnd it haStep hPos13 ModularTransformationAxioms h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem ShiftedBasisRel.isUnit_and_invert (h : β ∈ D.level2 3) (a : ShiftedBasisRel K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, ShiftedBasisRel K Y c N A γ 1 β → ShiftedBasisRel K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
  have := ShiftedBasisRel.det (c := d) cn hBlockEnd it haStep hPos13 ModularTransformationAxioms h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul hBlockEnd A⁻¹⟩
omit it haStep in
theorem UniformPowerComparison.one2 {u} (w : IsUnit (queryKey (ZMod N) u)) (h : β ∈ D.level2 3) (a : UniformPowerComparison K Y c N u A 1 β) : ShiftedBasisRel K Y c N 1 1 A 1 := fun i =>
  jetCorrespondence_congr hBlockEnd (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [shifted_eq_of_reduce_eq cn hPos13 ModularTransformationAxioms h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit hPos13 ModularTransformationAxioms

theorem CombinedMaskIndex.inv2 (h : CombinedMaskIndex K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ CombinedMaskIndex K Y ζ d v ∧
    ∀ N, 0 < N → queryKey (ZMod N) (v N) * queryKey (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
  obtain ⟨v, hReduceVInv⟩ : ∃ v : ℕ → SquareMatrix D.n ℤ, ∀ N, queryKey (ZMod N) (v N) = (queryKey (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (queryKey (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → queryKey (ZMod N) (v N) * queryKey (ZMod N) (u N) = 1 := fun N a => by rw [hReduceVInv, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.eta_compat j), sameValueAt_iff_reduce_eq.2 (by
    rw [hReduceVInv, sameValueAt_iff_reduce_eq.1 h.one, map_one, inv_one]), fun N N' a b => sameValueAt_iff_reduce_eq.2 (by
      rw [hReduceVInv, sameValueAt_iff_reduce_eq.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((dropUnit b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => hReduceVInv N ▸ (h.wr N a).inv2, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, routing_lower_bound⟩ := h.hIgnore N a b
  have k : ∀ γ ∈ D.level2 3, ∀ β, UniformPowerComparison K Y c N (u N) A γ β → UniformPowerComparison K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : ShiftedBasisRel K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(isUnit_of_isAutomorphism (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (queryKey (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.isUnit_and_invert cn hBlockEnd it haStep a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (routing_lower_bound β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it haStep in
theorem CombinedMaskIndex.mul (h : CombinedMaskIndex K Y ζ c u) (h' : CombinedMaskIndex K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    CombinedMaskIndex K Y ζ b fun N => v N * u N := by
  obtain ⟨b, hBlockLower, hBlockCapacity, hBlockCardBound, -, -, -, i⟩ := (hBlockEnd D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, hBlockLower, hBlockCapacity, hBlockCardBound, by rw [hBlockLower, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.eta_compat j) (h'.eta_compat j), sameValueAt_iff_reduce_eq.2 (by
    rw [map_mul, sameValueAt_iff_reduce_eq.1 h.one, sameValueAt_iff_reduce_eq.1 h'.one, ← map_mul, mul_one]), fun N N' a b => sameValueAt_iff_reduce_eq.2 (by
      rw [map_mul, map_mul, sameValueAt_iff_reduce_eq.1 (h.co N N' a b), sameValueAt_iff_reduce_eq.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, routing_lower_bound⟩ := h.hIgnore N a n
  obtain ⟨A', m1, hMatrixSpec⟩ := h'.hIgnore N a n
  have k : ∀ γ β δ, UniformPowerComparison K Y c N (u N) A γ β → UniformPowerComparison K Y d N (v N) A' β δ → UniformPowerComparison K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul hBlockEnd A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (hMatrixSpec δ m).elim fun β s => (routing_lower_bound β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include hcLe2 in
theorem mk_one (el : SpecialPointStructure2) (c : HasBoundedDuplicationModel D) (h : δ ∈ D.level2 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → sameValueAt N (u N) δ.1) :
    ∃ d : HasBoundedDuplicationModel D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = act2 δ y ∧ CombinedMaskIndex K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, hDSpec⟩ := Transport4.one2 (K := K) hBlockEnd c (integral_automorph_props (isAut_of_mem_congruence h)).1 hy ((integral_automorph_props (isAut_of_mem_congruence h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.polynomialGrowthFunctions, ∀ g, (∀ x ∈ D.X, g x = EntrywiseAnalyticAt.certificateBoxes D δ w f x) → K.J d w g f := fun w f m g k =>
    hDSpec w f ((it D f).1.1 m.1 _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, weightedPullback, Ab.lifted_action_eq K hcLe2 h hx, EntrywiseAnalyticAt.certificateBoxes])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (slash_eq_of_congruence cn (b i) h m).symm,
    sameValueAt_iff_reduce_eq.2 ((sameValueAt_iff_reduce_eq.1 (e 3 three_pos)).trans ((congr_one_of_mem_congruence h).trans (map_one _).symm)), fun N N' a b => sameValueAt_iff_reduce_eq.2
      ((sameValueAt_iff_reduce_eq.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (dropUnit b (sameValueAt_iff_reduce_eq.1 (e N' a))).symm),
    fun N a => sameValueAt_iff_reduce_eq.1 (e N a) ▸ congruence_elt_reduction_fixing el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := exists_matrix_representation a n (coordForm (Y := Y) haStep a n (inv_mem h) 1)
  have k : ∀ β ∈ D.level2 3, UniformPowerComparison K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [sameValueAt_iff_reduce_eq.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (coordForm haStep a n m A i).1 _ fun x hx => by
        have q := arithmeticAction_mem_of_terms (isAut_of_mem_congruence (mul_mem m h)) hx
        rw [action_mulVec_compose cn h hx, shifted_mul_eq_smul_action cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← shifted_eq_of_principal cn a n (one_mem _) q, ← mulVec_smul,
          ← shifted_mul_eq_smul_action cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end PureShimura2.scaleFactor5.ChartAssembly.Assembly8
