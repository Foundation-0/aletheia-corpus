/- Reading edition
Describes congruence orbits by linear projective equations and uses bounded integral
spanning sets in a doubled domain to control denominators of rational maps.
-/

import P.SpecialPoints.T.TwoVarietyUniformityPrerequisites
import P.SpecialPoints.T.ThetaPowerGraphAndGrowthBounds
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions
import P.PureShimura.P.ProductDatumBlockConstructions
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.G
open PureShimura2 PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace Matrix MvPolynomial Set PureShimuraBounds2.U.isDefinedAtLevel
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm GaloisRelated)
variable {D D' E : Datum2} {M R d δ : ℕ} {K : IntermediateField ℚ ℂ} {κ : Type} [Fintype κ]

section
omit [Fintype κ]
variable {x y z : κ → ℂ}
theorem projectively_equivalent_symm (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem projectively_equivalent_trans (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem orthogonal_iff_forall_eval {c} (a : x c ≠ 0) (hyPos : y ≠ 0) : NonzeroScalarProportional x y ↔ ∀ i, eval y (X i - C (x i / x c) * X c) = 0 := by
  simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero]
  refine ⟨fun ⟨s, _, e⟩ i => by simp only [e, Pi.smul_apply, smul_eq_mul]; field_simp, fun h => ?_⟩
  have e : y = (y c / x c) • x := funext fun i => by rw [h i, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨_, fun b => hyPos (by rw [e, b, zero_smul]), e⟩
theorem coordinate_relation_degree_one {S : Subfield ℂ} {a : ℂ} (h : a ∈ S) (i c : κ) : CoordDual S 1 (X i - C a * X c) := by
  classical
  have k : ∀ (i : κ) m, (X i : MvPolynomial κ ℂ).coeff m ∈ S := fun i m => by
    rw [X, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨1, le_rfl, (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X a c)⟩, fun m => by
    rw [coeff_sub, coeff_C_mul]; exact sub_mem (k i m) (mul_mem h (k c m))⟩
end
theorem mem_of_projective_field_conjugate {B : Type} {Y V : Set B} {θ : B → κ → ℂ} {S : Set ℂ} (h : IsCutOutByHomogeneousEquations Y θ S δ V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ S, σ z = z)
    {a b} (u : a ∈ V) (w : b ∈ Y) (p : NonzeroScalarProportional (fun i => σ (θ a i)) (θ b)) : b ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := p
  refine ⟨w, fun P m => ?_⟩
  obtain ⟨⟨k, -, q⟩, c⟩ := t P m
  have := (map_eval σ.toRingHom _ P).symm.trans ((congrArg _ (u.2 P m)).trans (map_zero _))
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (f _ (c n))] at this
  rw [e]
  exact (eval_smul_of_isHomogeneous11 q s _).trans (mul_eq_zero_of_right _ this)
theorem generated_field_countable_degree_pos (h : FinitelyGeneratedOfDegree2 d K) : Countable K.toSubfield ∧ 0 < d := by
  obtain ⟨m, t, L, -, h1, h2, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact ⟨this, Module.finrank_pos.trans_le h2⟩
theorem extend_field_by_bounded_elements (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (b : ScaleAtLeast65536 R) (h : FinitelyGeneratedOfDegree2 d K) : ∃ K', FinitelyGeneratedOfDegree2 (d * A 1 R) K' ∧ K ≤ K' ∧ ∀ z, flagWeightsSatisfy R z → z ∈ K' := by
  obtain ⟨-, -, ζ, ⟨P, p0, p1, -, p2⟩, i, e, -⟩ := fl R {z | flagWeightsSatisfy R z} b fun _ => id
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  have j : IsIntegral (IntermediateField.adjoin ℚ (range t)) ζ := i.tower_top
  have := IntermediateField.adjoin.finiteDimensional j
  exact ⟨_, ⟨m, t, L ⊔ IntermediateField.adjoin _ {ζ}, a1, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul a3 ((IntermediateField.adjoin.finrank j).trans_le
      ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ ((Polynomial.aeval_map_algebraMap _ ζ P).trans p2))
        (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.2 p0)).trans (Polynomial.natDegree_map_le.trans p1)))), rfl⟩,
    fun _ u => le_sup_left (a := L) u, fun z u => (IntermediateField.adjoin_simple_le_iff
      (K := (L ⊔ IntermediateField.adjoin _ {ζ}).restrictScalars ℚ)).2 (le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)) (e.ge (IntermediateField.subset_adjoin ℚ _ u))⟩
theorem pow_le_slot_degree_two {x y n m a : ℕ} (hDimSplit : 3 ≤ y) (h : x ≤ y ^ n) (l : m ≤ a) : (x + 2) ^ m ≤ y ^ ((n + 1) * a) := by
  have := Nat.one_le_pow n y (by omega)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith) m).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) l)
theorem orbit_defined_by_linear_equations {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (lv : F.CanonicalHeights2) (B : D.Base M θ 𝒯) {p} (u : p ∈ D.X) : IsCutOutByHomogeneousEquations D.X θ univ 1 (orbitSet (D.level2 M) {p}) := by
  obtain ⟨c, a⟩ := Function.ne_iff.1 (B.model.ne p u)
  refine ⟨_, forall_mem_range.2 fun i => coordinate_relation_degree_one (S := ⊤) (a := θ p i / θ p c) trivial i c, Set.ext fun y => ⟨?_, fun w =>
    ((B.sep p u y w.1).1 ((orthogonal_iff_forall_eval a (B.model.ne y w.1)).2 (forall_mem_range.1 w.2))).imp fun _ k => ⟨k.1, p, rfl, k.2⟩⟩⟩
  rintro ⟨γ, g, _, rfl, rfl⟩
  have w := arithmeticAction_mem_of_terms lv g u
  exact ⟨w, forall_mem_range.2 ((orthogonal_iff_forall_eval a (B.model.ne _ w)).1 ((B.sep _ u _ w).2 ⟨γ, g, rfl⟩))⟩
theorem model_orbit_defined_over_field (lv : F.CanonicalHeights2) (fr : LocalStructureStatement) (ho : HolomorphicFunctionAxioms) {r : ℕ} {θ : Fin r → Frame2 D.L D.y₀ → ℂ} {ζ} (m : ImportedModel D.L D.y₀ θ M R ζ) {p}
    (h : Over D.L D.y₀ θ K p) : CutOutOverField2 D.L D.y₀ θ K (1 : ℕ) (orbitSet (D.level2 M) {p}) := by
  obtain ⟨e, e0, e1, e2, -⟩ := termModel.hAuxHeight (Γ := D.level2 M) lv fr ho fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  obtain ⟨k, -, -, f, -⟩ := m.form
  choose φ f1 f2 using fun i => e2 _ k (f i)
  have q : ∀ y ∈ D.X, ∀ x, x ∈ cone2 D.L D.y₀ θ {y} ↔ NonzeroScalarProportional (fun i => φ i y) x := fun y u x =>
    have o : ∀ G, IsAdaptedFrame2 D.L D.y₀ y G → NonzeroScalarProportional (fun i => θ i G) fun i => φ i y := fun G g =>
      ⟨_, pow_ne_zero k (e0 y G g), funext fun i => (f2 i y G g).symm.trans (mul_comm _ _)⟩
    ⟨fun ⟨_, a, G, g, s⟩ => projectively_equivalent_trans (projectively_equivalent_symm (o G (a ▸ g))) s, fun s => (e1 y u).elim fun G g => ⟨y, rfl, G, g, projectively_equivalent_trans (o G g) s⟩⟩
  have r : ∀ x : Fin r → ℂ, NonzeroScalarProportional x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have n : ∀ y ∈ D.X, ∀ x ∈ cone2 D.L D.y₀ θ {y}, x ≠ 0 := fun y u x ⟨_, a, b⟩ z => m.ne ⟨_, a ▸ u, z ▸ b⟩
  have n' := fun y u => n y u _ ((q y u _).2 (r _))
  obtain ⟨c, a⟩ := Function.ne_iff.1 (n' p h.1)
  replace a := fun {y} => orthogonal_iff_forall_eval (x := fun i => φ i p) (y := y) a
  refine ⟨_, forall_mem_range.2 fun i => let t := coordinate_relation_degree_one (S := K.toSubfield) (h.2 _ ((q p h.1 _).2 (r _)) i c) i c
    ⟨Nat.cast_le.2 (t.1.elim fun _ w => w.2.totalDegree_le.trans w.1), t.2⟩, Set.ext fun y => ⟨?_, fun w => ?_⟩⟩
  · rintro ⟨γ, g, _, rfl, rfl⟩
    have w := arithmeticAction_mem_of_terms lv g h.1
    have o := funext fun i => (f1 i).2.1 γ g _ h.1
    exact ⟨w, forall_mem_range.2 fun i x t => (a (n _ w x t)).1 (projectively_equivalent_trans ⟨_, fun z => n' _ w (o.trans
      (funext fun i => mul_eq_zero_of_left z _)), o⟩ ((q _ w x).1 t)) i⟩
  · have o := (a (n' y w.1)).2 fun i => w.2 _ ⟨i, rfl⟩ _ ((q y w.1 _).2 (r _))
    exact (m.sep p h.1 y w.1 (Set.ext fun x => (q p h.1 x).trans (Iff.trans ⟨projectively_equivalent_trans (projectively_equivalent_symm o), projectively_equivalent_trans o⟩
      (q y w.1 x).symm))).imp fun _ t => ⟨t.1, p, rfl, t.2⟩
theorem exists_orbit_rep_with_bounded_span (n1 : Siegel2.F.hNPos4) (tensor2 : Siegel2.F.ModelDimensionFormula) (lv : F.CanonicalHeights2) (algRoot : CharacterizationStatement) (hOrderAux : AutomorphicClosedSetCriterion) (fr : AnalyticFrameCoordinates) (al : ThetaAlgebraicityFromTorsion) (ms : MinimalSubspaceSpanBound) {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯}
    (l : logT M R) (sd : isBoundedDatum D R) (B : D.Base M θ 𝒯) {ζ c k} (h : PureShimuraBounds2.F.optimalFinitenessBound D M θ ζ c k) (f : FinitelyGeneratedOfDegree2 d K) (z : ζ ∈ K) {p}
    (v : IsCutOutByHomogeneousEquations D.X θ K δ (orbitSet (D.level2 M) {p})) : ∃ γ ∈ D.level2 M, SpannedByBounded (D.partner (act2 γ p)) (((c δ 1 * d) ^ k + 2) ^ A 9 R) := by
  have g : D.level2 M ≤ D.level2 1 := fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  have cl := fun W => (fr D _ g W).trans ((hOrderAux D _ g).2.1 W)
  have w := (cl _).2 ((algRoot D M _ θ 𝒯 l.1 l.2.1 B _).1 (closed_and_defined_over_univ v).1)
  have o : p ∈ orbitSet (D.level2 M) {p} := subset_arithmetic_saturation _ _ rfl
  have i : ∀ Y, orbitSet (D.level2 M) Y = Y → p ∈ Y → orbitSet (D.level2 M) {p} ⊆ Y := fun Y a b _ ⟨γ, u, _, s, t⟩ => t ▸ orbit_eq_saturation.1 a γ u _ (s ▸ b)
  obtain ⟨-, _, -, -, h⟩ := (h _ le_rfl g _ w).2 δ d 1 K one_pos f z v
  obtain ⟨-, _, s, T, t1, t2, rfl⟩ := h _ ⟨⟨w, ⟨p, o⟩, fun Y Z a b u => (u o).imp (i Y ((cl Y).1 a).2) (i Z ((cl Z).1 b).2)⟩,
    subset_rfl, fun _ _ a b => (a.2 b).elim⟩
  obtain ⟨γ, u, x, m, rfl⟩ := s.1.2 o
  have a : D.IsAdmissibleExtension _ x := ⟨m.1, t2, m.2⟩
  have b := L.admissible_minimal_subspace m.1
  refine ⟨_, inv_mem u, (arithmetic_action_inv_apply2 γ x).symm ▸ ms D R sd.1 sd.2.1 _ x _ a ?_ (Submodule.span_mono (forall_mem_image.2 fun y j =>
    ⟨Submodule.subset_span ⟨y, j, rfl⟩, y, rfl, fun i => by exact_mod_cast t1 y j i⟩))⟩
  rw [← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.compatible_of_admissible a)).2, Datum2.sd, ← (al D M _ θ 𝒯 l.1 l.2.1 B _ x (L.compatible_of_admissible b)).2, ← (admissible_compatible_and_domain_eq a).2,
    ← (admissible_compatible_and_domain_eq b).2]
  exact (n1 _ _ _ (tensor2 _ _ _ θ 𝒯 B.model).1).2.2.2.1 _ _ (s.2 ⟨⟨_, b.2.1, ⟨x, b.1, b.2.2⟩, rfl⟩,
    i _ (orbit_is_invariant_family le_rfl _) ⟨γ, u, x, ⟨b.1, b.2.2⟩, rfl⟩⟩)
theorem coordinate_map_of_bracket_preserving (f : Fin D.n → Fin E.n) (monoElt : ∀ x y, (fun a => (ad E.L ℚ x *ᵥ y) (f a)) = ad D.L ℚ (fun a => x (f a)) *ᵥ fun a => y (f a))
    (m : ∀ z ∈ E.X, (fun a => z (f a)) ∈ D.X) (b : ScaleAtLeast65536 R) : ∃ α, ReducedFourVertexData R α ∧ SymplecticGrowth E D α 0 ∧ ∀ z, realMatrix α *ᵥ z + 0 = fun a => z (f a) := by
  have k : ∀ z : Vec2 E.n ℚ, (of fun a k => if f a = k then 1 else 0) *ᵥ z = fun a => z (f a) := fun z => funext fun a => by
    simp [mulVec, dotProduct]
  have k' : ∀ z, realMatrix (of fun a k => if f a = k then 1 else 0) *ᵥ z + 0 = fun a => z (f a) := fun z => funext fun a => by
    simp [realMatrix, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨_, fun a k => bounded_polynomial_root_of_idempotent b (by simp only [of_apply]; split_ifs <;> simp), ⟨fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, monoElt], ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩,
    fun z u => k' z ▸ m z u⟩, k'⟩
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(PrimeFiltrationFamily.bot_compatible (base_proof D)).2.1, zero_mem _⟩ : D.partner 0 ≤ ⊥) u), mulVec_zero]
theorem exists_bounded_double_domain (h : isBoundedDatum D R) : ∃ (E : Datum2) (e : Fin D.n ⊕ Fin D.n ≃ Fin E.n), IsProductDatum e ∧ isBoundedDatum E (R + R) := by
  have a := is_bounded_datum_mono h (le_self_add (b := R))
  refine ⟨TranscendenceData.prodDatum D D, TranscendenceData.hIdem4 _ _, ⟨fun _ _ x x' => TranscendenceData.ad_concat x x', TranscendenceData.concat_mem_domain_iff, rfl⟩, a.1, ⟨add_le_add h.2.1.1 h.2.1.1, fun i j k => ?_⟩,
    fun ⟨i, _⟩ => ?_⟩ <;> obtain ⟨i, rfl⟩ := (TranscendenceData.hIdem4 D.n D.n).surjective i
  · obtain ⟨j, rfl⟩ := (TranscendenceData.hIdem4 D.n D.n).surjective j
    obtain ⟨k, rfl⟩ := (TranscendenceData.hIdem4 D.n D.n).surjective k
    have z : |(0 : ℤ)| ≤ (R + R : ℕ) := Int.natCast_nonneg _
    change |TranscendenceData.hJT (α := SquareMatrix (D.n + D.n) ℤ) _ _ _ _ _| ≤ _
    rw [TranscendenceData.concat_apply_equiv]
    rcases i with i | i <;> refine (congrArg abs (TranscendenceData.block_diag_apply_equiv _ j k)).trans_le ?_ <;> rcases j with j | j <;> rcases k with k | k <;>
      first | exact z | exact a.2.1.2 i j k
  · change flagWeightsSatisfy _ (TranscendenceData.hJT _ _ (TranscendenceData.hIdem4 D.n D.n i))
    rw [TranscendenceData.concat_apply_equiv]
    rcases i with i | i <;> exact a.2.2 (i, ())
theorem den (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hInvExt : BoundedDenominator) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : IsProductDatum e) (sd : isBoundedDatum E R) {x} {φ : SquareMatrix D.n ℚ}
    (p : ∀ a ∈ D.partner x, ∀ b ∈ D.partner x, φ *ᵥ (ad D.L ℚ a *ᵥ b) = ad D.L ℚ (φ *ᵥ a) *ᵥ (φ *ᵥ b)) (z : hJT e x (realMatrix φ *ᵥ x) ∈ E.X) {α β Y}
    (g : pair2 e α β ∈ E.level2 M) (t : SpannedByBounded (E.partner (act2 (pair2 e α β) (hJT e x (realMatrix φ *ᵥ x)))) Y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (Y + 2) ^ A 9 R ∧ ∀ a, matrixCentralizer a ∈ D.partner x → ∃ b, (N : ℚ) • φ *ᵥ matrixCentralizer a = matrixCentralizer b := by
  have i := L.admissible_minimal_subspace ((concat_mem_domain_iff h _ _).1 z).1
  have q : ∀ ψ : ℝ →ₗ[ℚ] ℚ, hJT e (ψ ∘ x) (φ *ᵥ (ψ ∘ x)) = ψ ∘ hJT e x (realMatrix φ *ᵥ x) := fun ψ =>
    (congrArg (hJT e _) (L.functional_comp_realMatrix_mulVec ψ φ x).symm).trans (map_concat_comp x _ ψ).symm
  have r := fun a w a' w' => (congrArg (hJT e (ad D.L ℚ a *ᵥ a')) (p a w a' w')).trans (ad_concat_mulVec h _ _ _ _).symm
  rw [← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, (map_arithmeticAction2 E E _ _ _ ((lv E 1).2 _ (isAut_unipotent_real lv g)) (PrimeFiltrationFamily.bot_compatible z)).2.2.2.1] at t
  have hPartnerLe : E.partner (hJT e x (realMatrix φ *ᵥ x)) ≤ (D.partner x).map ((concatLinear ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le ⟨by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, i.2.1 a w a' w', r a w a' w'⟩, L.mem_real_span_iff_rho_add_central.2 fun ψ => ⟨_, L.mem_real_span_iff_rho_add_central.1 i.2.2 ψ, q ψ⟩⟩
  have hPartnerLeInf : D.partner x ≤ D.partner x ⊓ (E.partner (hJT e x (realMatrix φ *ᵥ x))).comap ((concatLinear ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := sInf_le
    ⟨fun a w a' w' => ⟨i.2.1 a w.1 a' w'.1, (congrArg (· ∈ E.partner _) (r a w.1 a' w'.1)).mpr ((L.admissible_minimal_subspace z).2.1 _ w.2 _ w'.2)⟩,
      L.mem_real_span_iff_rho_add_central.2 fun ψ => ⟨L.mem_real_span_iff_rho_add_central.1 i.2.2 ψ, (congrArg (· ∈ E.partner _) (q ψ)).mpr (L.mem_real_span_iff_rho_add_central.1 (L.admissible_minimal_subspace z).2.2 ψ)⟩⟩
  have hPairMulVec : ∀ a b, castMap2 (pair2 e α β) *ᵥ hJT e a b = hJT e (castMap2 α *ᵥ a) (castMap2 β *ᵥ b) := fun a b => by rw [castMap2, pair_map_intCast, block_diag_mulVec_concat]; rfl
  have hInvMulVecCancel : ∀ (γ : IntGL D.n) a, castMap2 γ⁻¹ *ᵥ castMap2 γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show castMap2 γ⁻¹ * castMap2 γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  obtain ⟨N, n0, n1, hSpec⟩ := hInvExt D D E e h R sd.1 sd.2.1.1 _ _ t fun b ⟨w, hWidthBound, hDistLe⟩ => by
    obtain ⟨a, -, rfl⟩ := hPartnerLe hWidthBound
    obtain ⟨hyFirst, y2⟩ := (concat_inj_iff _ _ _ _).1 ((hPairMulVec a (φ *ᵥ a)).symm.trans hDistLe)
    rw [← y2, ← hInvMulVecCancel α a, hyFirst, mulVec_zero, mulVec_zero, mulVec_zero]
  refine ⟨N, n0, n1, fun a w => ?_⟩
  obtain ⟨f, hDimSplit⟩ := hSpec (α.1 *ᵥ a) (castMap2 β *ᵥ φ *ᵥ matrixCentralizer a) ⟨_, (hPartnerLeInf w).2, (hPairMulVec (matrixCentralizer a) _).trans (congrArg (hJT e · _) (PrimeFiltrationFamily.int_cast_mulVec_rat _ a).symm)⟩
  exact ⟨β⁻¹.1 *ᵥ f, by rw [PrimeFiltrationFamily.int_cast_mulVec_rat, ← hDimSplit, mulVec_smul]; exact congrArg _ (hInvMulVecCancel β _).symm⟩

end PureShimuraBounds2.G
