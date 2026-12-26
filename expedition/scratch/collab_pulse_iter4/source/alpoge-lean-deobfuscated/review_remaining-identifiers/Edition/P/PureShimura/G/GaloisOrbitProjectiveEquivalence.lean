/- Reading edition
Develops projective equivalence of coordinate vectors, its symmetry and transitivity, and
links bounded Galois orbit duplication to field-of-definition degree, giving uniform
translates and integral conjugates for form coordinates.
-/

import P.PureShimura.P.ProductDecompositionOfPeriodData
import P.PureShimura.P.PartnerHeightAndEmbeddingStatements
import P.PureShimura.C.CellProjectionsAndSlTwoFrames

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup MvPolynomial
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (BoundedAlgebraicDegree GaloisRelated)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)

section
variable {ι : Type} {x y z : ι → ℂ} {d : ℕ} {σ : ℂ ≃+* ℂ}
theorem orthogonal_symm (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem orthogonal_trans (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem proportional_of_cross_products_eq (x0 : x ≠ 0) (hyPos : y ≠ 0) (h : ∀ i j, x i * y j = x j * y i) : NonzeroScalarProportional x y := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  have e : y = (y i / x i) • x := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, ← h, mul_div_cancel_left₀ _ a]
  exact ⟨_, fun b => hyPos (by rw [e, b, zero_smul]), e⟩
def HasBoundedDuplicationModel (K : Set ℂ) (d : ℕ) (x : ι → ℂ) : Prop :=
  ∃ Q : Finset (ι → ℂ), Q.card ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∃ w ∈ Q, NonzeroScalarProportional (fun i => σ (x i)) w
theorem boundedDuplication_of_supportDegree {s : Set ℂ} (x0 : x ≠ 0) (h : BoundedAlgebraicDegree (Subfield.closure s) d x) : HasBoundedDuplicationModel s d x := by
  classical
  obtain ⟨L, _, l, m⟩ := h
  obtain ⟨j, a⟩ := Function.ne_iff.1 x0
  refine ⟨Finset.univ.image fun (φ : L →ₐ[Subfield.closure s] ℂ) i => φ ⟨_, m j i⟩,
    Finset.card_image_le.trans ((AlgHom.card _ L ℂ).le.trans l), fun σ k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨σ.toRingHom.comp L.val.toRingHom, fun r =>
        (Subfield.closure_le (t := RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ))).2 k r.2⟩),
      (σ (x j))⁻¹, inv_ne_zero ((map_ne_zero σ).2 a), funext fun i => ?_⟩⟩
  exact (map_div₀ σ _ _).trans (div_eq_inv_mul _ _)
variable [Fintype ι]
theorem exists_degree_le_encard_of_conjugates (a2 : Siegel2.F.GaloisTransitivity) (s : Finset ℂ) (x0 : x ≠ 0) {R : Set (ι → ℂ)} (r : R.Countable)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ w ∈ R, NonzeroScalarProportional (fun i => σ (x i)) w) :
    ∃ d, BoundedAlgebraicDegree (Subfield.closure (s : Set ℂ)) d x ∧ (d : ℕ∞) ≤ R.encard := by
  obtain ⟨-, b, c⟩ := a2 (Subfield.closure (s : Set ℂ)) (Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨d, τ, c1, -, c2, hRatioSpec⟩ := c ι x x0 fun i j => b _ ((r.image fun w => w j / w i).mono fun _ ⟨σ, k, e⟩ => by
    obtain ⟨_, u, t, t0, rfl⟩ := h σ fun z m => k z (Subfield.subset_closure m)
    exact ⟨_, u, (mul_div_mul_left _ _ t0).trans (e.trans (map_div₀ σ _ _)).symm⟩)
  choose w u k using fun i => h (τ i) fun z m => c1 i z (Subfield.subset_closure m)
  refine ⟨d, c2, ?_⟩
  simpa using encard_le_encard_of_injOn (s := univ) (f := w) (fun i _ => u i)
    fun i _ j _ e => hRatioSpec i j (orthogonal_trans (k i) (orthogonal_symm (e ▸ k j)))
theorem supportDegree_of_boundedDuplication (a2 : Siegel2.F.GaloisTransitivity) {s : Finset ℂ} (x0 : x ≠ 0) (h : HasBoundedDuplicationModel s d x) : BoundedAlgebraicDegree (Subfield.closure (s : Set ℂ)) d x := by
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨e, ⟨L, a, b, c⟩, l⟩ := exists_degree_le_encard_of_conjugates a2 s x0 Q.countable_toSet h
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at l
  exact ⟨L, a, b.trans (l.trans q), c⟩
theorem exists_uniform_annihilator_of_finite {T : Type} [Finite T] (H : Submodule ℂ (ι → ℂ)) (w : T → ι → ℂ) (h : ∀ a ∈ H, ∃ t, ∑ i, a i * w t i = 0) :
    ∃ t, ∀ a ∈ H, ∑ i, a i * w t i = 0 :=
  (Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun t => (LinearMap.ker (Fintype.linearCombination ℂ (w t))).comap H.subtype)
    (eq_univ_of_forall fun a => mem_iUnion.2 (h a a.2))).imp fun _ e a u => e.ge (x := ⟨a, u⟩) trivial
end
theorem exists_finite_coset_representatives2 {G : Type} [Group G] {Λ H : Subgroup G} (f : (Λ.subgroupOf H).FiniteIndex) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ ∀ γ ∈ H, ∃ t ∈ T, ∃ s ∈ Λ, γ = s * t := by
  refine ⟨(finite_range fun a : H ⧸ Λ.subgroupOf H => a.out⁻¹.1).toFinset, fun t u => ?_, fun γ g => ?_⟩
  · obtain ⟨a, rfl⟩ := (Finite.mem_toFinset _).1 u
    exact a.out⁻¹.2
  · obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf H) ⟨γ, g⟩⁻¹
    exact ⟨_, (Finite.mem_toFinset _).2 ⟨_, congrArg (fun a : H => a⁻¹.1) e⟩, ρ.1.1, ρ.2, by simp⟩
theorem rowSpans_map_bound {n : ℕ} {U : RationalSubspace n} {X H : ℕ} (h : SpannedByBounded U X) {γ : IntGL n} (b : ∀ i j, |γ.1 i j| ≤ H) :
    SpannedByBounded (U.map (castMap2 γ).mulVecLin) (n * (H * X)) := Submodule.map_le_iff_le_comap.2 (HeightBoundedSubspaces.indicator2 h fun a m c =>
  Submodule.subset_span ⟨⟨_, m, rfl⟩, γ.1 *ᵥ a, (PrimeFiltrationFamily.int_cast_mulVec_rat _ a).symm, fun i => HeightBoundedSubspaces.rowSchedule (b i) c⟩)

variable {D : Datum2} {Γ Λ : Subgroup (IntGL D.n)} {ι κ : Type} [Fintype ι] [Fintype κ] {u : Vec2 D.n ℝ → ι → ℂ} {k : ℕ}
  {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (v : Environment)
include v
theorem partner_arithmeticAction {γ} (g : γ ∈ D.level2 1) {y} (m : y ∈ D.X) : D.partner (act2 γ y) = (D.partner y).map (castMap2 γ).mulVecLin := by
  have := (v.map_arithmeticAction2 D D _ _ y ((v.lv D 1).2 γ (isAut_unipotent_real v.lv g)) (bot_compatible m).1).2.2.2.1
  rwa [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at this
theorem exists_uniform_translate_vanishing (f : IntegralOverCoordinates D 3 Λ) (l : ∀ i, AutomorphyHypothesis D Λ k fun y => u y i) {y} (m : y ∈ D.X) (H : Submodule ℂ (ι → ℂ))
    (h : ∀ a ∈ H, ∃ γ ∈ D.level2 3, ∑ i, a i * u (act2 γ y) i = 0) : ∃ γ ∈ D.level2 3, ∀ a ∈ H, ∑ i, a i * u (act2 γ y) i = 0 := by
  obtain ⟨T, t, r⟩ := exists_finite_coset_representatives2 f.2
  obtain ⟨γ, e⟩ := exists_uniform_annihilator_of_finite H (fun t : T => u (act2 t.1 y)) fun a w => by
    obtain ⟨γ, g, e⟩ := h a w
    obtain ⟨β, b, s, c, rfl⟩ := r γ g
    have o := arithmeticAction_mem_of_terms v.lv (t β b) m
    simp only [arithmeticAction_mul_apply, fun i => l i s c _ o, mul_left_comm (a _), ← Finset.mul_sum] at e
    exact ⟨⟨β, b⟩, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _
      (((v.nu D).2 _ le_rfl).automorphyFactor_ne_zero ⟨s, mem_level_one_of_isAut v.lv (isAut_unipotent_real v.lv (f.1 c))⟩ o))⟩
  exact ⟨_, t _ γ.2, e⟩
variable (hProd5 : GaloisEquivThetaRatios) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) (c : SeparatingFamily D Γ k u)
include hProd5 ar c
theorem exists_finset_conjugate_orthogonal (B : D.Base 3 θ 𝒯) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∀ p p', GaloisRelated D.X θ σ p p' →
    ∃ γ ∈ D.level2 3, NonzeroScalarProportional (fun i => σ (u p i)) (u (act2 γ p')) := by
  classical
  obtain ⟨-, Λ, le, -, f, -⟩ := (v.finiteIndex D).2 Γ ar
  have l : ∀ i, AutomorphyHypothesis D Λ k fun y => u y i := fun i γ g => (c.hFinMod i).2 γ (le g)
  obtain ⟨N, h⟩ := hProd5 D 3 κ θ 𝒯 three_pos dvd_rfl B Λ k f
  obtain ⟨P, p1, p2⟩ := h ι (fun i y => u y i) fun i => ⟨(c.hFinMod i).1, l i⟩
  refine ⟨P.support.biUnion fun m => (P.coeff m).coeffs, fun σ fx p p' ⟨m, m', t, _, e⟩ => ?_⟩
  have q : map (eval (θ p')) P = t ^ N • map σ.toRingHom (map (eval (θ p)) P) := MvPolynomial.ext _ _ fun j => by
    rw [coeff_smul, coeff_map, coeff_map, coeff_map, e, eval_smul_of_isHomogeneous11 (p1 j), map_eval,
      show map σ.toRingHom (P.coeff j) = P.coeff j from MvPolynomial.ext _ _ fun i => (coeff_map _ _ _).trans ?_]
    · rfl
    · by_cases z : (P.coeff j).coeff i = 0
      · rw [z, map_zero]
      · exact fx _ (Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 fun o => z (by simp [o]), coeff_mem_coeffs i z⟩)
  obtain ⟨γ, g, o⟩ := exists_uniform_translate_vanishing v f l m' (LinearMap.ker (Fintype.linearCombination ℂ fun i => σ (u p i))) fun a w => (p2 a p' m').1 (by
    have := (p2 (fun i => σ.symm (a i)) p m).2 ⟨1, one_mem _, σ.injective (by
      simpa [arithmeticAction_one_apply, Fintype.linearCombination_apply] using w)⟩
    rw [q, smul_eval, show a = σ.toRingHom ∘ fun i => σ.symm (a i) from funext fun i => (σ.apply_symm_apply _).symm,
      ← map_eval, this, map_zero, mul_zero])
  refine ⟨γ, g, proportional_of_cross_products_eq (fun z => c.ne p m (funext fun i => (map_eq_zero σ).1 (congrFun z i))) (c.ne _ (arithmeticAction_mem_of_terms v.lv g m'))
    fun i j => sub_eq_zero.1 ?_⟩
  have := o (Pi.single j (σ (u p i)) - Pi.single i (σ (u p j))) (by simp [mul_comm])
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using this
theorem exists_finite_field_of_definition3 (S : Scheme2) : ∃ s : Finset ℂ, ∀ p ∈ D.X, D.sd p = 0 → ∃ d, BoundedAlgebraicDegree (Subfield.closure (s : Set ℂ)) d (u p) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  obtain ⟨s, h⟩ := exists_finset_conjugate_orthogonal v hProd5 ar c B
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  refine ⟨insert ((S.C D).ζ 3) s, fun p m z => (exists_degree_le_encard_of_conjugates v.a2 _ (c.ne p m) (((v.hSpecialDensity D).1.prod countable_univ).image
    fun q : _ × IntGL D.n => u (act2 q.2 q.1)) fun σ fx => ?_).imp fun _ => And.left⟩
  obtain ⟨p', a, b⟩ := (v.spec S D).is_galois_of_algebraic_alg_closed σ (fx _ (Finset.mem_insert_self _ _)) p m
  obtain ⟨γ, -, o⟩ := h σ (fun z w => fx z (Finset.mem_insert_of_mem w)) p p' a
  rw [(t p m).2.1, (t p' a.2.1).2.1, z] at b
  exact ⟨_, ⟨(p', γ), ⟨((v.hSpecialDensity D).2.1 p' a.2.1).2 b, trivial⟩, rfl⟩, o⟩
theorem is_galois_of_algebraic_alg_closed (ms : PartnerRowSpanBound) {S : Scheme2} (hcLe2 : torsionLevelFromThreeBounds S) (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ D.X, HasBoundedDuplicationModel s d (u p) →
    ∃ γ ∈ Γ, SpannedByBounded (D.partner (act2 γ p)) ((d + 2) ^ e) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t0 := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  have a := arithmeticFamilyModel_of_base v B
  obtain ⟨s₁, h⟩ := exists_finset_conjugate_orthogonal v hProd5 ar c B
  obtain ⟨g1, Λ, le, f1, f, -⟩ := (v.finiteIndex D).2 Γ ar
  obtain ⟨R, r1, r2⟩ := exists_finite_coset_representatives2 (Λ := Λ) (H := Γ) ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right g1 z)⟩
  obtain ⟨c₁, k₁, hcLe2⟩ := v.transpose_mul_killingForm_comm _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (hcLe2 D) (insert ((S.C D).ζ 3) (s ∪ s₁))
  obtain ⟨c₀, PP, c0, re⟩ := v.re D
  choose C smul_of_isIntegral using fun P => EffectiveHeightBounds4.exists_cell_projection_bound v.smul_of_isIntegral (D := D) P c0
  obtain ⟨m, ms⟩ := ms D
  obtain ⟨-, T, t1, t2⟩ := ar
  obtain ⟨H, hH⟩ := ((t1.prod finite_univ).image fun q : _ × Fin D.n × Fin D.n => (q.1⁻¹.1 q.2.1 q.2.2).natAbs).bddAbove
  obtain ⟨e, he⟩ := HeightBoundedSubspaces.exists_eval_le_pow (.C D.n * (.C H * (.C (PP.sup C) * (.C c₁ * (.X * .C R.card) ^ k₁) ^ 2 + .C 2) ^ m))
  refine ⟨e, fun d p i ⟨Q, hCardQLe, hQCover⟩ => ?_⟩
  obtain ⟨N, n1, hNSpec⟩ := hcLe2 (d * R.card) p i (supportDegree_of_boundedDuplication v.a2 (B.model.ne p i) ⟨(Q ×ˢ R).image fun w =>
    (S.C D).θ 3 (act2 w.2 (Classical.epsilon fun z => z ∈ D.X ∧ NonzeroScalarProportional w.1 (u z))), Finset.card_image_le.trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ hCardQLe)), fun σ fx => by
    obtain ⟨p', b, -⟩ := (v.spec S D).is_galois_of_algebraic_alg_closed σ (fx _ (by simp)) p i
    obtain ⟨γ, g, o⟩ := h σ (fun z w => fx z (by simp [w])) p p' b
    obtain ⟨w, hWMemQ, hWRelation⟩ := hQCover σ fun z w => fx z (by simp [w])
    have o' := orthogonal_trans (orthogonal_symm hWRelation) o
    obtain ⟨hChoiceMemX, hChoiceProportional⟩ := Classical.epsilon_spec (p := fun z => z ∈ D.X ∧ NonzeroScalarProportional w (u z)) ⟨_, arithmeticAction_mem_of_terms v.lv g b.2.1, o'⟩
    obtain ⟨β, j, _, rfl, y⟩ := c.sep _ hChoiceMemX _ (arithmeticAction_mem_of_terms v.lv g b.2.1) (orthogonal_trans (orthogonal_symm hChoiceProportional) o')
    obtain ⟨t, hTMemR, l, hLSpec, rfl⟩ := r2 β j
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hWMemQ hTMemR), orthogonal_trans b.2.2
      ((B.sep _ b.2.1 _ (arithmeticAction_mem_of_terms v.lv (g1 (r1 t hTMemR)) hChoiceMemX)).2 ⟨_, mul_mem (inv_mem (f.1 hLSpec)) g,
        ((arithmeticAction_mul_apply _ _ _).trans ((congrArg (act2 l⁻¹) (y.trans (arithmeticAction_mul_apply _ _ _))).trans (arithmetic_action_inv_apply2 _ _))).symm⟩)⟩⟩)
  obtain ⟨δ, g, P, j, r⟩ := re p i
  have o := t0 _ r.1
  have cl := fun S s => ((a.snd v).1 S s).1
  obtain ⟨U, u1, hLeMul, hUSpec⟩ := (o.2.2 N).1 ((o.1.2 ⟨(t0 p i).1.1.1, a.inv2 (cl _ (t0 p i).1.1.1) g (t0 p i).1.1.2⟩).antisymm
    ((t0 p i).1.2 ⟨o.1.1.1, (congrArg (· ∈ _) (arithmetic_action_inv_apply2 δ p)).mp (a.inv2 (cl _ o.1.1.1) (inv_mem g) o.1.1.2)⟩) ▸ hNSpec)
  obtain ⟨t, w, y⟩ := t2 δ (isAut_unipotent_real v.lv g)
  refine ⟨_, y, ?_⟩
  rw [arithmeticAction_mul_apply, partner_arithmeticAction v (by simpa using mul_mem (g1 y) (inv_mem (a.g1 g))) r.1]
  refine HeightBoundedSubspaces.mono (rowSpans_map_bound (H := H) (ms U _ _ u1 hLeMul.le (smul_of_isIntegral P U _ N r (L.compatible_of_admissible u1) hUSpec).1) fun i j =>
    (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (hH ⟨(t, i, j), ⟨w, trivial⟩, rfl⟩))) (le_trans ?_ (he d))
  have := Finset.le_sup (f := C) j
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

end PureShimura2.FiniteCoords
