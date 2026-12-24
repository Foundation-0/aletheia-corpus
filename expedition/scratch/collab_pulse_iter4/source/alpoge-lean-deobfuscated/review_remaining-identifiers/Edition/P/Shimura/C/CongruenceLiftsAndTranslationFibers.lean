/- Reading edition
Constructs a subgroup of compatible congruence lifts and characterizes the relevant fiber
of the embedding by translations in the complex span of the unipotent directions.
-/

import P.Shimura.I.IntegralLiftsOfAutomorphisms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S
open Siegel2 (SymplecticIndex IsInfinitesimallySymplectic MatrixFamily hcLe2 intToRat SubFamily EventuallyOnPositiveMultiples)
open MixedShimura2 (e3 tau2 FixesLowVectors IsLowFixingSymplectic)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)

theorem exists_finite_representatives_of_finite_map {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem inv_mul_congruent_of_reduction_eq {N : ℕ} {γ γ' : IntGL n} (h : hgZero2 (ZMod N) γ = hgZero2 (ZMod N) γ') : sameValueAt N (γ⁻¹ * γ').1 1 := fun i j => by
  have := cast_integral_matrix_mul (R := ZMod N) γ⁻¹ γ'
  rw [← h, (cast_integral_matrix_inv_products γ).2, ← cast_integral_matrix_one] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem isAut_inv_mul {γ γ' : IntGL n} (h : IsAut2 D μ₀ (γ.1.map Int.cast)) (h' : IsAut2 D μ₀ (γ'.1.map Int.cast)) :
    IsAut2 D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := cast_integral_matrix_inv_products (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from cast_integral_matrix_mul γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (harm.inv2 h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : SquareMatrix n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (hgZero2 ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def absoluteGaloisGroup2 (M : ℕ) : Subgroup (IntGL n) where
  carrier := {γ | ∃ β ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ ∈ B.D.level2 M, IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [rational_symplectic_mul, show castMap2 _ = _ from cast_integral_matrix_mul _ _, show castMap2 _ = _ from cast_integral_matrix_mul _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [rational_symplectic_one, show castMap2 _ = _ from cast_integral_matrix_one, show castMap2 _ = _ from cast_integral_matrix_one]; exact identity_intertwines e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.inv2 (rational_symplectic_mul_inv β).2 (rational_matrix_mul_inv δ).2 (rational_matrix_mul_inv _).1⟩
variable (a : OptimalSubvarietyInputs) (h₀ : μ₀ ∈ periodPoints2 D)
include a
theorem mem_fiber_iff_span_translation (m : μ ∈ hermitianDomain2 D μ₀) {z} : z ∈ MixedDatum.pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)), μ + s ∈ hermitianDomain2 D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := sigma_coordinates e m
  have k : ∀ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)), hqMem3 ℂ e.α *ᵥ (I • (μ + s)) = permutationTags (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, alpha_vanishes_on_grade_two e (span_u_mem_grade_two o), add_zero]
  constructor
  · rintro ⟨⟨hFirstMem, hSpanMem⟩, -, hThirdMem⟩
    obtain ⟨s, o, hs⟩ := (degree_block_eq_mapped_span e).le hSpanMem
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have hSndEq : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.flipFirstBlock z - B.flipFirstBlock (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) hThirdMem
      simpa [MixedDatum.flipFirstBlock, LinearGroup.prob, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (sigma_eq_iff_coordinates e).2 ⟨⟨hFirstMem, hSndEq ▸ x.2⟩, by rw [k _ o, hSndEq], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := sigma_coordinates e m'
    have w : (e.σ (μ + s)).1 ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (degree_block_eq_mapped_span e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.hMatrixInput g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.hyPolar.1).2.2.2.subset w
    refine ⟨w, (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [MixedDatum.flipFirstBlock, MixedDatum.flipFirstBlock, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show tau2 (e.σ (μ + s)).1 = tau2 (e.σ μ).1 by rw [hS]; ext; simp [tau2, MixedShimura2.idempotent_combination_mul], sub_self]
    exact zero_mem _
theorem group_compatibility_of_lifts (x : LieAndAnalyticInputs) : compatibleLevelsExist := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine eventually_mono (eventually_and2 (a.b.frobBase g) (dual_apply_sum_mul_eval e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.hMLeB2 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ MixedShimura2.degree_closure_realization g r M → FixesLowVectors β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, ∀ β ∈ MixedShimura2.degree_closure_realization g r M, ∀ δ ∈ B.D.level2 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.hLiftCongr β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := exists_column_splitting e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.hLiftCongr β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, e.σ μ' ∈ MixedDatum.levelOrbit M {e.σ μ} ↔ ∃ γ ∈ absoluteGaloisGroup2 e M, μ' = hqMem3 ℂ (castMap2 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.hOptimalInput g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.hLTwo _).1]
        rw [← ((a.l.hMFourth g r _ (sigma_coordinates e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (rational_symplectic_mul_inv β).2, ((a.G.f.hLTwo _).2.2.1 _).1])
        (by simp only [w, act2]; rw [mulVec_mulVec, (cast_integral_matrix_inv_products δ).2, one_mulVec]))
      have := R.mul R'
      rw [(rational_symplectic_mul_inv β).1, (rational_matrix_mul_inv δ).1] at this
      obtain ⟨γ, rfl⟩ := exists_intGL_of_integral_inverse i i' this.one2
      have v := R.sigma_equivariant a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, sigma_injective_on_domain e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.sigma_equivariant a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨absoluteGaloisGroup2 e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.isAut_unipotent_real a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := exists_finite_representatives_of_finite_map (Q := fun γ => ∃ (β : SubFamily (g + r)) (δ : IntGL B.D.n), FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧
      IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)) (fun γ _ => hgZero2 (ZMod N) γ) fun γ i γ' i' h => l _ (isAut_inv_mul i i') (by simpa using isAut_inv_mul i' i) (inv_mul_congruent_of_reduction_eq h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 hStep16 using fun (γ : IntGL n) (h : ∃ (β : SubFamily (g + r)) (δ : IntGL B.D.n), FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧
      IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := exists_finite_representatives_of_finite_map (Q := (· ∈ absoluteGaloisGroup2 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), hgZero2 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, inv_mul_congruent_of_reduction_eq (congrArg Prod.snd h)⟩, by
        rw [rational_symplectic_mul, show castMap2 _ = _ from cast_integral_matrix_mul _ _, show castMap2 _ = _ from cast_integral_matrix_mul _ _]
        exact ((hStep16 γ i).inv2 (rational_symplectic_mul_inv _).2 (rational_matrix_mul_inv _).2 (rational_matrix_mul_inv _).1).mul (hStep16 γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [cast_rational_matrix_eq_int_cast]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [ad_zero, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      ad_zero, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (mem_fiber_iff_span_translation e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, one_add_ad_acts_by_translation e a m h₀ (span_u_mem_grade_two o), ← cast_rational_matrix_eq_int_cast]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, one_add_ad_acts_by_translation e a m h₀ (span_u_mem_grade_two o), ← cast_rational_matrix_eq_int_cast] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.sigma_equivariant a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← ratCastMatrix_mul2, (rational_matrix_mul_inv γ).2, ratCastMatrix_one, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (mem_fiber_iff_span_translation e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end MixedShimura3.ProjectiveVarieties2
