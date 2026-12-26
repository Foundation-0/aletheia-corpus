/- Reading edition
Shows homogeneous polynomials expand as sums of monomials, theta bases are stable under
taking powers and restrictions, and builds theta bases on product domains from bases on
factors.
-/

import P.PureShimura.Z.ZariskiClosureOfThetaImages

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.LinearGroup.ThetaProductConstruction
open Matrix Complex Set Filter Topology MvPolynomial Metric PureShimura2.HasLocalProductExpansion
open Siegel2 (NonzeroScalarProportional)
variable {D D' E : Datum2} {κ κ' : Type} {M k j : ℕ} {Λ : Subgroup (IntGL D.n)} {Λ' : Subgroup (IntGL D'.n)}

theorem binaryEquiv [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (a : ι → Fin j → κ), ∀ x, eval x P = ∑ i, c i * ∏ l, x (a i l) := by
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, fun x => ?_⟩
  rw [eval_eq', ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => congrArg _ (((e d).symm.prod_comp fun p => x p.1).trans ?_).symm
  simp [Fintype.prod_sigma]
theorem exists_homogeneous_form2 {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin j → κ) : ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous j ∧
    ∀ x, eval x H = ∑ i, c i * ∏ l, x (a i l) :=
  ⟨∑ i, C (c i) * ∏ l, X (a i l), IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => X (a i l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _) _,
    fun x => by simp⟩
theorem pow_bound_le_counting_bound [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨ι, _, c, a, e⟩ := binaryEquiv h
  refine ⟨∑ i, ‖c i‖ + 1, by positivity, fun x => ?_⟩
  rw [e, add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left ((show ∏ l, ‖x (a i l)‖ ≤ ∏ _l : Fin j, ‖x‖ by
    gcongr with l; exact norm_le_pi_norm x _).trans_eq (by simp)) (norm_nonneg _)
theorem hMax2 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem mem_roots_map_of_eval_eq_zero {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (exists_injective_family_of_distinct_fibers : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 exists_injective_family_of_distinct_fibers (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem coordWeight {ε A B p q C : ℝ} (c0 : 0 < C) (exists_injective_family_of_distinct_fibers : 0 < B) (p0 : 0 ≤ p) (h : ε * (A * B) ≤ p * q) (hq : q ≤ C * B) :
    ε / C * A ≤ p := by
  rw [div_mul_eq_mul_div, div_le_iff₀ c0]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hq p0]) exists_injective_family_of_distinct_fibers
theorem proportional_of_mul_eq_mul {x y : κ → ℂ} {g g' s : ℂ} (x0 : x ≠ 0) (hStepAux5 : g ≠ 0) (s0 : s ≠ 0) (h : ∀ i, y i * g' = s * (x i * g)) :
    NonzeroScalarProportional x y := by
  have : g' ≠ 0 := fun z => x0 (_root_.funext fun i => by simpa [z, s0, hStepAux5] using (h i).symm)
  refine ⟨s * g / g', div_ne_zero (mul_ne_zero s0 hStepAux5) this, _root_.funext fun i => ?_⟩
  show y i = s * g / g' * x i
  rw [div_mul_eq_mul_div, eq_div_iff this, h]
  ring
theorem denominator_mul_inv_height_pow_le {f : ℂ → κ → ℂ} (g : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ g 0)
    (hStepAux5 : g 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * g t) 0 = s * (f 0 i * g 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv g 0 / g 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * g 0 + f 0 i * deriv g 0 = s * (f 0 i * g 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ hStepAux5 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv g 0) hStepAux5
theorem differentiable_comp_curve {y f} (a : D.LocalModelGrowth y) (h : D.IsHolomorphicAtIdentity f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem intCast_mulVec_eq {e : ℕ} (x : κ → ℂ) (i c : κ) : ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * x c ^ e := by
  simp [Fin.prod_univ_succ]

variable [Fintype κ] [Fintype κ'] {θ : Vec2 D.n ℝ → κ → ℂ} {θ' : Vec2 D'.n ℝ → κ' → ℂ}
theorem pow_product (B : ThetaBaseData D M Λ k θ) {e : ℕ} (e0 : 0 < e) : ThetaBaseData D M Λ (k * e) fun x (I : Fin e → κ) => ∏ l, θ x (I l) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 e0
  obtain ⟨hK6, m0, base_ad_cube_mul_vec, mm, coordForm⟩ := B.coordForm
  refine ⟨⟨mul_pos hK6 e0, m0, base_ad_cube_mul_vec, mm, fun I => ⟨prod_mem_subring (R := hFinMod D) fun l _ => (coordForm (I l)).1, fun γ g y v => ?_⟩⟩,
    fun y u y' v ⟨s, s0, h⟩ => ?_, fun y a s h => ?_, fun x u => ?_⟩
  · have l : ∀ i, θ (act2 γ y) i = _ * θ y i := fun i => (coordForm i).2 γ g y v
    simp only [l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · obtain ⟨c, c0, -⟩ := hMax2 (hNE B u)
    exact B.sep y u y' v (proportional_of_mul_eq_mul (hNE B u) (pow_ne_zero e c0) s0 fun i => (intCast_mulVec_eq _ i c).symm.trans
      ((congrFun h (Fin.cons i fun _ => c)).trans (congrArg (s * ·) (intCast_mulVec_eq _ i c))))
  · obtain ⟨c, c0, -⟩ := hMax2 (hNE B (a.2.1 0 (mem_ball_self one_pos)))
    exact B.theta_tangent_eq_zero_of_proportional y a _ (denominator_mul_inv_height_pow_le (fun t => θ (y t) c ^ e) (fun i => differentiable_comp_curve a (coordForm i).1.1) ((differentiable_comp_curve a (coordForm c).1.1).pow e)
      (pow_ne_zero e c0) fun i => by simpa only [intCast_mulVec_eq] using h (Fin.cons i fun _ => c))
  obtain ⟨j, h, hJCastNonneg, h1, h2, h3⟩ := B.boundedCoannihilator x u
  obtain ⟨ι, _, c, a, n⟩ := binaryEquiv h1
  obtain ⟨H, H1, H2⟩ := exists_homogeneous_form2 (fun I : Fin (e + 1) → ι => ∏ r, c (I r)) fun I l r => a (I r) l
  have MinpolyLiftBound : ∀ x : κ → ℂ, eval (fun I => ∏ l, x (I l)) H = eval x h ^ (e + 1) := fun x => by
    rw [H2, n, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  refine ⟨j, H, hJCastNonneg, H1, (MinpolyLiftBound _).trans_ne (pow_ne_zero _ h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w _ => b.2.2 y v (mem_roots_map_of_eval_eq_zero e0.ne' ε0 (by positivity) (norm_nonneg _) ?_) (hNE B v)⟩⟩
  obtain ⟨c, -, c1⟩ := hMax2 (hNE B v)
  rw [← norm_pow (eval _ _), ← MinpolyLiftBound, pow_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) ε0.le) w
  exact (pow_le_pow_left₀ (norm_nonneg _) c1 _).trans (le_of_eq_of_le (by simp)
    (norm_le_pi_norm (fun I : Fin (e + 1) → κ => ∏ l, θ y (I l)) fun _ => c))
theorem scale2 (B : ThetaBaseData D M Λ k θ) {x} (u : x ∈ D.X) : ∃ j, 0 < j ∧ ∀ n J, 0 < n → J = j * n → ∃ h : MvPolynomial κ ℂ,
    h.IsHomogeneous J ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X, ε * ‖θ y‖ ^ J ≤ ‖eval (θ y) h‖ → y ∈ orbitSet Λ K := by
  obtain ⟨j, h, hJCastNonneg, h1, h2, h3⟩ := B.boundedCoannihilator x u
  refine ⟨j, hJCastNonneg, ?_⟩
  rintro n _ n0 rfl
  exact ⟨h ^ n, h1.pow n, (map_pow _ h n).trans_ne (pow_ne_zero n h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w => b.2.2 y v (mem_roots_map_of_eval_eq_zero n0.ne' ε0 (by positivity) (norm_nonneg _)
      (by rwa [map_pow, norm_pow, pow_mul] at w)) (hNE B v)⟩⟩

def IsCoordinateProjection (E D : Datum2) (p : Fin D.n → Fin E.n) : Prop :=
  ∀ z ∈ E.X, (fun i => z (p i)) ∈ D.X ∧ (fun i => E.co E.y₀ z (p i)) = D.co D.y₀ fun i => z (p i)
theorem IsCoordinateProjection.hFinMod {p} (h : IsCoordinateProjection E D p) {f} (a : f ∈ D.polynomialGrowthFunctions) : (fun z => f fun i => z (p i)) ∈ hFinMod E :=
  let ⟨⟨φ, a1, a2⟩, C, k, a3⟩ := a
  ⟨⟨fun ξ => φ fun i => ξ (p i), a1.comp (differentiable_pi.2 fun i => differentiable_apply (p i)).differentiableOn
    (forall_mem_image.2 fun z u => ⟨_, (h z u).1, (h z u).2.symm⟩), fun z u => (a2 _ (h z u).1).trans
      (congrArg φ (h z u).2.symm)⟩, |C|, k, fun z u => (a3 _ (h z u).1).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (p i))) k) (by positivity) (abs_nonneg C))⟩
theorem IsCoordinateProjection.theta_tangent_eq_zero_of_proportional {p} (h : IsCoordinateProjection E D p) (B : ThetaBaseData D M Λ k θ) {z} (a : E.LocalModelGrowth z) {s : ℂ} (hd : ∀ i,
    deriv (fun t => θ (fun i => z t (p i)) i) 0 = s * θ (fun i => z 0 (p i)) i) (i) :
    deriv (fun t => E.co E.y₀ (z t) (p i)) 0 = 0 := by
  have e := fun i t u => congrFun (h _ (a.2.1 t u)).2 i
  by_cases c : ∃ t ∈ ball (0 : ℂ) 1, (fun i => z t (p i)) ≠ fun i => z 0 (p i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) (e i))).trans (B.theta_tangent_eq_zero_of_proportional (fun t i => z t (p i))
      ⟨fun j => (a.1 (p j)).congr fun t u => (e j t u).symm, fun t u => (h _ (a.2.1 t u)).1, c⟩ s hd i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => (e i t u).trans
      (congrArg (D.co D.y₀ · i) (by_contra fun n => c ⟨t, u, n⟩)))).trans (deriv_const 0 (D.co D.y₀ (fun i => z 0 (p i)) i))

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem baseChangePointMap_inl2 {R : Type} (x : Vec2 D.n R) (x' : Vec2 D'.n R) : (fun i => prob e x x' (e (.inl i))) = x :=
  _root_.funext fun i => by simp [prob]
theorem baseChangePointMap_inr2 {R : Type} (x : Vec2 D.n R) (x' : Vec2 D'.n R) : (fun i => prob e x x' (e (.inr i))) = x' :=
  _root_.funext fun i => by simp [prob]
theorem exists_paired_decomposition (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (z : Vec2 E.n ℝ) : ∃ x x', z = prob e x x' :=
  ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), _root_.funext (e.surjective.forall.2 (Sum.rec (fun i => by simp [prob])
    fun i => by simp [prob]))⟩
omit [Fintype κ] [Fintype κ'] in
theorem stateAt_baseChangePointMap (x x') : stateAt e θ θ' (prob e x x') = fun p => θ x p.1 * θ' x' p.2 := _root_.funext fun p => by
  rw [stateAt, baseChangePointMap_inl2, baseChangePointMap_inr2]
theorem shiftedVertexProduct_map_cast (R : Type) [CommRing R] (A : SquareMatrix D.n ℤ) (B : SquareMatrix D'.n ℤ) :
    (shiftedVertexProduct e A B).map (Int.cast : ℤ → R) = shiftedVertexProduct e (A.map Int.cast) (B.map Int.cast) := by
  simp [shiftedVertexProduct, submatrix_map, fromBlocks_map, ← submatrix_map, Matrix.map_zero _ Int.cast_zero]
theorem action_paired_block {γ : IntGL E.n} {a : IntGL D.n} {b : IntGL D'.n} (h : γ.1 = shiftedVertexProduct e a.1 b.1) (x x') :
    act2 γ (prob e x x') = prob e (act2 a x) (act2 b x') := by
  rw [act2, h, shiftedVertexProduct_map_cast, shiftedVertexProduct, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  exact congrArg (· ∘ e.symm) (congrArg₂ Sum.elim
    ((congrArg₂ (· + ·) (congrArg _ (baseChangePointMap_inl2 x x')) (zero_mulVec _)).trans (add_zero _))
    ((congrArg₂ (· + ·) (zero_mulVec _) (congrArg _ (baseChangePointMap_inr2 x x'))).trans (zero_add _)))
theorem blockProjectionMatrix (lp : productCompat) (p : IsProductDatum e) : (IsCoordinateProjection E D fun i => e (.inl i)) ∧ IsCoordinateProjection E D' fun i => e (.inr i) := by
  refine ⟨fun z u => ?_, fun z u => ?_⟩ <;> obtain ⟨x, x', rfl⟩ := exists_paired_decomposition e z <;> obtain ⟨a, b⟩ := (p.2.1 x x').1 u <;>
    simp only [((lp D D' E e p).2.2 x a x' b).1, baseChangePointMap_inl2, baseChangePointMap_inr2, a, b, and_self]
theorem group_compatibility_of_lifts (lp : productCompat) (p : IsProductDatum e) (base_ad_cube_mul_vec : 3 ∣ M) (f : IntegralOverCoordinates D M Λ) (f' : IntegralOverCoordinates D' M Λ') : ∃ G, IntegralOverCoordinates E M G ∧
    ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = shiftedVertexProduct e a.1 b.1 := by
  obtain ⟨l, c, -⟩ := lp D D' E e p
  choose g hg using c
  let φ : D.level2 M × D'.level2 M →* E.level2 M := MonoidHom.mk' (fun q => ⟨g q.1 q.2, (l M _ base_ad_cube_mul_vec).2 ⟨_, q.1.2, _, q.2.2, hg _ _⟩⟩)
    fun q q' => Subtype.ext (Units.ext (by simp [hg, shiftedVertexProduct, submatrix_mul_equiv, fromBlocks_multiply]))
  have s : Function.Surjective φ := fun γ => by
    obtain ⟨a, a1, b, b1, h⟩ := (l M γ.1 base_ad_cube_mul_vec).1 γ.2
    exact ⟨(⟨a, a1⟩, ⟨b, b1⟩), Subtype.ext (Units.ext ((hg a b).trans h.symm))⟩
  have : (((Λ.subgroupOf (D.level2 M)).prod (Λ'.subgroupOf (D'.level2 M))).map φ).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (by
      rw [Subgroup.index_prod]
      exact mul_ne_zero f.2.index_ne_zero f'.2.index_ne_zero) (Subgroup.index_map_dvd _ s)⟩
  refine ⟨(((Λ.subgroupOf (D.level2 M)).prod (Λ'.subgroupOf (D'.level2 M))).map φ).map (E.level2 M).subtype,
    ⟨Subgroup.map_subtype_le _, Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)⟩, fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨q, u, rfl⟩, rfl⟩
    exact ⟨_, u.1, _, u.2, hg _ _⟩
  · rintro ⟨a, a1, b, b1, h⟩
    exact ⟨_, ⟨(⟨a, f.1 a1⟩, ⟨b, f'.1 b1⟩), ⟨a1, b1⟩, rfl⟩, Units.ext ((hg a b).trans h.symm)⟩
theorem paired_mem_orbit_product (lp : productCompat) (p : IsProductDatum e) {G} (l : ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = shiftedVertexProduct e a.1 b.1) {S S' T x x'}
    (a : x ∈ orbitSet Λ S) (b : x' ∈ orbitSet Λ' S') (h : ∀ y ∈ S, ∀ y' ∈ S', prob e y y' ∈ T) : prob e x x' ∈ orbitSet G T := by
  obtain ⟨α, a1, y, a2, rfl⟩ := a
  obtain ⟨β, b1, y', hYPrime, rfl⟩ := b
  obtain ⟨γ, g⟩ := (lp D D' E e p).2.1 α β
  exact ⟨γ, (l γ).2 ⟨α, a1, β, b1, g⟩, _, h y a2 y' hYPrime, (action_paired_block g y y').symm⟩
theorem signMatrix (lp : productCompat) (p : IsProductDatum e) (B : ThetaBaseData D M Λ k θ) (B' : ThetaBaseData D' M Λ' k θ') :
    ∃ G, ThetaBaseData E M G k (stateAt e θ θ') := by
  obtain ⟨hK6, m0, base_ad_cube_mul_vec, mm, coordForm⟩ := B.coordForm
  have hCoordFormProperty := B'.coordForm.2.2.2.2
  obtain ⟨G, g1, g2⟩ := group_compatibility_of_lifts lp p base_ad_cube_mul_vec mm B'.coordForm.2.2.2.1
  obtain ⟨p1, p2⟩ := blockProjectionMatrix lp p
  have all : ∀ {Q : Vec2 E.n ℝ → Prop}, (∀ x ∈ D.X, ∀ x' ∈ D'.X, Q (prob e x x')) → ∀ z ∈ E.X, Q z := fun h z u => by
    obtain ⟨x, x', rfl⟩ := exists_paired_decomposition e z
    exact h x ((p.2.1 x x').1 u).1 x' ((p.2.1 x x').1 u).2
  refine ⟨G, ⟨hK6, m0, base_ad_cube_mul_vec, g1, fun I => ⟨mul_mem (p1.hFinMod (coordForm I.1).1) (p2.hFinMod (hCoordFormProperty I.2).1), fun γ g => all fun x u x' u' => ?_⟩⟩,
    all fun x u x' u' => all fun y v y' v' ⟨s, s0, h⟩ => ?_, fun z a s h => ?_, all fun x u x' u' => ?_⟩
  · obtain ⟨a, a1, b, b1, g⟩ := (g2 γ).1 g
    have l : θ (act2 a x) I.1 = _ * θ x I.1 := (coordForm I.1).2 a a1 x u
    have l' : θ' (act2 b x') I.2 = _ * θ' x' I.2 := (hCoordFormProperty I.2).2 b b1 x' u'
    simp only [action_paired_block g, stateAt_baseChangePointMap, EntrywiseAnalyticAt.domainActionMatrix, g, shiftedVertexProduct_map_cast, ((lp D D' E e p).2.2 x u x' u').2, l, l']
    ring
  · rw [stateAt_baseChangePointMap, stateAt_baseChangePointMap] at h
    obtain ⟨c, c0, -⟩ := hMax2 (hNE B u)
    obtain ⟨c', hMem82, -⟩ := hMax2 (hNE B' u')
    exact paired_mem_orbit_product lp p (fun γ => (lp D D' E e p).1 M γ base_ad_cube_mul_vec) (B.sep x u y v (proportional_of_mul_eq_mul (g' := θ' y' c') (hNE B u) hMem82 s0 fun i =>
      congrFun h (i, c'))) (B'.sep x' u' y' v'
      (proportional_of_mul_eq_mul (hNE B' u') c0 s0 fun i => (mul_comm _ (θ y c)).trans ((congrFun h (c, i)).trans (congrArg (s * ·) (mul_comm _ _)))))
      fun _ a _ b => congrArg₂ (prob e) a b
  · have o := a.2.1 0 (mem_ball_self one_pos)
    obtain ⟨c, c0, -⟩ := hMax2 (hNE B (p1 _ o).1)
    obtain ⟨c', hMem82, -⟩ := hMax2 (hNE B' (p2 _ o).1)
    have d := fun i => differentiable_comp_curve a (p1.hFinMod (coordForm i).1).1
    have d' := fun i => differentiable_comp_curve a (p2.hFinMod (hCoordFormProperty i).1).1
    exact e.surjective.forall.2 (Sum.rec (p1.theta_tangent_eq_zero_of_proportional B a (denominator_mul_inv_height_pow_le _ d (d' c') hMem82 fun i => h (i, c')))
      (p2.theta_tangent_eq_zero_of_proportional B' a (denominator_mul_inv_height_pow_le _ d' (d c) c0 fun i => by simpa only [stateAt, mul_comm (θ _ c)] using h (c, i))))
  obtain ⟨j, hJCastNonneg, f⟩ := scale2 B u
  obtain ⟨j', hJPrime, f'⟩ := scale2 B' u'
  obtain ⟨h, h1, h2, h3⟩ := f j' _ hJPrime rfl
  obtain ⟨h', hPolyPrime, h2', hApproxPrime2⟩ := f' j _ hJCastNonneg (mul_comm j j')
  obtain ⟨ι, _, c, a, n⟩ := binaryEquiv h1
  obtain ⟨ι', _, c', a', n'⟩ := binaryEquiv hPolyPrime
  obtain ⟨H, H1, H2⟩ := exists_homogeneous_form2 (fun I : ι × ι' => c I.1 * c' I.2) fun I l => (a I.1 l, a' I.2 l)
  have MinpolyLiftBound : ∀ y y', eval (stateAt e θ θ' (prob e y y')) H = eval (θ y) h * eval (θ' y') h' := fun y y' => by
    rw [H2, n, n', Fintype.sum_mul_sum, Fintype.sum_prod_type, stateAt_baseChangePointMap]
    simp only [Finset.prod_mul_distrib, mul_mul_mul_comm (c _)]
  obtain ⟨C, C0, hC⟩ := pow_bound_le_counting_bound h1
  obtain ⟨C', C0', hC'⟩ := pow_bound_le_counting_bound hPolyPrime
  refine ⟨_, H, mul_pos hJCastNonneg hJPrime, H1, (MinpolyLiftBound x x').trans_ne (mul_ne_zero h2 h2'), fun ε ε0 => ?_⟩
  obtain ⟨K, hKProperty, hKBound, hApprox⟩ := h3 _ (div_pos ε0 C0')
  obtain ⟨K', k1', hKPrimeBound, hApproxPrime⟩ := hApproxPrime2 _ (div_pos ε0 C0)
  refine ⟨(fun q => prob e q.1 q.2) '' K ×ˢ K', forall_mem_image.2 fun q v => (p.2.1 _ _).2 ⟨hKProperty v.1, k1' v.2⟩,
    (hKBound.prod hKPrimeBound).image (continuous_pi (e.surjective.forall.2 (Sum.rec (fun i => by simp only [congrFun (baseChangePointMap_inl2 _ _)]; fun_prop)
      fun i => by simp only [congrFun (baseChangePointMap_inr2 _ _)]; fun_prop))), all fun y v y' v' w _ => ?_⟩
  obtain ⟨i, -, hCoordBound⟩ := hMax2 (hNE B v)
  obtain ⟨i', -, hCoordPrimeBound⟩ := hMax2 (hNE B' v')
  have w' : ε * (‖θ y‖ ^ (j * j') * ‖θ' y'‖ ^ (j * j')) ≤ ‖eval (θ y) h‖ * ‖eval (θ' y') h'‖ := by
    rw [← norm_mul, ← MinpolyLiftBound, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ε0.le) w
    rw [stateAt_baseChangePointMap]
    exact (mul_le_mul hCoordBound hCoordPrimeBound (norm_nonneg _) (norm_nonneg _)).trans ((norm_mul _ _).ge.trans
      (norm_le_pi_norm (fun p : κ × κ' => θ y p.1 * θ' y' p.2) (i, i')))
  exact paired_mem_orbit_product lp p g2 (hApprox y v (coordWeight C0' (pow_pos (norm_pos_iff.2 (hNE B' v')) _) (norm_nonneg _) w' (hC' _)))
    (hApproxPrime y' v' (coordWeight C0 (pow_pos (norm_pos_iff.2 (hNE B v)) _) (norm_nonneg _)
      (by rwa [mul_comm (_ ^ _), mul_comm ‖_‖] at w') (hC _))) fun a s b t => ⟨(a, b), ⟨s, t⟩, rfl⟩
theorem product_theta_system (lp : productCompat) : thetaBaseProductProperty := fun _ _ _ _ p _ _ _ k k' _ _ _ _ _ _ B B' =>
  signMatrix lp p (pow_product B B'.coordForm.1) (mul_comm k' k ▸ pow_product B' B.coordForm.1 :)

end PureShimura2.LinearGroup.ThetaProductConstruction
