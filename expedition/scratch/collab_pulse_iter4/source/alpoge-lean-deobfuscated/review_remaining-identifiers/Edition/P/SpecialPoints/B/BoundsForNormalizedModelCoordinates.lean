/- Reading edition
Uses countability and uniqueness of normalized coordinate fibers to bound projective
coordinates, then transfers bounds to individual model coordinates under group actions.
-/

import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.NormalizedModelCoordinates
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds Matrix MvPolynomial AlgebraicHeight K
open normProduct (IsBoundedIsogeny translateWitt)
open K.P (le_ack_iterate2 eq_zero_of_zsmul_eq_zero)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def IsTranslationBound (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem isAlgebraicOverCoords_mono3 {α β : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] {a : α} {b : β} (h : firstRadius ℂ R a b) (l : R ≤ R') : firstRadius ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨permutation_expansion_mono h.1 l, h.2⟩

theorem ack_iterate_mono_count {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem isAlgebraicOverCoords_coord {α : Type} [FiniteCoords ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : firstRadius ℂ R a w) (i : κ) : firstRadius ℂ R a (w i) := fun _ => h (i, ())
theorem relative_bound_coordinate_pairs {α : Type} [FiniteCoords ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, firstRadius ℂ R a (u i)) (h' : ∀ i, firstRadius ℂ R a (v i)) :
    firstRadius ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isAlgebraicOverCoords_ratio [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : AlgRelTransitivity F) (b : ScaleAtLeast65536 R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (neg_one_zpow_mul_self3 : Fintype.card κ' ≤ R) (hSubLe7 : n ≤ R) (hPeriod2 : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : productCoeff R P) (p' : productCoeff R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : firstRadius ℂ R' w w') (h' : firstRadius ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : firstRadius ℂ (F R') w c := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ') 0 := ⟨neg_one_zpow_mul_self3⟩
  have : levelPowerOperator (hFrame7 b) n 0 := ⟨hSubLe7⟩
  have : levelPowerOperator (hFrame7 b) k 0 := ⟨hPeriod2⟩
  have := Place2.eval_poly (s := hFrame7 b) p
  have := Place2.eval_poly (s := hFrame7 b) p'
  have q : ArithmeticCompatibleForms ℂ ((hFrame7 b).affineLineGrading 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := bracket2 (hFrame7 b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((le_ack_iterate2 1 R).trans l)) ((le_ack_six_of_scale_bound b _).trans l) ((le_ack_six_of_scale_bound b _).trans l) w (w', δ) c (Sum.rec h h')
    (dependent_of_nontrivial_root (K.P.mono q ((double_ack_level_le_ack_six b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : ScaleAtLeast65536 R) (neg_one_zpow_mul_self3 : Fintype.card κ' ≤ R) (hSubLe7 : Fintype.card ρ ≤ R) (hPeriod2 : Fintype.card ρ' ≤ R) (g : coeffBound2 R G) (y : coeffBound2 R Y)
include b neg_one_zpow_mul_self3 hSubLe7 hPeriod2 g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem change_support_weight_bound (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ IsTranslationBound ι w p.1 ∧ IsTranslationBound ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ IsTranslationBound ι w p.1 ∧ IsTranslationBound ι' w' p.2}.Countable) : firstRadius ℂ (A 3 R) w w' := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ') 0 := ⟨neg_one_zpow_mul_self3⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card ρ) 0 := ⟨hSubLe7⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card ρ') 0 := ⟨hPeriod2⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) g).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) y).comp
  have d : coeffBound2 (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ IsTranslationBound ι q.1 p.1 ∧ IsTranslationBound ι' q.2 p.2 := by
    unfold IsTranslationBound
    exact predicate_bound_ack_six b
  exact ((everyAtom.complex_fiber_witnesses _ _ (A 1 R) (le_trans b (le_ack_iterate2 1 R)) (le_ack_six_of_scale_bound b _) (le_ack_six_of_scale_bound b _) _ d () w w' h).2 c).1

theorem bound_of_unique_normalized_point {θ : ρ' → ℂ} (hStepAux5 : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ IsTranslationBound ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → IsTranslationBound ι' w (s • θ) → w = w') : hasBoundedCoords ℂ (A 4 R) w' := by
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ') 0 := ⟨neg_one_zpow_mul_self3⟩
  obtain ⟨p, hStepAux5⟩ := hStepAux5
  refine everyAtom.coordinate_height_transfer.1 (Empty → ℂ) _ (A 3 R) (le_trans b (le_ack_iterate2 3 R)) ((le_ack_six_of_scale_bound b _).trans (ack_iterate_mono_count (by omega) R))
    ((le_ack_six_of_scale_bound b _).trans (ack_iterate_mono_count (by omega) R)) 0 w' (fun j => j.1.elim) (change_support_weight_bound b neg_one_zpow_mul_self3 hSubLe7 hPeriod2 g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, hStepAux5, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : AuxiliaryBounds} {m m' : T.termModel} {f : T.R}
theorem frobeniusNorm_mono3 (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.predicate_bound_mono h.2.2.2.2.2 l⟩
theorem model_bounds_mono (h : HasBoundedModelData m R) (l : R ≤ R') : HasBoundedModelData m R' := ⟨frobeniusNorm_mono3 h.1 l, fun I => (h.2 I).imp fun _ k => ⟨permutation_expansion_mono k.1 l, k.2⟩⟩
theorem isBoundedIntegral_mono3 (h : IsBoundedIntegral m R f) (l : R ≤ R') : IsBoundedIntegral m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨permutation_expansion_mono k.1 l, k.2⟩, h.2.2.2⟩
theorem ev_inv_action (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.ev_smul_action g⁻¹ f, inv_smul_smul]
theorem model_coordinate_smul (m : T.termModel) (t : ℂˣ) (x : T.X) (i : m.κ) : hCrossIntegral m (t • x) i = t * hCrossIntegral m x i := (m.hOneLeZ2 i t x).trans (by rw [pow_one, hCrossIntegral])
theorem endoRange (m : T.termModel) (x : T.X) : ∃ I, hCrossIntegral m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.theta_tangent_eq_zero_of_proportional x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem norm2 {x : T.X} {l : m.κ} (h : hCrossIntegral m x l ≠ 0) : hCrossIntegral m ((Units.mk0 _ h)⁻¹ • x) = fun i => hCrossIntegral m x i / hCrossIntegral m x l :=
  funext fun i => by rw [model_coordinate_smul, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem normalized_coordinates_eq_ratios {x : T.X} {l : m.κ} (t : ℂˣ) (h : hCrossIntegral m x l = 1) : hCrossIntegral m x = fun i => hCrossIntegral m (t • x) i / hCrossIntegral m (t • x) l :=
  funext fun i => by rw [model_coordinate_smul, model_coordinate_smul, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem exists_coordinate_polynomial (h : SubFamily m R f) : ∃ P : MvPolynomial m.κ ℂ, productCoeff R P ∧ ∀ x, T.ev x f = eval (hCrossIntegral m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap AlgNumbers ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.height_bound_map _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem relfinrank_bounds_of_orbit_card {x x' : T.X} (h : hCrossIntegral m x' = hCrossIntegral m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem exists_reindex_translation {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, hCrossIntegral m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, IsTranslationBound ι (hCrossIntegral m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → IsTranslationBound ι (hCrossIntegral m x) (s • θ x') → ∃ t : ℂˣ, hCrossIntegral m (t • x) = hCrossIntegral m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := endoRange m x
  obtain ⟨I', one_le_I_two, -⟩ := endoRange m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, hCrossIntegral m x' i = s x' * μ ^ (a + 1) / s x * hCrossIntegral m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ one_le_I_two)), funext fun i => (model_coordinate_smul ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
include g
theorem A_le2 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (ack_iterate_mono_count h x).trans (g.le x)
theorem smul_up_eq_self (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ hxPolar F R := Function.monotone_iterate_of_id_le (A_le2 g 0) h R

theorem firstRadius_of_ratio_bounds (r1 : AlgRelTransitivity F) (de : existsWeightZeroQuotient F) (can : T.IsCanonicalAction) (h : HasBoundedModelData m R) (h' : HasBoundedModelData m' R) {ξ : T.X} (ge : GeneralPosition2 ξ) (γ : T.G)
    (mem_roots_map_of_eval_eq_zero : ∀ l, hCrossIntegral m' (γ • ξ) l ≠ 0 → firstRadius ℂ R (hCrossIntegral m ξ) fun i => hCrossIntegral m' (γ • ξ) i / hCrossIntegral m' (γ • ξ) l) (j : m'.κ) :
    firstRadius ℂ (F (F (F R))) (hCrossIntegral m ξ) (hCrossIntegral m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, hIEq⟩ := endoRange m ξ
  obtain ⟨I', one_le_I_two, hIPrimeEq⟩ := endoRange m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have hExtRho : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.mem_const_range_iff _).2 ⟨1, _, _, m.hOneLeZ2 (I b.succ), m.hOneLeZ2 (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.mem_const_range_iff _).2 ⟨1, _, _, m'.hOneLeZ2 (I' b.succ), m'.hOneLeZ2 (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.mem_const_range_iff _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.hOneLeZ2 (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.hOneLeZ2 (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = hCrossIntegral m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.detPowerForm t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, hCrossIntegral]
  have e2 : T.ev (γ • ξ) (m'.J I') = hCrossIntegral m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.detPowerForm u) := by
    rw [← ev_inv_action, ← he, ← hExtRho, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, hExtRho, hExtRho], map_mul, map_pow, hExtRho,
      map_mul, map_pow, he, ev_inv_action, hCrossIntegral]
  obtain ⟨P, p1, p2⟩ := exists_coordinate_polynomial (h.2 I)
  obtain ⟨P', hDefinable, hScalars⟩ := exists_coordinate_polynomial (h'.2 I')
  have hTransEq := (hScalars _).symm.trans (ModPFrobenius.P.homogeneous_degree_of_index I' (Units.mk0 _ one_le_I_two)⁻¹ (γ • ξ))
  rw [norm2 one_le_I_two, Units.val_inv_eq_inv_val, Units.val_mk0] at hTransEq
  have l1 : R ≤ F R := A_le2 g 0 R
  have routing_lower_bound : F R ≤ F (F R) := A_le2 g 0 _
  have d := de T m (F R) (frobeniusNorm_mono3 h.1 l1) ξ e t u ge he (relative_bound_coordinate_pairs
    (fun b' => isAlgebraicOverCoords_mono3 (bounded_dependence_of_quotient b h.1.2.1 (poly_bound_X (eq_zero_of_zsmul_eq_zero b) (I b'.succ)) (poly_bound_X (eq_zero_of_zsmul_eq_zero b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (A_le2 g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, ev_inv_action, ev_inv_action]; exact isAlgebraicOverCoords_coord (isAlgebraicOverCoords_mono3 (mem_roots_map_of_eval_eq_zero _ one_le_I_two) l1) (I' b'.succ))
  have v0 : e (T.detPowerForm t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ hIEq)
  refine isAlgebraicOverCoords_ratio r1 b ((A_le2 g 1 R).trans routing_lower_bound) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 hDefinable (isAlgebraicOverCoords_mono3 (mem_roots_map_of_eval_eq_zero _ one_le_I_two) (l1.trans routing_lower_bound)) d (I 0) j
    (mul_ne_zero (hTransEq.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero one_le_I_two)) hIPrimeEq)) (pow_ne_zero _ i0)) ?_
  simp only [hTransEq, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem rational_action_mul (y : Vec2 D.n ℝ) : translateWitt (β * α) y = translateWitt β (translateWitt α y) := by
  rw [translateWitt, translateWitt, translateWitt, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem rational_action_one (y : Vec2 D.n ℝ) : translateWitt (D' := D) 1 y = y := by simp [translateWitt]
theorem hom_comp2 (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (rational_action_mul y) (h'.2 _ (h.2 y k))⟩
theorem squareZeroMap (h : D.Hom D' α) : SymplecticGrowth D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : RationalSubspace D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : RationalSubspace D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.partner 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem exists_preimage {T : AuxiliaryBounds} (o : TorsionExponents T D) {d : ℕ} (h : IsBoundedIsogeny D D' d α) {y : Vec2 D'.n ℝ} (k : y ∈ D'.X) : ∃ x, translateWitt α (o.pr x) = y := by
  obtain ⟨-, -, β, b1, -, b2, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (b1.2 y k)
  exact ⟨x, by rw [e]; exact (rational_action_mul y).symm.trans (b2 ▸ rational_action_one y)⟩
theorem projection_smul {T : AuxiliaryBounds} (o : TorsionExponents T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev zeroDatum : Datum2 := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem zero_domain_bound (b : ScaleAtLeast65536 R) : isBoundedDatum zeroDatum R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : Scheme2}
theorem point2 (N : ExplicitInequalities2 F S) {D : Datum2} {M : ℕ} {y : Vec2 D.n ℝ} (s : isBoundedDatum D R) (l : logT M R) (c : D.IsSpecialPoint y) (a : hasBoundedCoords ℝ R y) :
    ∃ G : (Fin ((S.C zeroDatum).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, coeffBound2 (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : Vec2 zeroDatum.n ℝ, realMatrix (0 : Matrix (Fin D.n) (Fin zeroDatum.n) ℚ) *ᵥ u + y = y := fun u => by simp [realMatrix]
  refine ⟨_, N.inducedMap zeroDatum D 0 y M M R (zero_domain_bound s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn zeroDatum.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem theta_ratio_bounds (g : MonotoneWithAckermannLowerBound F) (N : ExplicitInequalities2 F S) : ThetaRatioBounded (hxPolar F) S := fun D M R y s l c a i j => by
  have b : ScaleAtLeast65536 (F R) := le_trans s.1 (A_le2 g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact bounded_zero3 ((eq_zero_of_zsmul_eq_zero b).trans (smul_up_eq_self g 1))
  obtain ⟨G, g1, g2, hComp10⟩ := point2 N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine alg_bound_mono (bound_of_unique_normalized_point b n ((Fintype.card_fin _).trans_le (N.nm zeroDatum M R (zero_domain_bound s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 hComp10
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ hWidthBound r => funext fun k => ?_) (i, ())) ((A_le2 g 4 _).trans (smul_up_eq_self g 2))
  have := r () k j
  simp only [hWidthBound, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem hEqOn (g : MonotoneWithAckermannLowerBound F) (N : ExplicitInequalities2 F S) (r1 : AlgRelTransitivity F) (no : PrimeAvoidanceFiniteness F) (en : BoundedIntegralProps F) (de : existsWeightZeroQuotient F) : DomainModelTransitionAndLift (hxPolar F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.hVertical
  obtain ⟨ι, v1, v2⟩ := exists_reindex_translation (θ := fun x => (S.C D').θ M (translateWitt α (o.pr x))) e v
  have l1 : R ≤ F R := A_le2 g 0 R
  have b : ScaleAtLeast65536 (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', hSz, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.hVertical
    obtain ⟨ι', hWidthBound, hTheta⟩ := exists_reindex_translation (θ := fun x => (S.C D'').θ M' (translateWitt β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', b1, -, b2, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := hom_comp2 b1 (eq ▸ hom_comp2 k hk'.2.1)
      rwa [Matrix.mul_assoc, b2, Matrix.mul_one] at this
    have mv : ∀ x, realMatrix η *ᵥ translateWitt α (o.pr x) + 0 = translateWitt β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← rational_action_mul, ← eq, rational_action_mul]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have routing_lower_bound : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (A_le2 g 0) j R
    refine isBoundedIntegral_mono3 ((en T m (F^[5] R) (frobeniusNorm_mono3 ms.1 (routing_lower_bound 5)) _).1 ξ ge ?_) (smul_up_eq_self g 6)
    rw [ev_inv_action]
    refine firstRadius_of_ratio_bounds g r1 de o.can.1 (model_bounds_mono ms (routing_lower_bound 2)) (model_bounds_mono ms' (routing_lower_bound 2)) ge γ (fun l hl => isAlgebraicOverCoords_mono3
      (change_support_weight_bound b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' hSz).r)
        (N.inducedMap D' D'' η 0 M M' R s' s'' lv hSz sq (fun _ => bounded_zero3 (eq_zero_of_zsmul_eq_zero s'.1)) (squareZeroMap ho)) (frobeniusNorm_mono3 ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, norm2 hl⟩, div_self hl, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => hCrossIntegral m' (γ • δ • ξ) i / hCrossIntegral m' (γ • δ • ξ) l).mono ?_)) (A_le2 g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := hWidthBound ((Units.mk0 _ hl)⁻¹ • γ • ξ)
      rw [norm2 hl, projection_smul, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := exists_preimage o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := hTheta x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := relfinrank_bounds_of_orbit_card ht.symm
      refine ⟨δ, ((normalized_coordinates_eq_ratios t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.stabilizer_proj_eq_of_cond_indep, T.stabilizer_proj_eq_of_cond_indep, model_coordinate_smul, model_coordinate_smul, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := exists_preimage o hk c.1
    obtain ⟨I, i0, -⟩ := endoRange m x
    obtain ⟨G, g1, g2, hComp10⟩ := point2 N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [projection_smul], fun j => alg_bound_mono (bound_of_unique_normalized_point b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm zeroDatum M R (zero_domain_bound s'.1) lv).r) n g1 (frobeniusNorm_mono3 ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 hComp10
      ⟨⟨_, rfl⟩, (congrFun (norm2 i0) _).trans (div_self i0), by simpa only [projection_smul] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((A_le2 g 4 _).trans (smul_up_eq_self g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [norm2 i0, normalized_coordinates_eq_ratios t x1, ht]

end PureShimuraBounds2.M.NormalizedModelCoordinates
