/- Reading edition
Studies the outer product of coordinate vectors, proving nonvanishing, proportionality and
monomial factorisation, and transfers Zariski closedness of point sets across reindexing
and product base data.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.P.ProductModularFormSlices
import P.MixedShimura.A.ApproximateParallelogramLimitProof

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open MvPolynomial PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Finsupp (degree mapDomain)
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (Closed2 coordForm)
open MixedShimura2.C (normExponent monomial_mul_pointwise monomial_mapDomain eval_monomial_eq_mul weightCharacter)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev htPos2 (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem tensor_ne_zero4 {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : htPos2 a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem tensor_proportional2 {a a' : κ → ℂ} {b b' : ι → ℂ} : NonzeroScalarProportional a a' → NonzeroScalarProportional b b' → NonzeroScalarProportional (htPos2 a b) (htPos2 a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem tensor_ratio_mem {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    htPos2 a b i / htPos2 a b j ∈ K := by
  rw [htPos2, htPos2, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem monomial_tensor (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    normExponent (htPos2 a b) d = normExponent a (mapDomain Prod.fst d) * normExponent b (mapDomain Prod.snd d) := by rw [monomial_mapDomain, monomial_mapDomain, ← monomial_mul_pointwise]
theorem degree_map_domain (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem degree_eq_of_mem_support2 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem closed_iff2 {θ : A → κ → ℂ} : Closed2 X (coordForm θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ coordForm θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem closed_of_coordinate_pullback {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : Closed2 X' (coordForm θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : Closed2 X (coordForm θ) W := closed_iff2.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (closed_iff2.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem hgPrime {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : Closed2 X (coordForm θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    Closed2 X (coordForm θ) W := closed_of_coordinate_pullback c id f (closed_iff2.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem exists_homogeneous_product_eval_sum {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (htPos2 a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (htPos2 a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (htPos2 a b ∘ (i, ·)) = a i • b from rfl, TranscendenceData.toFiltration_smul2 (h t u).1, TranscendenceData.toFiltration_smul2 (h t u).2]
  ring
theorem sub2 (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * normExponent (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * normExponent (htPos2 (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * normExponent (htPos2 (φ p) (ψ p)) d ≠ 0) :
    Closed2 X (coordForm fun p => htPos2 (φ' p) (ψ p)) W := closed_iff2.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ hQEq8 using k
  obtain ⟨G, hG, e⟩ := exists_homogeneous_product_eval_sum t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((degree_map_domain _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (htPos2 (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * normExponent (htPos2 (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [hQEq8 d b q a, eval_monomial_eq_mul, monomial_tensor]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem eval_eq_sum_coeff_mul_monomial (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * normExponent y d := eval_eq _ _

theorem closed_theta_of_closed_coordinates (l : MixedShimura2.auxiliaryForms) (b1 : MixedShimura2.hBOne) {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} (D : MixedShimura2.AsympMonotone g r M 𝔲) (t : A → CoordinateFamily (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ MixedShimura2.siegelBlockMatrices g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : Closed2 X (coordForm fun p => htPos2 (MixedShimura2.co M (t p)) (ψ p)) W) : Closed2 X (coordForm fun p => htPos2 (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := closed_iff2.1 c
  refine sub2 (fun p => MixedShimura2.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [eval_eq_sum_coeff_mul_monomial, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => weightCharacter 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, hFMem, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => weightCharacter 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => MixedShimura2.C.isWeightCompatible_of_energy_eq (by rw [degree_map_domain, degree_map_domain, degree_eq_of_mem_support2 hP u.1, degree_eq_of_mem_support2 hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => normExponent (MixedShimura2.co M (t q)) δ, MixedShimura2.C.monomial_ne_zero_iff.2 n0, fun d u => ⟨degree_eq_of_mem_support2 hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => MixedShimura2.C.sum_coeffs_eq_zero_of_character_relation _ _ _ (fun S => ?_) f hFMem, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← MixedShimura2.C.monomial_add3, hj, MixedShimura2.C.monomial_finset_sum, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((MixedShimura2.C.generated_lie_orbit_eq_grid_translates l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', eval_eq_sum_coeff_mul_monomial, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [monomial_tensor, monomial_tensor, MixedShimura2.C.monomial_translate_eq_exp_mul l b1 m (MixedShimura2.C.isSymm_of_mem_span2 D.symm S.toAdd.2), mul_assoc, mul_assoc (Siegel2.ex _), mul_comm (_ * _)]; rfl

theorem closed_of_product_base (x : LieAndAnalyticInputs) {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) {M : ℕ} (base_ad_cube_mul_vec : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : Vec2 D.n ℝ → κ → ℂ} {θ' : Vec2 D'.n ℝ → κ' → ℂ} {Θ : Vec2 E.n ℝ → κ₂ → ℂ} {𝒯 blockFamily2 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' blockFamily2) (B₂ : E.Base M Θ 𝒮) (y : A → Vec2 D.n ℝ) (y' : A → Vec2 D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : Closed2 X (coordForm fun p => htPos2 (Θ (hJT e (y p) (y' p))) (ψ p)) W) :
    Closed2 X (coordForm fun p => htPos2 (htPos2 (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := closed_iff2.1 c
  obtain ⟨k, hKBound, hKSmul⟩ := B.full
  obtain ⟨k', hKappaAux, hSmulAux⟩ := B'.full
  obtain ⟨l, -, hLSmul⟩ := B₂.full
  refine sub2 (fun p => Θ (hJT e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨tensor_ne_zero4 u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨degree_eq_of_mem_support2 (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_eq_sum_coeff_mul_monomial, map_pow, z q w, zero_pow (mul_pos hKBound hKappaAux).ne'],
    by rw [← eval_eq_sum_coeff_mul_monomial, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.IsAutomorphicForm M (l * (j * (k * k'))) fun u => normExponent (Θ u) (mapDomain Prod.fst d) := (hLSmul _ _).2 ⟨_, isHomogeneous_monomial 1
    ((degree_map_domain _ d).trans (degree_eq_of_mem_support2 (hP.pow _) w)), fun _ _ => by rw [eval_monomial_eq_mul, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := TranscendenceData.exists_finite_expansion D.X D'.X θ θ' (fun p q => normExponent (Θ (hJT e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (hKSmul _ _).1 (homogeneous_left_slice h x.ch x.lv base_ad_cube_mul_vec f1 x.cone hq)) fun p hp => (hSmulAux _ _).1 (homogeneous_right_slice h x.ch x.lv base_ad_cube_mul_vec f2 x.cone hp)
  obtain ⟨G, hG, hGSpec⟩ := exists_homogeneous_product_eval_sum Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (hGSpec _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end MixedShimura3.T
