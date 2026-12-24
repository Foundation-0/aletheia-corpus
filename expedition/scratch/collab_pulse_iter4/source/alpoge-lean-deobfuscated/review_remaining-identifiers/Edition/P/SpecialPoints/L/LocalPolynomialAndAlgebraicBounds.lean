/- Reading edition
Develops closure rules for bounded algebraic and polynomial expressions, controls
derivatives and substitutions, and derives bounded coefficients for span and ideal
membership certificates.
-/

import P.SpecialPoints.B.BoundedDependenceAndCoefficientDescent
import P.SpecialPoints.E.EffectiveIntegralVanishingIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.LocalCoordinateBounds
open MvPolynomial hiding funext
open Matrix hiding map
open Setup6 Fintype
open AlgebraicHeight (alg_bound_mono of_int_cast_abs_le bounded_zero3 one_le_of_bounded bounded_sum4 bounded_prod3 permutation_expansion_mono boundedPoly_C poly_bound_X poly_bound_sum_monomials boundedPoly_prod boundedPoly_rename support_card_and_exponent_bounds exponent_le_of_mem_support2)
open K.R (AlgNumbers)
open scoped Classical
variable {B B' K σ τ α κ : Type} [CommRing B] [CommRing B'] [CommRing K] [Fintype σ] [Fintype τ] [Fintype κ] {R i j k e : ℕ}

structure ArithmeticBoundSystem (R : ℕ) (S : ℕ → B → Prop) : Prop where
  hundred_le_lam : ScaleAtLeast65536 R
  up : ∀ {i j a}, S i a → i ≤ j → S j a
  int : ∀ {j} {c : ℤ}, |c| ≤ A j R → S j c
  sum : ∀ {α : Type} {j} {s : Finset α} {f : α → B}, s.card ≤ A j R → (∀ a ∈ s, S j (f a)) → S (j + 1) (∑ a ∈ s, f a)
  prod : ∀ {α : Type} {j} {s : Finset α} {f : α → B}, s.card ≤ A j R → (∀ a ∈ s, S j (f a)) → S (j + 1) (∏ a ∈ s, f a)
theorem algebraic_bound_system (b : ScaleAtLeast65536 R) : ArithmeticBoundSystem R fun j (z : K) => flagWeightsSatisfy (A j R) z :=
  ⟨b, fun h l => alg_bound_mono h (ack_iterate_mono_index l), fun h => of_int_cast_abs_le h (constantLift b (by decide)), fun c h => alg_bound_mono (bounded_sum4 c h) (baseError.hAll2 b),
    fun c h => alg_bound_mono (bounded_prod3 c h) (baseError.hAll2 b)⟩
theorem polynomial_bound_system (b : ScaleAtLeast65536 R) (n : card σ ≤ R) : ArithmeticBoundSystem R fun j (P : MvPolynomial σ K) => productCoeff (A j R) P :=
  ⟨b, fun h l => permutation_expansion_mono h (ack_iterate_mono_index l), fun h => (congrArg (productCoeff _) (map_intCast (C : K →+* MvPolynomial σ K) _)).mp (boundedPoly_C ((algebraic_bound_system b).int h)),
    fun c h => permutation_expansion_mono (poly_bound_sum_monomials c h) (baseError.hAll2 b), fun c h => permutation_expansion_mono (boundedPoly_prod (standardProductBasis n) c h) (baseError.hAll2 b)⟩
namespace ArithmeticBoundSystem
variable {S : ℕ → B → Prop} (c : ArithmeticBoundSystem R S) {x y : B}
include c
theorem map (φ : B →+* B') : ArithmeticBoundSystem R fun j b => ∃ a, S j a ∧ b = φ a :=
  ⟨c.hundred_le_lam, fun h l => h.imp fun _ u => ⟨c.up u.1 l, u.2⟩, fun h => ⟨_, c.int h, (map_intCast φ _).symm⟩, fun n h => by
    choose! g p q using h
    exact ⟨_, c.sum n p, (Finset.sum_congr rfl q).trans (map_sum φ _ _).symm⟩, fun n h => by
    choose! g p q using h
    exact ⟨_, c.prod n p, (Finset.prod_congr rfl q).trans (map_prod φ _ _).symm⟩⟩
theorem comap2 (φ : B' →+* B) : ArithmeticBoundSystem R fun j b => S j (φ b) :=
  ⟨c.hundred_le_lam, c.up, fun h => by rw [map_intCast]; exact c.int h, fun n h => by rw [map_sum]; exact c.sum n h,
    fun n h => by rw [map_prod]; exact c.prod n h⟩
theorem le (h : S i x) (l : i ≤ j := by omega) : S j x := c.up h l
theorem signMatrix {z : ℤ} (h : |z| ≤ 1) : S j z := c.int (h.trans (Nat.one_le_cast.2 (constantLift c.hundred_le_lam (by decide))))
theorem mem_of_eq_zero_or_one_or_neg_one (h : x = 0 ∨ x = 1 ∨ x = -1) : S j x := by
  obtain rfl | rfl | rfl := h
  exacts [by simpa using c.signMatrix (z := 0) (by simp), by simpa using c.signMatrix (z := 1) (by simp), by simpa using c.signMatrix (z := -1) (by simp)]
theorem adjustedPlaceLogSum (n : card τ ≤ R) {f : τ → B} (h : ∀ a, S j (f a)) : S (j + 1) (∑ a, f a) := c.sum (standardProductBasis n) fun a _ => h a
theorem fintype_prod_of_card_le (n : card τ ≤ R) {f : τ → B} (h : ∀ a, S j (f a)) : S (j + 1) (∏ a, f a) := c.prod (standardProductBasis n) fun a _ => h a
theorem add (h : S j x) (h' : S j y) : S (j + 1) (x + y) := by
  simpa using c.adjustedPlaceLogSum (f := ![x, y]) (le_trans (by decide) c.hundred_le_lam) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem mul (h : S j x) (h' : S j y) : S (j + 1) (x * y) := by
  simpa using c.fintype_prod_of_card_le (f := ![x, y]) (le_trans (by decide) c.hundred_le_lam) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem pow (h : S j x) (l : e ≤ A j R) : S (j + 1) (x ^ e) := by
  simpa using c.prod ((Finset.card_range e).trans_le l) fun _ _ => h
theorem sub2 (h : S j x) (h' : S j y) : S (j + 2) (x - y) := by
  simpa [sub_eq_add_neg] using c.add (c.le h) (c.mul (c.mem_of_eq_zero_or_one_or_neg_one (.inr (.inr rfl))) h')
theorem ofReal_dotProduct (n : card τ ≤ R) {f g : τ → B} (h : ∀ a, S j (f a)) (h' : ∀ a, S j (g a)) : S (j + 2) (∑ a, f a * g a) :=
  c.adjustedPlaceLogSum n fun a => c.mul (h a) (h' a)
theorem det [DecidableEq τ] (n : card τ ≤ R) {M : Matrix τ τ B} (h : ∀ a b, S j (M a b)) : S (j + 3) M.det := by
  rw [det_apply']
  exact c.sum (card_perm.trans_le (toPoint2 c.hundred_le_lam (standardProductBasis n))) fun s _ => c.mul (c.signMatrix (Int.isUnit_iff_abs_eq.1 (Units.isUnit _)).le)
    (c.fintype_prod_of_card_le n fun _ => h _ _)
theorem adjoin_eq_ev [DecidableEq τ] (n : card τ ≤ R) {M : Matrix τ τ B} (h : ∀ a b, S j (M a b)) (a b) : S (j + 3) (M.adjugate a b) := by
  rw [adjugate_apply]
  refine c.det n fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [c.mem_of_eq_zero_or_one_or_neg_one (.inr (.inl rfl)), c.mem_of_eq_zero_or_one_or_neg_one (.inl rfl), h p q]
theorem ev (n : card τ ≤ R) {f : K →+* B} {g : τ → B} {P : MvPolynomial τ K} (d : P.totalDegree ≤ A j R)
    (h : ∀ m, S j (f (P.coeff m))) (h' : ∀ t, S j (g t)) : S (j + 4) (eval₂ f g P) := by
  rw [eval₂_eq']
  exact c.sum (Setup6.up ((support_card_and_exponent_bounds (standardProductBasis n) d).trans (baseError.hAll2 (k := 1) c.hundred_le_lam)) (by omega)) fun m a =>
    c.mul (c.le (h m)) (c.fintype_prod_of_card_le n fun t => c.pow (h' t) (exponent_le_of_mem_support2 d a t))
end ArithmeticBoundSystem

def polyQbar (R : ℕ) (c : K →+* B) (ρ : σ → B) (j : ℕ) (f : B) : Prop := ∃ P, productCoeff (A j R) P ∧ f = eval₂Hom c ρ P
section
variable {c : K →+* B} {ρ : σ → B} {f : B} (b : ScaleAtLeast65536 R)
omit [Fintype σ] in
theorem poly_bound_of_algebraic_constant {z : K} (h : flagWeightsSatisfy (A j R) z) : polyQbar R c ρ j (c z) := ⟨_, boundedPoly_C h, (eval₂Hom_C _ _ _).symm⟩
omit [Fintype σ] [Fintype τ] in
theorem poly_bound_map_of_injective_reindex {ρ' : τ → B'} (φ : B →+* B') {s : σ → τ} (i : Function.Injective s) (u : ∀ t, ρ' (s t) = φ (ρ t)) (h : polyQbar R c ρ j f) :
    polyQbar R (φ.comp c) ρ' j (φ f) :=
  let ⟨P, p, q⟩ := h
  ⟨_, boundedPoly_rename i p, by rw [q, eval₂Hom_rename, map_eval₂Hom]; exact congrArg (eval₂Hom _ · P) (funext u).symm⟩
theorem chain_of_normal (d : Derivation ℤ B B) (z : ∀ a, d (c a) = 0) (P : MvPolynomial σ K) :
    d (eval₂Hom c ρ P) = ∑ i, eval₂Hom c ρ (pderiv i P) * d (ρ i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [z]
  | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
  | mul_X p s u =>
    simp only [map_mul, eval₂Hom_X', Derivation.leibniz, u, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply, apply_ite (eval₂Hom c ρ), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
theorem total_degree_linear_substitution_le2 (φ : K →+* B) (g : Matrix τ σ B) (Q : MvPolynomial τ K) :
    (eval₂ (C.comp φ) (g.map C *ᵥ X) Q).totalDegree ≤ Q.totalDegree := by
  rw [eval₂_eq']
  refine totalDegree_finsetSum_le fun m a => (IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun t _ => IsHomogeneous.pow
    (IsHomogeneous.sum _ _ _ fun s _ => isHomogeneous_C_mul_X (g t s) s) (m t)) _).totalDegree_le.trans (le_of_eq_of_le ?_ (le_totalDegree a))
  simp [Finsupp.sum_fintype]
include b
omit [Fintype σ] in
theorem poly_bound_generator (t : σ) : polyQbar R c ρ j (ρ t) := ⟨_, poly_bound_X (constantLift b (by decide)) t, (eval₂Hom_X' _ _ _).symm⟩
theorem evaluated_polynomial_bound_system (n : card σ ≤ R) : ArithmeticBoundSystem R (polyQbar R c ρ) := (polynomial_bound_system b n).map _
omit [Fintype σ] in
theorem pderiv_polynomial_bound2 {P : MvPolynomial σ K} (h : productCoeff (A j R) P) (t : σ) : productCoeff (A (j + 1) R) (pderiv t P) := by
  have s : ∀ m, (pderiv t P).coeff m ≠ 0 → m + Finsupp.single t 1 ∈ P.support := fun m a =>
    mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv P m ▸ a))
  refine ⟨Finset.sup_le fun m a => le_trans ?_ ((le_totalDegree (s m (mem_support_iff.1 a))).trans (Setup6.up h.1 (by omega))), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  by_cases a : (pderiv t P).coeff m = 0
  · exact (algebraic_bound_system b).mem_of_eq_zero_or_one_or_neg_one (.inl a)
  have := exponent_le_of_mem_support2 h.1 (s m a) t
  rw [coeff_pderiv]
  simpa using (algebraic_bound_system b).mul (h.2 _) ((algebraic_bound_system b).int (c := (m t + 1 : ℕ)) ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (by simpa using this))))
theorem derivation_bound_of_poly_bound (n : card σ ≤ R) {S : ℕ → B → Prop} (k : ArithmeticBoundSystem R S) (l : ∀ j f, polyQbar R c ρ j f → S j f) (d : Derivation ℤ B B)
    (z : ∀ a, d (c a) = 0) (u : ∀ t, S j (d (ρ t))) (h : polyQbar R c ρ j f) : S (j + 3) (d f) := by
  obtain ⟨P, p, rfl⟩ := h
  rw [chain_of_normal d z]
  exact k.ofReal_dotProduct n (fun t => l _ _ ⟨_, pderiv_polynomial_bound2 b p t, rfl⟩) fun t => k.le (u t)
theorem linear_substitution_coeff_bound (n : card (τ ⊕ σ) ≤ R) {g : Matrix τ τ B} {Q : MvPolynomial τ B} (d : Q.totalDegree ≤ R) (h : ∀ m, polyQbar R c ρ j (Q.coeff m))
    (u : ∀ s t, polyQbar R c ρ j (g s t)) (m) : polyQbar R c ρ (j + 11) ((eval₂ (C.comp (.id B)) (g.map C *ᵥ X) Q).coeff m) := by
  have n1 : card τ ≤ R := (Fintype.card_le_of_injective _ Sum.inl_injective).trans n
  have hCardSigmaLe : card σ ≤ R := (Fintype.card_le_of_injective _ Sum.inr_injective).trans n
  have k := evaluated_polynomial_bound_system (c := (C (σ := τ)).comp c) (ρ := Sum.elim X fun t => C (ρ t)) b n
  have l := fun f => poly_bound_map_of_injective_reindex (R := R) (j := j) (c := c) (f := f) (ρ' := Sum.elim (X (σ := τ)) fun t => C (ρ t)) C Sum.inr_injective fun _ => rfl
  obtain ⟨P, p, w⟩ := k.ev (f := C.comp (.id B)) (g := g.map C *ᵥ X) n1 (standardProductBasis d) (fun m => k.le (l _ (h m))) fun s =>
    k.ofReal_dotProduct n1 (fun t => l _ (u s t)) fun t => poly_bound_generator b (Sum.inl t)
  have q := evaluated_polynomial_bound_system (c := c) (ρ := ρ) b hCardSigmaLe
  rw [w, coe_eval₂Hom, eval₂_eq', coeff_sum]
  refine q.sum (Setup6.up ((support_card_and_exponent_bounds (standardProductBasis n) p.1).trans (baseError.hAll2 (k := 1) b)) (by omega)) fun a v => ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply, ← map_pow, ← map_prod, mul_comm _ (C _), coeff_C_mul]
  refine q.mul (q.le (poly_bound_of_algebraic_constant (p.2 a))) (q.mul (q.fintype_prod_of_card_le hCardSigmaLe fun t => q.pow (poly_bound_generator b t) (exponent_le_of_mem_support2 p.1 v _)) (q.mem_of_eq_zero_or_one_or_neg_one ?_))
  rw [show ∏ t, X t ^ a (.inl t) = monomial (Finsupp.equivFunOnFinite.symm fun t => a (.inl t)) (1 : B) by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_one, one_mul]; rfl, coeff_monomial]
  split_ifs <;> simp
end

theorem aeval_eq_zero_of_equiv {w w' : complexEquality.W} {a a' : σ → ℂ} (h : Eqv complexEquality R w a w' a') {P : MvPolynomial σ AlgNumbers} (p : productCoeff R P) (z : aeval a P = 0) :
    aeval a' P = 0 :=
  let ⟨Q, q, u⟩ := K.R.poly_eval_bounded p ()
  (u a').trans (((h Q (C 0) q (boundedPoly_C (bounded_zero3 (one_le_of_bounded (p.2 0))))).1 (((u a).symm.trans z).trans (eval_C _).symm)).trans (eval_C _))
theorem equiv_aut_comp_injective_reindex {w w' : complexEquality.W} {a a' : σ → ℂ} (h : Eqv complexEquality R w a w' a') (g : ℂ ≃+* ℂ) {s : τ → σ} (i : Function.Injective s) (l : k ≤ R) :
    Eqv complexEquality k w (g ∘ a ∘ s) w' (g ∘ a' ∘ s) := fun P Q p q => by
  have e : ∀ (a : σ → ℂ) (P : MvPolynomial (τ × Unit) ℂ), ev (K := ℂ) (g ∘ a ∘ s) P =
      g (ev (K := ℂ) a (rename (Prod.map s id) (map g.symm.toRingHom P))) := fun a P => by
    refine Eq.symm ((congrArg g ((eval_rename _ _ _).trans (eval_map _ _ _))).trans ((eval₂_comp_left g.toRingHom _ _ P).trans ?_))
    rw [g.toRingHom_comp_symm_toRingHom]; rfl
  have u : ∀ P : MvPolynomial (τ × Unit) ℂ, productCoeff k P → productCoeff R (rename (Prod.map s id) (map g.symm.toRingHom P)) := fun P p =>
    boundedPoly_rename (i.prodMap Function.injective_id) (permutation_expansion_mono ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m =>
      (congrArg (flagWeightsSatisfy k) (coeff_map _ P m)).mpr (K.EqualityExpansion.height_bound_map _ (p.2 m))⟩ l)
  exact (show _ = _ ↔ _ by rw [e, e, g.injective.eq_iff]; rfl).trans ((h _ _ (u P p) (u Q q)).trans
    (show _ ↔ _ = _ by rw [e, e, g.injective.eq_iff]; rfl))
theorem exists_bounded_span_coefficients (b : ScaleAtLeast65536 R) (n : card τ ≤ R) {v : κ → τ → AlgNumbers} {w : τ → AlgNumbers} (h : ∀ t i, flagWeightsSatisfy R (v t i)) (h' : ∀ i, flagWeightsSatisfy R (w i))
    (s : w ∈ Submodule.span AlgNumbers (Set.range v)) : ∃ y : κ → AlgNumbers, (∀ t, flagWeightsSatisfy (A 9 R) (y t)) ∧ ∑ t, y t • v t = w := by
  obtain ⟨β, r, hrInjective, u, l⟩ := exists_linearIndependent' AlgNumbers v
  have := Fintype.ofInjective r hrInjective
  have m : card β ≤ R := (l.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card AlgNumbers)).trans n
  obtain ⟨x, z⟩ := (Submodule.mem_span_range_iff_exists_fun AlgNumbers).1 (u.ge s)
  have q : ∀ (y : β → AlgNumbers) i, aeval (fun t => algebraMap AlgNumbers ℂ (y t)) (∑ t, X t * C (v (r t) i) - C (w i)) = 0 ↔ ∑ t, y t * v (r t) i = w i :=
    fun y i => by simp only [map_sub, map_sum, map_mul, aeval_X, aeval_C, sub_eq_zero, ← (algebraMap AlgNumbers ℂ).injective.eq_iff]
  have c := polynomial_bound_system (K := AlgNumbers) b m
  obtain ⟨y, hYSpec27, y2⟩ := (K.R.exists_boundedCoords_of_complexInvariant b (K.R.funCoordCount m) (j := 4) (S := fun y : β → ℂ => ∀ i, aeval y (∑ t, X t * C (v (r t) i) - C (w i)) = 0)
    (fun _ _ _ _ a p i => aeval_eq_zero_of_equiv a (c.sub2 (c.ofReal_dotProduct (j := 0) m (poly_bound_X (one_le_of_bounded (h' i))) fun t => boundedPoly_C (h _ i)) (c.le (i := 0) (boundedPoly_C (h' i)))) (p i))
    fun i => (q x i).2 (by simpa using congrFun z i)).1
  let y' : β → AlgNumbers := fun t => ⟨y t, K.R.mem_algebraicNumbers_of_flagWeights (y2 (t, ()))⟩
  refine ⟨Function.extend r y' 0, fun t => ?_, (sum_of_injective r hrInjective (fun t => y' t • v (r t)) _ (fun t a => by
    rw [Function.extend_apply' _ _ _ a, Pi.zero_apply, zero_smul]) fun t => by rw [hrInjective.extend_apply]).symm.trans
      (funext fun i => by simpa using (q y' i).1 (hYSpec27 i))⟩
  by_cases a : ∃ s, r s = t
  · obtain ⟨s, rfl⟩ := a
    rw [hrInjective.extend_apply]
    simpa using ((K.R.productCoeff_map_algebraMap_iff (σ := Unit) (Q := C (y' s))).1 (by rw [map_C]; exact boundedPoly_C (y2 (s, ())))).2 0
  · exact (algebraic_bound_system b).mem_of_eq_zero_or_one_or_neg_one (.inl (Function.extend_apply' _ _ _ a))
section
variable {E : Type} [Field E]
theorem exists_clear_inverse_with_degree_bound {L : Type} [Field L] [Algebra E L] (x : σ → L) {b : MvPolynomial σ E} (z : aeval x b ≠ 0) (n : Fintype.card σ ≤ R) (d : b.totalDegree ≤ R)
    {y : MvPolynomial (Option σ) E} (h : y.totalDegree ≤ k) : ∃ c : MvPolynomial σ E, c.totalDegree ≤ R * k + R * k ∧
      aeval x c = aeval x b ^ k * aeval (fun o => o.elim (aeval x b)⁻¹ x) y := by
  have l : ∀ m ∈ y.support, ∀ i, m i ≤ k := fun m q i => (monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans h)
  refine ⟨∑ m ∈ y.support, y.coeff m • ((∏ i, X i ^ m (some i)) * b ^ (k - m none)), totalDegree_finsetSum_le fun m q => (totalDegree_smul_le _ _).trans
    ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ k fun i _ => by
      simpa using l m q _).trans (Nat.mul_le_mul_right k n))) ((totalDegree_pow _ _).trans (mul_comm R k ▸ Nat.mul_le_mul (Nat.sub_le _ _) d)))), ?_⟩
  rw [aeval_def _ y, eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [map_smul, map_mul, map_prod, map_pow, aeval_X, Fintype.prod_option, Option.elim, pow_sub₀ _ z (l m q none), inv_pow]
  rw [Algebra.smul_def]; ring
theorem bounded_power_repr_of_linear_bound (n : Fintype.card σ ≤ R) {f : κ → MvPolynomial σ E} {b : MvPolynomial σ E} (z : b ≠ 0) (h : ∀ i, (f i).totalDegree ≤ R)
    (h' : b.totalDegree ≤ R) {e : ℕ} {c : κ → MvPolynomial σ E} (w : ∑ i, c i * f i = b ^ e)
    (H : ∀ M : Matrix Unit (Option κ) (MvPolynomial (Option σ) E), (∀ i j, (M i j).totalDegree ≤ R + 1) → ∀ x, M *ᵥ x = 1 →
      ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ k) :
    ∃ c : κ → MvPolynomial σ E, (∀ i, (c i).totalDegree ≤ R * k + R * k) ∧ b ^ k = ∑ i, c i * f i := by
  obtain ⟨g, u⟩ := one_sub_dvd_one_sub_pow (X none * rename some b) e
  let M : Matrix Unit (Option κ) _ := of fun _ i => i.elim (1 - X none * rename some b) fun i => rename some (f i)
  have s : M *ᵥ (fun i => i.elim g fun i => X none ^ e * rename some (c i)) = 1 := funext fun _ => by
    have := congrArg (X none ^ e * rename some ·) w
    simp [M, mulVec, dotProduct, ← u, mul_pow, Finset.mul_sum] at this ⊢
    rw [← this, sub_add, sub_eq_self, sub_eq_zero]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨y, hYSpec27, y2⟩ := H M (by
    rintro _ (_ | i)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ((add_le_add (totalDegree_X _).le
        ((totalDegree_rename_le _ _).trans h')).trans_eq (add_comm _ _))))
    · exact (totalDegree_rename_le _ _).trans ((h i).trans R.le_succ)) _ s
  let x (i : σ) := algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (X i)
  have hAevalInj : Function.Injective (aeval x : MvPolynomial σ E →ₐ[E] _) := by
    rw [show (aeval x : MvPolynomial σ E →ₐ[E] _) = IsScalarTower.toAlgHom E _ _ from algHom_ext fun i => aeval_X x i]
    exact IsFractionRing.injective _ _
  clear_value x
  have x0 := (map_ne_zero_iff _ hAevalInj).2 z
  choose c c1 c2 using fun i => exists_clear_inverse_with_degree_bound x x0 n h' (y2 (some i))
  refine ⟨c, c1, hAevalInj ?_⟩
  have := congrArg (aeval fun o : Option σ => o.elim (aeval x b)⁻¹ x) (congrFun (hYSpec27.trans s) ())
  simp only [M, mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim_none, Option.elim_some, map_add, map_sum, map_mul, map_sub, map_one,
    aeval_X, aeval_rename, Function.comp_def, inv_mul_cancel₀ x0, sub_self, zero_mul, zero_add, Pi.one_apply] at this
  rw [map_pow, map_sum, ← mul_one (_ ^ k), ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, c2]; ring
end
theorem normSq2 (b : ScaleAtLeast65536 R) (n : card σ ≤ R) {f c : κ → MvPolynomial σ AlgNumbers} {g : MvPolynomial σ AlgNumbers} (z : g ≠ 0) (h : ∀ i, productCoeff R (f i)) (h' : productCoeff R g)
    (w : ∑ i, c i * f i = g ^ e) : ∃ (e : ℕ) (c : κ → MvPolynomial σ AlgNumbers), (∀ i, productCoeff (A 15 R) (c i)) ∧ g ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := constantLift b (by norm_num)
  have r : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := bounded_power_repr_of_linear_bound (k := A 2 R) n z (fun i => (h i).1) h'.1 w fun M d x s =>
    ((LinearSystem.linear_system_degree_bound_ack (M := M) (b := A 2 R) (constantLift b (j := 1) (by norm_num)) (card_option.trans_le ((Nat.succ_le_succ n).trans r))
      (LinearSystem.rank_le_card_rows (card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq A_succ_eq.symm)).2 x 0
        fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := segmentProfile b (standardProductBasis le_rfl) le_rfl
  have p := polynomial_bound_system (K := AlgNumbers) b n
  have d : ∀ i (m : (c i).support) (y : AlgNumbers), (monomial m.1 y).totalDegree ≤ A 4 R := fun i m y =>
    (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans ((c1 i).trans (ad b u u)))
  let v := fun t : Σ i, (c i).support => monomial t.2.1 1 * f t.1
  have v1 : ∀ t, productCoeff (A 5 R) (v t) := fun t => p.mul ⟨d _ _ _, AlgebraicHeight.monomial_coeff ((algebraic_bound_system b).mem_of_eq_zero_or_one_or_neg_one (.inr (.inl rfl))) _⟩ (p.le (i := 0) (h _))
  have v2 : ∀ y : _ → AlgNumbers, ∑ t, y t • v t = ∑ i, (∑ m : (c i).support, monomial m.1 (y ⟨i, m⟩)) * f i := fun y => by
    simp only [v, Fintype.sum_sigma, Finset.sum_mul, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have g1 : productCoeff (A 5 R) (g ^ A 2 R) := p.le (p.pow (p.le (i := 0) h') le_rfl)
  let L : MvPolynomial σ AlgNumbers →ₗ[AlgNumbers] (σ → Fin (A 5 R + 1)) → AlgNumbers := .pi fun μ => lcoeff AlgNumbers (Finsupp.equivFunOnFinite.symm fun i => μ i)
  obtain ⟨y, hYSpec27, y2⟩ := exists_bounded_span_coefficients (v := fun t => L (v t)) (w := L (g ^ A 2 R)) (hundred_le_lam (j := 6) b) ((AlgebraicHeight.card_exponent_fun_le (standardProductBasis n)).trans (baseError.hAll2 (k := 1) b))
    (fun t _ => (p.le (v1 t)).2 _) (fun _ => (p.le g1).2 _) ((Submodule.mem_span_range_iff_exists_fun AlgNumbers).2
      ⟨fun t => (c t.1).coeff t.2, by
        simp only [← map_smul, ← map_sum, v2, c2]
        exact congrArg L (Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm).symm)⟩)
  rw [A_comp_eq_add] at hYSpec27
  refine ⟨A 2 R, fun i => ∑ m : (c i).support, monomial m.1 (y ⟨i, m⟩), fun i => ⟨totalDegree_finsetSum_le fun m _ => Setup6.up (d _ _ _), fun m => ?_⟩, Eq.trans (sub_eq_zero.1
    (by_contra fun x => ?_)) (v2 y)⟩
  · simp only [coeff_sum, coeff_monomial]
    by_cases a : m ∈ (c i).support
    · rw [Finset.sum_eq_single ⟨m, a⟩ (fun β _ v => if_neg fun x => v (Subtype.ext x)) (by simp), if_pos rfl]
      exact hYSpec27 _
    · exact (algebraic_bound_system b).mem_of_eq_zero_or_one_or_neg_one (.inl (Finset.sum_eq_zero fun β _ => if_neg fun x : β.1 = m => a (x ▸ β.2)))
  · obtain ⟨m, a⟩ := support_nonempty.2 x
    have t := exponent_le_of_mem_support2 ((totalDegree_sub _ _).trans (max_le g1.1 (totalDegree_finsetSum_le fun t _ =>
      (totalDegree_smul_le _ _).trans (v1 t).1))) a
    have := congrFun (show L (g ^ A 2 R - ∑ t, y t • v t) = 0 by simp only [map_sub, map_sum, map_smul, y2, sub_self])
      fun i => ⟨m i, Nat.lt_succ_of_le (t i)⟩
    exact mem_support_iff.1 a (by simpa only [L, LinearMap.pi_apply, lcoeff_apply, Finsupp.equivFunOnFinite_symm_coe, Pi.zero_apply] using this)

end PureShimuraBounds2.C.LocalCoordinateBounds
