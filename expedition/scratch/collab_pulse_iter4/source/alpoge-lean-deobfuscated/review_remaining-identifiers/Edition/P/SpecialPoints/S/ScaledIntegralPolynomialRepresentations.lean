/- Reading edition
Tracks bounds for integral polynomial representations through arithmetic, determinants,
substitution and differentiation, and proves a presentation bound after localization at an
idempotent.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.C.BoxRow
open Matrix MvPolynomial K K.P AlgebraicHeight
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] scale2
omit [Fintype τ] in
theorem pderiv_polynomial_bound {f : MvPolynomial τ ℤ} (p : productCoeff R f) (l : 2 ≤ R) (t : τ) : productCoeff (scale2^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (ground_le_iterated_scale 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact bounded_mul6 (p.2 _) (of_int_cast_abs_le (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact bounded_zero3 ((by omega : 1 ≤ R).trans (ground_le_iterated_scale 4 _))
class logT (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.affineLineGrading j
  h : ∃ f : MvPolynomial τ ℤ, productCoeff (c.affineLineGrading j) f ∧ a = aeval υ f
namespace logT
theorem up (h : logT c υ a i) (l : i ≤ j := by omega) : logT c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨permutation_expansion_mono q.1 (c.up l), q.2⟩⟩
theorem of_dist_le2 (k : ℕ) [h : logT c υ a j] (l : j ≤ k := by decide) : logT c υ a k := h.up l
theorem coord3 [h : levelPowerOperator c (Fintype.card τ) k] (t : τ) : logT c υ (υ t) k := ⟨h.le, X t, poly_bound_X (eq_zero_of_zsmul_eq_zero (c.exists_model_with_given_periods k)) t, (aeval_X _ _).symm⟩
section
variable [levelPowerOperator c (Fintype.card τ) k]
instance int {z : ℤ} [h : levelPowerOperator c z.natAbs i] : logT c υ (z : U) (max k i) := ⟨le_affineLineGrading_of_le c _ _, C z, boundedPoly_C (of_int_cast_abs_le (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (le_affineLineGrading_of_le c _ _))) (eq_zero_of_zsmul_eq_zero (c.exists_model_with_given_periods _))), by simp⟩
instance exists_aux_bound_of_ack_estimates {n : ℕ} [h : levelPowerOperator c n i] : logT c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance topPath : logT c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ exists_aux_bound_of_ack_estimates (h := ⟨Nat.zero_le _⟩)
instance one2 : logT c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ exists_aux_bound_of_ack_estimates (h := ⟨eq_zero_of_zsmul_eq_zero c.hundred_le_lam⟩)
instance slotDegree : logT c υ (2 : U) (max k 0) := exists_aux_bound_of_ack_estimates (n := 2) (h := ⟨eq_zero_of_zsmul_eq_zero c.hundred_le_lam⟩)
variable {t : Finset ι} {f : ι → U} [levelPowerOperator c t.card i]
theorem sum2 (h : ∀ x ∈ t, logT c υ (f x) j) : logT c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨le_affineLineGrading_of_le c _ _, ∑ x ∈ t, g x, permutation_expansion_mono (poly_bound_sum_monomials (le_affineLineGrading_of_le c _ _) p) (c.intStep _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem abelianProd (h : ∀ x ∈ t, logT c υ (f x) j) : logT c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨le_affineLineGrading_of_le c _ _, ∏ x ∈ t, g x, permutation_expansion_mono (boundedPoly_prod (le_affineLineGrading_of_le c _ _) (le_affineLineGrading_of_le c _ _) p) (c.intStep _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, logT c υ (f x) j] : logT c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := sum2 fun x _ => h x
instance [h : ∀ x, logT c υ (f x) j] : logT c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := abelianProd fun x _ => h x
end
section
variable [h : logT c υ a i] [h' : logT c υ b j]
instance ite3 {p : Prop} {_ : Decidable p} : logT c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : logT c υ (a + b) (max i j + 1) := by
  have : levelPowerOperator c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : logT c υ (∑ x : Bool, if x then a else b) _).up
instance mul : logT c υ (a * b) (max i j + 1) := by
  have : levelPowerOperator c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : logT c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance neg2 : logT c υ (-a) (i + 1) := by
  have : levelPowerOperator c (Fintype.card τ) i := ⟨h.n⟩
  have : levelPowerOperator c (-1 : ℤ).natAbs 0 := ⟨eq_zero_of_zsmul_eq_zero c.hundred_le_lam (k := 1)⟩
  simpa using (inferInstance : logT c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [levelPowerOperator c n j] : logT c υ (a ^ n) (max i j + 1) := by
  have : levelPowerOperator c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : logT c υ (∏ _ ∈ Finset.range n, a) _).up
instance sub2 : logT c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [levelPowerOperator c (Fintype.card τ) k] {n : ℕ} [levelPowerOperator c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, logT c υ (M p q) j]
instance det : logT c υ M.det (max k (max i j) + 3) := by
  have : levelPowerOperator c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := levelPowerOperator.isFormula_congr Fintype.card_perm
  have (e : ℤˣ) : levelPowerOperator c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (eq_zero_of_zsmul_eq_zero c.hundred_le_lam)⟩
  rw [det_apply']
  exact up inferInstance
instance adjoin_eq_ev {p q} : logT c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : logT c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : levelPowerOperator c (Fintype.card τ) j] (h : logT c x a' j) (h' : ∀ t, logT c υ (ψ (x t)) j)
include h h'
theorem ev : logT c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨le_affineLineGrading_of_le c _ _, bind₁ g f, permutation_expansion_mono (boundedPoly_bind n.le h.n (eq_zero_of_zsmul_eq_zero (c.exists_model_with_given_periods j)) q p) (c.intStep _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem apply_derivation (d : Derivation ℤ U U) (hd : ∀ t, logT c υ (d (ψ (x t))) j) : logT c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : logT c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨le_affineLineGrading_of_le c _ _⟩) ⟨h.n.trans c.up, _,
    permutation_expansion_mono (pderiv_polynomial_bound p (eq_zero_of_zsmul_eq_zero (c.exists_model_with_given_periods j)) t) (c.intStep _ 4), rfl⟩ fun t => (h' t).up
  have : levelPowerOperator c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem budget [n : levelPowerOperator c (Fintype.card τ) j] [levelPowerOperator c R 0] {f : MvPolynomial τ ℤ} (h : SizeAtMost2 R f) : logT c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (le_affineLineGrading_of_le c _ _), fun m => of_int_cast_abs_le (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (le_affineLineGrading_of_le c _ _))) (eq_zero_of_zsmul_eq_zero (c.exists_model_with_given_periods _))⟩, rfl⟩
theorem toSubmodule2 (h : logT c υ a j) : SubmoduleReindexing (c.affineLineGrading (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (everyAtom.algebraic_height_properties _ _ (height_bound_map (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (le_affineLineGrading_of_le c (c.affineLineGrading j + 1) _))⟩, q.2⟩
theorem toC (h : logT c υ a j) : ∃ f : MvPolynomial τ ℂ, productCoeff (c.affineLineGrading j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact height_bound_map _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end logT

theorem exists_bounded_coeffs_det_ne_zero (defectIdeal : LatticeIndexBound) {α : Type} [FiniteCoords ℂ α] (g : ScaleAtLeast65536 R) (n : lexKey ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : coeffBound2 R S)
    {a : α} {b : MvPolynomial τ ℂ} (exists_injective_family_of_distinct_fibers : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((defectIdeal α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (eqv_symm2 e) u)).2 _ (Set.mem_insert _ _)).1
  refine exists_injective_family_of_distinct_fibers ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem presentation_bound_localize_idempotent (defectIdeal : LatticeIndexBound) (g : ScaleAtLeast65536 R) (h : BoundedGeneratingFamily R υ) {e : U} (he : IsIdempotentElem e) :
    BoundedGeneratingFamily (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, hTopSpec⟩ := h
  have l := le_ack_iterate2 10 R
  refine ⟨n.trans (le_ack_iterate2 _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, hZDef⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have mem_baseChange_of_double_centralizer : coeffBound2 (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : levelPowerOperator (hcLe3 g) (Fintype.card τ) 0 := ⟨n⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 g) (hZDef ▸ hTopSpec : coeffBound2 R Z)).comp
    exact predicate_bound_at_level (hcLe3 g) 10
  subst hZDef
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := predicate_bound_mono hTopSpec (le_ack_iterate2 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, hqMinimal, hqLe⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := predicate_bound_mono (zero_locus_bound_of_bounded_generators ((g.trans l).trans (le_ack_iterate2 9 _)) ((n.trans l).trans (le_ack_iterate2 9 _)) (((defectIdeal Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) mem_baseChange_of_double_centralizer).2 q (.inr hqMinimal)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E hqLe
  have hxeOne : x' e = 1 := by
    refine ((hqMinimal.1.1.mem_or_mem (hqMinimal.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (hqLe u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (hxeOne ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end PureShimuraBounds2.C.BoxRow
