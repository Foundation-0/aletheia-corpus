/- Reading edition
Develops closure properties for bounded-complexity algebraic predicates over ℂ including
quantifier projection and coordinate pullbacks, then applies them to bound algebraic
complexity of generators for vanishing-ideal minimal primes.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.D.DegreeBoundsForMinimalPrimesOfVarieties

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.K.SupportingConsequences
open MvPolynomial Matrix Set Function
open scoped Classical
variable {α β σ ι : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] {R R' d : ℕ} {S S' : α → Prop}

theorem alg_bound_mono {z : ℂ} (l : R ≤ R') (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem alg_bound_nat_cast {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : flagWeightsSatisfy R (n : ℂ) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem poly_bound_sum_monomials {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    productCoeff R (∑ μ, monomial (m μ) (1 : ℂ)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact alg_bound_nat_cast ((Finset.card_filter_le _ _).trans c) p⟩
theorem poly_bound_X (p : 1 ≤ R) (i : ι) : productCoeff R (X i : MvPolynomial ι ℂ) := by
  simpa [X] using poly_bound_sum_monomials (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem poly_bound_zero (p : 1 ≤ R) : productCoeff R (0 : MvPolynomial ι ℂ) := by simpa using poly_bound_sum_monomials (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem poly_bound_one (p : 1 ≤ R) : productCoeff R (1 : MvPolynomial ι ℂ) := by simpa using poly_bound_sum_monomials (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem definable_mono (l : R ≤ R') (h : coeffBound2 R S) : coeffBound2 R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => alg_bound_mono l (p.2 m)⟩ ⟨q.1.trans l, fun m => alg_bound_mono l (q.2 m)⟩
theorem definable_imp (h : coeffBound2 R S) (h' : coeffBound2 R S') : coeffBound2 R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem definable_and (h : coeffBound2 R S) (h' : coeffBound2 R S') : coeffBound2 R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem definable_or (h : coeffBound2 R S) (h' : coeffBound2 R S') : coeffBound2 R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem definable_iForall {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, coeffBound2 R (S i)) : coeffBound2 R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem definable_eq_eval {P Q} (p : productCoeff R P) (q : productCoeff R Q) {f g : α → ℂ} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : coeffBound2 R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem definable_comp_coord_inj (p : 1 ≤ R) (h : coeffBound2 R S) (f : β → α) {j : FiniteCoords.ι ℂ α → FiniteCoords.ι ℂ β} (i : Injective j) (c : ∀ b, FiniteCoords.e b ∘ j = FiniteCoords.e (f b)) :
    coeffBound2 R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, productCoeff R P → productCoeff R (rename j P : MvPolynomial _ ℂ) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (poly_bound_zero p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem definable_exists (adjugateTracePairing : complexEquivalenceExtension) (b : ScaleAtLeast65536 R) (p : lexKey ℂ α ≤ R) (q : lexKey ℂ β ≤ R) {S : α × β → Prop} (h : coeffBound2 R S) :
    coeffBound2 (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (adjugateTracePairing α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem definable_forall (adjugateTracePairing : complexEquivalenceExtension) (b : ScaleAtLeast65536 R) (p : lexKey ℂ α ≤ R) (q : lexKey ℂ β ≤ R) {S : α × β → Prop} (h : coeffBound2 R S) :
    coeffBound2 (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (adjugateTracePairing α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem coord_dim_prod : lexKey ℂ (α × β) = lexKey ℂ α + lexKey ℂ β := Fintype.card_sum
theorem coord_dim_pi [Fintype σ] : lexKey ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
theorem le_ack_iterate2 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem iter_bound_add (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem sum_swap_right_injective {a b c : Type} : Injective (Sum.elim (Sum.map .inl id) (.inl ∘ .inr) : (a ⊕ b) ⊕ c → (a ⊕ c) ⊕ b) := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp
variable [Fintype σ]
theorem definable_snd_apply_eq_eval (p : 1 ≤ R) (j : σ) {Q} (q : productCoeff R Q) {g : α × (σ → ℂ) → ℂ} (b : ∀ x, ev x Q = g x) : coeffBound2 R fun t => t.2 j = g t :=
  definable_eq_eval (α := α × (σ → ℂ)) (P := (X (Sum.inr (j, ())) : MvPolynomial (FiniteCoords.ι ℂ α ⊕ σ × Unit) ℂ)) (poly_bound_X p _) q (fun _ => by exact eval_X _) b
theorem definable_snd_apply_eq_fst_snd (p : 1 ≤ R) (j : σ) : coeffBound2 R fun t : (α × (σ → ℂ)) × (σ → ℂ) => t.2 j = t.1.2 j :=
  definable_snd_apply_eq_eval (α := α × (σ → ℂ)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((FiniteCoords.ι ℂ α ⊕ σ × Unit) ⊕ σ × Unit) ℂ)) (poly_bound_X p _)
    fun _ => by exact eval_X _
theorem definable_aeval_poly_eq_zero (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    coeffBound2 R fun u : ((σ → Fin (d + 1)) → ℂ) × (σ → ℂ) => aeval u.2 (polyOfCoeffs d u.1) = 0 :=
  definable_eq_eval (poly_bound_sum_monomials (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (sum_exponents_le_card_mul2 μ)).trans t) (poly_bound_zero (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small (adjugateTracePairing : complexEquivalenceExtension) (wt : complexFiberWitnesses) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) (b : ScaleAtLeast65536 R) {S : α × (σ → ℂ) → Prop} (h : coeffBound2 R S) (s : Fintype.card σ ≤ R)
    (c : lexKey ℂ α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (al : hasBoundedCoords ℂ R a) (g : (σ → Fin (d + 1)) → ℂ) {i Z v} {U : Set ((σ → Fin (d + 1)) → ℂ)}
    (e : ∀ v, polyOfCoeffs d g * polyOfCoeffs d v ∈ vanishingIdeal ℂ {x | S (a, x)} ↔ v ∈ U) (u : IsNormalizedAt U i Z v ∧ ∀ c', IsNormalizedAt U i Z c' → c' = v) (μ) :
    flagWeightsSatisfy (A 6 R) (v μ) := by
  have p := le_of_add_le_left t
  have z := definable_aeval_poly_eq_zero (le_of_add_le_right c) t
  have c1 : lexKey ℂ ((σ → Fin (d + 1)) → ℂ) ≤ R := coord_dim_pi.trans_le (le_of_add_le_right c)
  have c2 : lexKey ℂ (α × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rw [coord_dim_prod, coord_dim_pi]; exact le_of_add_le_left c
  have hDimLe : lexKey ℂ ((α × ((σ → Fin (d + 1)) → ℂ)) × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rwa [coord_dim_prod, coord_dim_prod, coord_dim_pi]
  have l := fun j {x} (h : x ≤ R) => h.trans (le_ack_iterate2 j R)
  have h1 : coeffBound2 (A 1 R) fun t : (α × _) × _ => IsNormalizedAt {v | polyOfCoeffs d t.1.2 * polyOfCoeffs d v ∈ vanishingIdeal ℂ {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [IsNormalizedAt, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact definable_and (definable_forall adjugateTracePairing b hDimLe (coord_dim_pi.trans_le s) (definable_imp (definable_comp_coord_inj p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (definable_or (definable_comp_coord_inj p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (definable_comp_coord_inj p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (definable_and (definable_snd_apply_eq_eval (l 1 p) i (poly_bound_one (l 1 p)) fun _ => map_one _) (definable_iForall fun j => definable_iForall fun _ =>
        definable_snd_apply_eq_eval (l 1 p) j (poly_bound_zero (l 1 p)) fun _ => map_zero _))
  have h2 := definable_and (definable_mono (le_ack_iterate2 1 _) h1) (definable_forall adjugateTracePairing (l 1 b) (l 1 hDimLe) (l 1 c1) (definable_imp (definable_comp_coord_inj (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (definable_iForall (definable_snd_apply_eq_fst_snd (l 1 p)))))
  rw [iter_bound_add] at h2
  have h3 := definable_exists adjugateTracePairing (l 2 b) (l 2 c2) (l 2 c1) (definable_comp_coord_inj (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) sum_swap_right_injective fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [iter_bound_add] at h3
  have c0 : lexKey ℂ α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | polyOfCoeffs d g * polyOfCoeffs d v ∈ vanishingIdeal ℂ {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | IsNormalizedAt {v | polyOfCoeffs d v ∈ sInf 𝒮} i Z v ∧ ∀ c', IsNormalizedAt {v | polyOfCoeffs d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (polyOfCoeffs d g ∉ ·)) (by
          simp only [mul_mem_vanishingIdeal_iff] at w; exact w))).1
  rw [iter_bound_add] at r
  exact iter_bound_add 1 5 R ▸ mem_roots_map_of_eval_eq_zero.1 _ _ _ (l 5 b) (l 5 c0) (l 5 c1) a v (fun j => alg_bound_mono (le_ack_iterate2 5 R) (al j)) r (μ, ())
theorem defectIdeal (he : polynomialMatrixDegreeBounds) (fl : boundedPrimitiveElementStatement) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) (adjugateTracePairing : complexEquivalenceExtension) (wt : complexFiberWitnesses) : LatticeIndexBound := fun α σ _ _ R S a b c s h => by
  have K : ∀ x, R ≤ x → SyzygyDegreeBound ℂ x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (he ℂ σ μ ν x M (b.trans l) p q r).1
  obtain ⟨f1, f2, -⟩ := fl R {z | flagWeightsSatisfy R z} b fun _ => id
  obtain ⟨𝒯, p1, p2, hTSpec⟩ : ∃ 𝒯 : Finset (MvPolynomial (FiniteCoords.ι ℂ (α × (σ → ℂ))) ℂ), (∀ P, productCoeff R P → P ∈ 𝒯) ∧ (∀ P ∈ 𝒯, P.totalDegree ≤ R) ∧
      𝒯.card ≤ ack 6 R ^ (R + 1) ^ (lexKey ℂ α + Fintype.card σ) := ⟨((Fintype.piFinset fun _ => f1.toFinset).image
      (polyOfCoeffs (σ := FiniteCoords.ι ℂ (α × (σ → ℂ))) R)).filter (·.totalDegree ≤ R),
    fun P u => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun _ => f1.mem_toFinset.2 (u.2 _), boxPoly_coeffs_eq_self u.1⟩, u.1⟩,
      fun P u => (Finset.mem_filter.1 u).2, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← ncard_eq_toFinset_card _ f1,
          ← coord_dim_pi (σ := σ), ← coord_dim_prod]
        exact Nat.pow_le_pow_left f2 _))⟩
  obtain ⟨φ, hDegLe, hPhiSpec⟩ : ∃ φ : MvPolynomial (FiniteCoords.ι ℂ (α × (σ → ℂ))) ℂ → MvPolynomial σ ℂ, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ x P, aeval x (φ P) = ev (a, x) P := ⟨aeval (Sum.elim (fun i => C (FiniteCoords.e a i)) fun t : σ × Unit => X t.1), totalDegree_aeval_linear_le4 (by
    rintro (_ | _)
    exacts [(totalDegree_C _).trans_le zero_le_one, (totalDegree_X _).le]), fun x P => (comp_aeval_apply _ (aeval x) P).trans
      (congrArg (eval · P) (funext (by
        rintro (_ | _)
        exacts [aeval_C _ _, aeval_X _ _])))⟩
  unfold ScaleAtLeast65536 at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have hELeY : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have hRLeY : R ≤ Y := (relativeMass le_rfl).trans hELeY
  have hELeB : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have hRLeB : R ≤ B := hRLeY.trans ((relativeMass le_rfl).trans hELeB)
  have e1 : E 2 R ≤ Y := (le_tower_add le_rfl 3).trans hELeY
  have d1 : Y + E 2 R ≤ E 1 Y := add_le_tower_succ2 (j := 0) le_rfl e1
  replace hTSpec : 𝒯.card ≤ E 3 Y := hTSpec.trans (pow_le_tower_succ (relativeMass (hY ▸ ack_mono_right 6 (relativeMass le_rfl))) (pow_le_tower_succ (add_le_tower_succ2 (j := 0) hRLeY (relativeMass (by omega)))
    (add_le_tower_succ2 (j := 0) (c.trans hRLeY) (s.trans hRLeY))))
  obtain ⟨n, q⟩ := curve_valuation_ratio_cases (S := {x | S (a, x)}) (𝓕 := (𝒯 ×ˢ 𝒯).image fun t => φ t.1 - φ t.2) (d := R) (e := E 2 R) (N := E 6 Y) (fun x u x' v =>
    h () _ () _ (fun P Q p q => by simpa only [map_sub, hPhiSpec, sub_eq_zero, complexEquality] using v _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
      (p1 P p) (p1 Q q)))) u) (Finset.forall_mem_image.2 fun t u => totalDegree_sub_le_of_le ((hDegLe _).trans (p2 _ (Finset.mem_product.1 u).1))
        ((hDegLe _).trans (p2 _ (Finset.mem_product.1 u).2))) (by omega) (hY ▸ K (E 5 R) (relativeMass le_rfl)) (hB ▸ K (E 8 Y) (relativeMass hRLeY))
    (pow_le_tower_succ (relativeMass le_rfl) (pow_le_tower_succ (j := 0) (relativeMass (by omega)) s)) (mul_le_towerE_succ (pow_le_tower_succ (relativeMass (by omega)) (Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (mul_le_towerE_succ hTSpec hTSpec)))) (relativeMass e1)) (relativeMass s) (mul_le_towerE_succ (le_tower_add le_rfl 2) (add_le_tower_succ2 (add_le_tower_succ2 le_rfl le_rfl) (le_tower_add le_rfl 1)))
    (relativeMass (s.trans hRLeY)) (le_tower_add (mul_le_towerE_succ (relativeMass (s.trans hRLeY)) d1) 6) (add_le_tower_succ2 (mul_le_towerE_succ le_rfl (le_tower_add (pow_le_tower_succ (add_le_tower_succ2 d1 (relativeMass (by omega))) (relativeMass (s.trans hRLeY))) 3))
      (relativeMass (by omega))) ((le_tower_add d1 7).trans hELeB) ((le_tower_add (mul_le_towerE_succ le_rfl (le_tower_add d1 5)) 1).trans hELeB)
  have t : E 4 B ≤ A 3 R := hB ▸ (towerE_ack_six_le 4 _).trans (ack_mono_right 6 ((add_le_tower_succ2 le_rfl (relativeMass (by omega))).trans (hY ▸ (towerE_ack_six_le 9 _).trans
    (ack_mono_right 6 ((add_le_tower_succ2 le_rfl (relativeMass (by omega))).trans (towerE_le_ack_six (by omega)))))))
  have hBLeA : B ≤ A 4 R := ((relativeMass le_rfl).trans t).trans (iter_bound_add 1 3 R ▸ le_ack_iterate2 1 _)
  refine ⟨n.trans (((le_tower_add le_rfl 2).trans hELeB).trans hBLeA), fun p u => ⟨((q p u).1.trans_le (truncation_mono le_rfl hBLeA)).antisymm lower_le, fun al =>
    ((ideal_le_span_of_comap_le (q p u).1 (le_span_unique_normalized _)).trans (Ideal.span_mono ?_)).antisymm (Ideal.span_le.2 fun _ => And.left)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact pow_le_tower_succ (add_le_tower_succ2 (j := 0) le_rfl (relativeMass (by omega))) (relativeMass (s.trans hRLeB))
  have m := (le_tower_add (add_le_tower_succ2 (relativeMass (show 1 ≤ B by omega)) (mul_le_towerE_succ (j := 0) (s.trans hRLeB) le_rfl)) 2).trans t
  have := small adjugateTracePairing wt mem_roots_map_of_eval_eq_zero (b.trans (le_ack_iterate2 3 R)) (definable_mono (le_ack_iterate2 3 R) h) (s.trans (le_ack_iterate2 3 R)) ((add_le_tower_succ2 (add_le_tower_succ2 (relativeMass (c.trans hRLeB)) k) (le_tower_add k 1)).trans t) m
    (fun j => alg_bound_mono (le_ack_iterate2 3 R) (al j)) _ (fun v => by rw [boxPoly_coeffs_eq_self g1]; exact g2 _) w
  rw [iter_bound_add] at this
  replace m := m.trans (iter_bound_add 6 3 R ▸ le_ack_iterate2 6 _)
  exact ⟨w.1.1, (totalDegree_boxPoly_le v).trans (le_of_add_le_right m), fun n => (exponent_or_coeff_boxPoly_zero v n).elim (fun ⟨μ, e⟩ => e ▸ (coeff_boxPoly_exponent v μ).symm ▸ this μ)
    fun z => z.2.symm ▸ (poly_bound_zero (le_of_add_le_left m)).2 n⟩

end PureShimuraBounds2.K.SupportingConsequences
