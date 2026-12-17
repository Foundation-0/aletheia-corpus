/- Reading edition
Extends bounded-complexity predicate closure properties to arbitrary algebraically closed
fields of characteristic zero and proves uniform bounds on the count, degree, and
coefficient complexity of minimal primes of vanishing ideals.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialAndFieldStatements
import P.SpecialPoints.C.ComplexDefinabilityAndIdealBounds
import P.SpecialPoints.A.AckermannLinearSystemDegreeBound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.K.SupportingConsequences.AdditionalContext
open MvPolynomial Matrix Set Function
open scoped Classical
abbrev coeffBound2 (F : Type) [Field F] {α : Type} [FiniteCoords F α] (R : ℕ) (S : α → Prop) : Prop := isTypeInvariant (ImportedFramework.equalityComparison F) R fun _ => S
variable {F : Type} [Field F] {α β σ ι : Type} [FiniteCoords F α] [FiniteCoords F β] {R R' d : ℕ} {S S' : α → Prop}
theorem alg_bound_mono {z : F} (l : R ≤ R') (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem alg_bound_nat_cast {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : flagWeightsSatisfy R (n : F) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem poly_bound_sum_monomials {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    productCoeff R (∑ μ, monomial (m μ) (1 : F)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact alg_bound_nat_cast ((Finset.card_filter_le _ _).trans c) p⟩
theorem poly_bound_X (p : 1 ≤ R) (i : ι) : productCoeff R (X i : MvPolynomial ι F) := by
  simpa [X] using poly_bound_sum_monomials (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem poly_bound_zero (p : 1 ≤ R) : productCoeff R (0 : MvPolynomial ι F) := by simpa using poly_bound_sum_monomials (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem poly_bound_one (p : 1 ≤ R) : productCoeff R (1 : MvPolynomial ι F) := by simpa using poly_bound_sum_monomials (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem definable_mono (l : R ≤ R') (h : coeffBound2 F R S) : coeffBound2 F R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => alg_bound_mono l (p.2 m)⟩ ⟨q.1.trans l, fun m => alg_bound_mono l (q.2 m)⟩
theorem definable_imp (h : coeffBound2 F R S) (h' : coeffBound2 F R S') : coeffBound2 F R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem definable_and (h : coeffBound2 F R S) (h' : coeffBound2 F R S') : coeffBound2 F R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem definable_or (h : coeffBound2 F R S) (h' : coeffBound2 F R S') : coeffBound2 F R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem definable_iForall {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, coeffBound2 F R (S i)) : coeffBound2 F R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem definable_eq_eval {P Q} (p : productCoeff R P) (q : productCoeff R Q) {f g : α → F} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : coeffBound2 F R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem definable_comp_coord_inj (p : 1 ≤ R) (h : coeffBound2 F R S) (f : β → α) {j : FiniteCoords.ι F α → FiniteCoords.ι F β} (i : Injective j) (c : ∀ b, FiniteCoords.e b ∘ j = FiniteCoords.e (f b)) :
    coeffBound2 F R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, productCoeff R P → productCoeff R (rename j P : MvPolynomial _ F) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (poly_bound_zero p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem definable_exists (adjugateTracePairing : equivalenceExtension (ImportedFramework.equalityComparison F)) (b : ScaleAtLeast65536 R) (p : lexKey F α ≤ R) (q : lexKey F β ≤ R) {S : α × β → Prop} (h : coeffBound2 F R S) :
    coeffBound2 F (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (adjugateTracePairing α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem definable_forall (adjugateTracePairing : equivalenceExtension (ImportedFramework.equalityComparison F)) (b : ScaleAtLeast65536 R) (p : lexKey F α ≤ R) (q : lexKey F β ≤ R) {S : α × β → Prop} (h : coeffBound2 F R S) :
    coeffBound2 F (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (adjugateTracePairing α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem coord_dim_prod : lexKey F (α × β) = lexKey F α + lexKey F β := Fintype.card_sum
theorem coord_dim_pi [Fintype σ] : lexKey F (σ → F) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
variable [Fintype σ]
theorem definable_snd_apply_eq_eval (p : 1 ≤ R) (j : σ) {Q} (q : productCoeff R Q) {g : α × (σ → F) → F} (b : ∀ x, ev x Q = g x) : coeffBound2 F R fun t => t.2 j = g t :=
  definable_eq_eval (α := α × (σ → F)) (P := (X (Sum.inr (j, ())) : MvPolynomial (FiniteCoords.ι F α ⊕ σ × Unit) F)) (poly_bound_X p _) q (fun _ => by exact eval_X _) b
theorem definable_snd_apply_eq_fst_snd (p : 1 ≤ R) (j : σ) : coeffBound2 F R fun t : (α × (σ → F)) × (σ → F) => t.2 j = t.1.2 j :=
  definable_snd_apply_eq_eval (α := α × (σ → F)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((FiniteCoords.ι F α ⊕ σ × Unit) ⊕ σ × Unit) F)) (poly_bound_X p _)
    fun _ => by exact eval_X _
theorem definable_aeval_poly_eq_zero (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    coeffBound2 F R fun u : ((σ → Fin (d + 1)) → F) × (σ → F) => aeval u.2 (polyOfCoeffs d u.1) = 0 :=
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
theorem small [IsAlgClosed F] (adjugateTracePairing : equivalenceExtension (ImportedFramework.equalityComparison F)) (wt : boundedFiberWitnesses (ImportedFramework.equalityComparison F)) (b : ScaleAtLeast65536 R) {S : α × (σ → F) → Prop} (h : coeffBound2 F R S) (s : Fintype.card σ ≤ R)
    (c : lexKey F α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (g : (σ → Fin (d + 1)) → F) {i Z v} {U : Set ((σ → Fin (d + 1)) → F)}
    (e : ∀ v, polyOfCoeffs d g * polyOfCoeffs d v ∈ vanishingIdeal F {x | S (a, x)} ↔ v ∈ U) (u : IsNormalizedAt U i Z v ∧ ∀ c', IsNormalizedAt U i Z c' → c' = v) :
    firstRadius F (A 5 R) a v := by
  have p := le_of_add_le_left t
  have z := definable_aeval_poly_eq_zero (F := F) (le_of_add_le_right c) t
  have c1 : lexKey F ((σ → Fin (d + 1)) → F) ≤ R := coord_dim_pi.trans_le (le_of_add_le_right c)
  have c2 : lexKey F (α × ((σ → Fin (d + 1)) → F)) ≤ R := by rw [coord_dim_prod, coord_dim_pi]; exact le_of_add_le_left c
  have hDimLe : lexKey F ((α × ((σ → Fin (d + 1)) → F)) × ((σ → Fin (d + 1)) → F)) ≤ R := by rwa [coord_dim_prod, coord_dim_prod, coord_dim_pi]
  have l := fun j {x} (h : x ≤ R) => h.trans (le_ack_iterate2 j R)
  have h1 : coeffBound2 F (A 1 R) fun t : (α × _) × _ => IsNormalizedAt {v | polyOfCoeffs d t.1.2 * polyOfCoeffs d v ∈ vanishingIdeal F {x | S (t.1.1, x)}} i Z t.2 := by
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
  have c0 : lexKey F α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | polyOfCoeffs d g * polyOfCoeffs d v ∈ vanishingIdeal F {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal F {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | IsNormalizedAt {v | polyOfCoeffs d v ∈ sInf 𝒮} i Z v ∧ ∀ c', IsNormalizedAt {v | polyOfCoeffs d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (polyOfCoeffs d g ∉ ·)) (by
          simp only [mul_mem_vanishingIdeal_iff] at w; exact w))).1
  rw [iter_bound_add] at r
  exact r
def IsRootOfBoundedPoly (R : ℕ) (x : F) : Prop := ∃ P : MvPolynomial (FiniteCoords.ι F (Unit × F)) F, productCoeff R P ∧ ev ((), x) P = 0 ∧ ∃ t : F, ev ((), t) P ≠ 0
theorem vanishingIdeal_minimalPrimes_ncard_and_generators [IsAlgClosed F] [CharZero F] (b : ScaleAtLeast65536 R) (s : Fintype.card σ ≤ R) {S : Set (σ → F)} {𝓕 : Finset (MvPolynomial σ F)}
    (p1 : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) (p2 : ∀ f ∈ 𝓕, f.totalDegree ≤ R) (dyadic_theta_dependence_of_components : 𝓕.card ≤ R) :
    (vanishingIdeal F S).minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert (vanishingIdeal F S) (vanishingIdeal F S).minimalPrimes, q = Lower q (A 4 R) ∧
      (equivalenceExtension (ImportedFramework.equalityComparison F) → boundedFiberWitnesses (ImportedFramework.equalityComparison F) → coeffBound2 F R (fun t : Unit × (σ → F) => t.2 ∈ S) →
        q ≤ Ideal.span {f ∈ q | f.totalDegree ≤ A 8 R ∧ ∀ m, f.coeff m = 0 ∨ IsRootOfBoundedPoly (A 8 R) (f.coeff m)}) := by
  have K : ∀ x, R ≤ x → SyzygyDegreeBound F x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (PureShimuraBounds2.LinearSystem.polynomial_matrix_degree_bounds F σ μ ν x M (b.trans l) p q r).1
  have c : lexKey F Unit ≤ R := (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  unfold ScaleAtLeast65536 at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have hELeY : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have hRLeY : R ≤ Y := (relativeMass le_rfl).trans hELeY
  have hELeB : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have hRLeB : R ≤ B := hRLeY.trans ((relativeMass le_rfl).trans hELeB)
  have e1 : E 2 R ≤ Y := (le_tower_add le_rfl 3).trans hELeY
  have d1 : Y + E 2 R ≤ E 1 Y := add_le_tower_succ2 (j := 0) le_rfl e1
  obtain ⟨n, q⟩ := curve_valuation_ratio_cases (S := S) (𝓕 := 𝓕) (d := R) (e := E 2 R) (N := E 6 Y) p1 p2 (by omega) (hY ▸ K (E 5 R) (relativeMass le_rfl)) (hB ▸ K (E 8 Y) (relativeMass hRLeY))
    (pow_le_tower_succ (relativeMass le_rfl) (pow_le_tower_succ (j := 0) (relativeMass (by omega)) s)) (mul_le_towerE_succ (pow_le_tower_succ (relativeMass (by omega)) (relativeMass (dyadic_theta_dependence_of_components.trans hRLeY))) (relativeMass e1)) (relativeMass s) (mul_le_towerE_succ (le_tower_add le_rfl 2) (add_le_tower_succ2 (add_le_tower_succ2 le_rfl le_rfl) (le_tower_add le_rfl 1)))
    (relativeMass (s.trans hRLeY)) (le_tower_add (mul_le_towerE_succ (relativeMass (s.trans hRLeY)) d1) 6) (add_le_tower_succ2 (mul_le_towerE_succ le_rfl (le_tower_add (pow_le_tower_succ (add_le_tower_succ2 d1 (relativeMass (by omega))) (relativeMass (s.trans hRLeY))) 3))
      (relativeMass (by omega))) ((le_tower_add d1 7).trans hELeB) ((le_tower_add (mul_le_towerE_succ le_rfl (le_tower_add d1 5)) 1).trans hELeB)
  have t : E 4 B ≤ A 3 R := hB ▸ (towerE_ack_six_le 4 _).trans (ack_mono_right 6 ((add_le_tower_succ2 le_rfl (relativeMass (by omega))).trans (hY ▸ (towerE_ack_six_le 9 _).trans
    (ack_mono_right 6 ((add_le_tower_succ2 le_rfl (relativeMass (by omega))).trans (towerE_le_ack_six (by omega)))))))
  have hBLeA : B ≤ A 4 R := ((relativeMass le_rfl).trans t).trans (iter_bound_add 1 3 R ▸ le_ack_iterate2 1 _)
  refine ⟨n.trans (((le_tower_add le_rfl 2).trans hELeB).trans hBLeA), fun p u => ⟨((q p u).1.trans_le (truncation_mono le_rfl hBLeA)).antisymm lower_le, fun adjugateTracePairing wt h =>
    (ideal_le_span_of_comap_le (q p u).1 (le_span_unique_normalized _)).trans (Ideal.span_mono ?_)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact pow_le_tower_succ (add_le_tower_succ2 (j := 0) le_rfl (relativeMass (by omega))) (relativeMass (s.trans hRLeB))
  have m := (le_tower_add (add_le_tower_succ2 (relativeMass (show 1 ≤ B by omega)) (mul_le_towerE_succ (j := 0) (s.trans hRLeB) le_rfl)) 2).trans t
  have := small adjugateTracePairing wt (b.trans (le_ack_iterate2 3 R)) (definable_mono (le_ack_iterate2 3 R) h) (s.trans (le_ack_iterate2 3 R)) ((add_le_tower_succ2 (add_le_tower_succ2 (relativeMass (c.trans hRLeB)) k) (le_tower_add k 1)).trans t) m
    (a := ()) _ (fun v => by rw [boxPoly_coeffs_eq_self g1]; exact g2 _) w
  rw [iter_bound_add] at this
  replace m := m.trans (iter_bound_add 5 3 R ▸ le_ack_iterate2 5 _)
  exact ⟨w.1.1, (totalDegree_boxPoly_le v).trans (le_of_add_le_right m), fun n => (exponent_or_coeff_boxPoly_zero v n).elim (fun ⟨μ, e⟩ => .inr (e ▸ (coeff_boxPoly_exponent v μ).symm ▸ this (μ, ())))
    fun z => .inl z.2⟩

end PureShimuraBounds2.K.SupportingConsequences.AdditionalContext
