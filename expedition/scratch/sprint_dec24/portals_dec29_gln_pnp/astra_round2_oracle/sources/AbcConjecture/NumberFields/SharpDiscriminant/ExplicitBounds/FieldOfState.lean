module
public import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.StateStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
open AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas Polynomial IntermediateField Module

namespace FieldAboveModelBound

theorem expTower_succ (k b : ℕ) : expTower (k + 1) b = 2 ^ expTower k b := by
  rw [expTower, expTower, Function.iterate_succ_apply']

theorem expTower_zero (b : ℕ) : expTower 0 b = b + 1 := rfl

theorem expTower_monotone (k : ℕ) : Monotone (expTower k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem four_mul_sq_le_expTower_two (b : ℕ) : 4 * (b + 1) ^ 2 ≤ expTower 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ expTower 2 b := by
    rw [expTower_succ, expTower_succ, expTower_zero]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem pow_le_expTower_four (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ expTower 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ expTower 2 b := le_trans (by simp only [e]; nlinarith) (four_mul_sq_le_expTower_two b)
  have h1 : b * e ≤ expTower 3 b := by
    rw [expTower_succ]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [expTower_succ]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem le_pred_expTower_five {x b : ℕ} (h : x ≤ expTower 4 b) : x ≤ expTower 5 b - 1 := by
  have : expTower 4 b < expTower 5 b := by rw [expTower_succ]; exact Nat.lt_two_pow_self
  omega

theorem leafBound_pred_expTower_five (b : ℕ) : leafBound (expTower 5 b - 1) = modelBound b := by
  have : 0 < expTower 5 b := by rw [expTower_succ]; positivity
  rw [leafBound, modelBound, show expTower 3 (expTower 5 b - 1) = (fun x => 2 ^ x)^[3] (expTower 5 b) by
    rw [expTower, Nat.sub_add_cancel this], expTower, expTower, ← Function.iterate_add_apply]

theorem finrank_adjoin_finset_le {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem natDegree_minpoly_le {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem charpoly_map_eq_prod {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem le_expTower (k x : ℕ) : x ≤ expTower k x := by
  induction k with
  | zero => rw [expTower_zero]; omega
  | succ k ih => rw [expTower_succ]; exact ih.trans Nat.lt_two_pow_self.le

theorem coeff_monic_sum {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem monic_sum {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem prod_X_sub_C_smul {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (hHC : HouseCalculus) (hX : 2 ≤ X)
include hHC hX

theorem house_mono {s a b : ℕ} {y : IntMvPolynomialIntegralClosure s} (h : House X a y) (hab : a ≤ b) : House X b y :=
  (hHC s X a b y 0 hX).1 h hab

theorem house_add {s a b : ℕ} {y y' : IntMvPolynomialIntegralClosure s} (h : House X a y) (h' : House X b y') :
    House X (max a b + 1) (y + y') :=
  (hHC s X a b y y' hX).2.2.1 h h'

theorem house_mul {s a b : ℕ} {y y' : IntMvPolynomialIntegralClosure s} (h : House X a y) (h' : House X b y') : House X (a + b) (y * y') :=
  (hHC s X a b y y' hX).2.2.2.1 h h'

theorem house_intCast {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : House X b (n : IntMvPolynomialIntegralClosure s) := by
  have hS : Small X b (MvPolynomial.C n : IntMvPolynomial s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [l1Norm, h0]
    · rw [l1Norm, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (hHC s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem house_coord {s : ℕ} (j : Fin s) : House X 1 (toInt (MvPolynomial.X j) : IntMvPolynomialIntegralClosure s) := by
  have hS : Small X 1 (MvPolynomial.X j : IntMvPolynomial s) := by
    refine ⟨by simp, ?_⟩
    simp [l1Norm, MvPolynomial.support_X]
    omega
  exact (hHC s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem house_sum {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → IntMvPolynomialIntegralClosure s) (h : ∀ k ∈ u, House X a (f k)) :
    House X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using house_intCast hHC hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine house_mono hHC hX (house_add hHC hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem exists_root_lift (hRL : RootsLift) {s : ℕ} (q : Polynomial (IntMvPolynomialIntegralClosure s)) (χ : IntMvPolynomialIntegralClosure s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := hRL s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem expTower_le_add (k j b : ℕ) : expTower k b ≤ expTower (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, expTower_succ]; exact Nat.lt_two_pow_self.le)

theorem intCast_closure_ne_zero {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : ClosureZ s) ≠ 0 := by
  have h : (n : ClosureZ s) = algebraMap (IntMvPolynomialFractionRing s) (ClosureZ s) (algebraMap (IntMvPolynomial s) (IntMvPolynomialFractionRing s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (IntMvPolynomial s) (IntMvPolynomialFractionRing s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem sq_bounds (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end FieldAboveModelBound

open FieldAboveModelBound

theorem stateFieldExplicitOf_holds : StateFieldExplicitOf := by
  intro hCP hHC hHR hRL hPr G _ hGle N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.scale_spec.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * charCoeff d x₀ l with hw
  obtain ⟨χ, hχ⟩ := hCP s (fun j => (S.coords j : ℂ))
  have hχC : χ.comp toInt = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.coords).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : IntMvPolynomialIntegralClosure s, ((S.eqn i).map toInt).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine exists_root_lift hRL _ χ ((S.eqn_spec i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.eqn_spec i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, hχC, IsRoot, eval_map]
    exact h0
  choose t' ht'root ht'χ using hlift
  have ht'house : ∀ i, House N (b + 1) (t' i) := fun i =>
    hHR N b s _ _ hX ((S.eqn_spec i).1.map _)
      (fun k => by rw [coeff_map]; exact (hHC s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.eqn_spec i).2.1.2 k)) (ht'root i)
  set v : Fin s ⊕ Fin r → IntMvPolynomialIntegralClosure s := Sum.elim (fun j => (g₀ : IntMvPolynomialIntegralClosure s) * toInt (MvPolynomial.X j)) t' with hv
  have hvχ : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [hv, hχ, hw, State.coords]
    · exact ht'χ i
  have hvhouse : ∀ k, House N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [hv] using house_mul hHC hX (house_intCast hHC hX (s := s) (b := b) g₀ S.scale_spec.2) (house_coord hHC hX j)
    · exact ht'house i
  set A : Fin d → IntMvPolynomialIntegralClosure s := fun l => ∑ k, (S.right l k : IntMvPolynomialIntegralClosure s) * v k with hA
  have hAχ : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * charCoeff d x₀ l) := by
    intro l
    have hRL' : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * charCoeff d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * charCoeff d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * charCoeff d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * charCoeff d x₀ l := by simp [hRL']
    rw [← key]
    simp [hA, hvχ]
  have hAhouse : ∀ l, House N (3 * b + 1) (A l) := by
    intro l
    have h := house_sum hHC hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : IntMvPolynomialIntegralClosure s) * v k) fun k _ =>
      house_mul hHC hX (house_intCast hHC hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (hvhouse k)
    refine house_mono hHC hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → IntMvPolynomialIntegralClosure s := fun l => if h : l < d then (g₀ : IntMvPolynomialIntegralClosure s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with hcN
  set q : Polynomial (IntMvPolynomialIntegralClosure s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with hq_def
  have hq : q.Monic := monic_sum d cN
  have hcNhouse : ∀ l, House N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have hpow : House N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : IntMvPolynomialIntegralClosure s) := by
        refine house_intCast hHC hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.scale_spec.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := house_mul hHC hX hpow (hAhouse ⟨l, hl⟩)
      simp only [hcN, hl, ↓reduceDIte]
      push_cast at h
      exact house_mono hHC hX h (by omega)
    · simp only [hcN, hl, ↓reduceDIte]
      simpa using house_intCast hHC hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have hqhouse : ∀ k, House N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [hq_def, coeff_monic_sum]
    have h1 : House N (b * b + 3 * b + 1) (if k = d then (1 : IntMvPolynomialIntegralClosure s) else 0) := by
      split_ifs
      · simpa using house_intCast hHC hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using house_intCast hHC hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : House N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact hcNhouse k
      · simpa using house_intCast hHC hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using house_add hHC hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with hP_def
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have hPsum : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← charpoly_map_eq_prod x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have hqχ : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [prod_X_sub_C_smul (Int.cast_ne_zero.2 hg0) _ _ hPsum, hq_def]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [hcN, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, hAχ]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [charCoeff, hP_def]
    ring
  obtain ⟨y, hqy, hyχ⟩ := hRL s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq hqχ
  have hyroot : ∀ i, q.IsRoot (y i) := fun i => by
    rw [hqy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hyhouse : ∀ i, House N (b * b + 3 * b + 3) (y i) := fun i => hHR N _ s q (y i) hX hq hqhouse (hyroot i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, hζroot, hζχ⟩ := exists_root_lift hRL (X ^ d.factorial - C (1 : IntMvPolynomialIntegralClosure s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have hζpow : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using hζroot
  have hζhouse : House N 2 ζ := by
    refine hHR N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) hζroot
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → House N 0 (if p then (1 : IntMvPolynomialIntegralClosure s) else 0) := by
      intro p _
      split_ifs
      · simpa using house_intCast hHC hX (s := s) (b := 0) 1 (by simp)
      · simpa using house_intCast hHC hX (s := s) (b := 0) 0 (by simp)
    have h1 := house_add hHC hX (h0 (k = d.factorial)) ((hHC s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := IntMvPolynomialFractionRing s
  have hint : ∀ z : IntMvPolynomialIntegralClosure s, IsIntegral K (z : ClosureZ s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : ClosureZ s) : Finset _) : Set (ClosureZ s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have hdeg_t' : ∀ i, (minpoly K (t' i : ClosureZ s)).natDegree ≤ b := by
    intro i
    have hm := (S.eqn_spec i).1.map (algebraMap (IntMvPolynomial s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.eqn_spec i).2.1.1)
    have h := ht'root i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : ClosureZ s) = (IntMvPolynomialIntegralClosure s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have hEdeg : finrank K E ≤ b ^ b := by
    refine (finrank_adjoin_finset_le _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hdeg_t' i
  set R : Subring (IntMvPolynomialIntegralClosure s) := E.toSubalgebra.toSubring.comap (IntMvPolynomialIntegralClosure s).val.toRingHom
  have hvR : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((toInt (MvPolynomial.X j) : IntMvPolynomialIntegralClosure s) : ClosureZ s) ∈ E
      rw [show ((toInt (MvPolynomial.X j) : IntMvPolynomialIntegralClosure s) : ClosureZ s) =
        algebraMap K (ClosureZ s) (algebraMap (IntMvPolynomial s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (IntMvPolynomial s) K (ClosureZ s) _)]
      exact E.algebraMap_mem _
    · show (t' i : ClosureZ s) ∈ E
      exact subset_adjoin K _ (by simp)
  have hcNR : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [hcN, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (hvR k))
    · simp only [hcN, hl, ↓reduceDIte]
      exact R.zero_mem
  have hdeg_y : ∀ i, (minpoly K (y i : ClosureZ s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (IntMvPolynomialIntegralClosure s) (ClosureZ s)) ∈ lifts (algebraMap E (ClosureZ s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, hq_def, coeff_monic_sum]
      have hmem : (if n = d then (1 : IntMvPolynomialIntegralClosure s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, hcNR n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, hpmap, hpdeg, hpmonic⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have hqdeg : q.natDegree = d := by
      rw [hqy, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : ClosureZ s) p = 0 := by
      rw [aeval_def, ← eval_map, hpmap, eval_map,
        show (y i : ClosureZ s) = algebraMap (IntMvPolynomialIntegralClosure s) (ClosureZ s) (y i) from rfl, eval₂_at_apply, (hyroot i).eq_zero,
        map_zero]
    refine (natDegree_minpoly_le E hpmonic.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), hqdeg]
    exact Nat.mul_le_mul hEdeg hdb
  have hdeg_ζ : (minpoly K (ζ : ClosureZ s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : ClosureZ s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, hζpow]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set gv : Fin (d + 1) → IntMvPolynomialIntegralClosure s := Fin.snoc (α := fun _ => IntMvPolynomialIntegralClosure s) y ζ with hgv
  have hgv_deg : ∀ k, (minpoly K (gv k : ClosureZ s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [hgv, Fin.snoc_last]; exact hdeg_ζ.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [hgv, Fin.snoc_castSucc]; exact (hdeg_y i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := expTower 5 b - 1 with hb'
  have hE4 : expTower 2 b ≤ expTower 4 b := expTower_le_add 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := le_pred_expTower_five ((four_mul_sq_le_expTower_two b).trans hE4)
  obtain ⟨hsq1, hsq2⟩ := sq_bounds b
  have hrank : finrank K (adjoin K (Set.range fun k => (gv k : ClosureZ s))) ≤ b' := by
    have hT : Set.range (fun k => (gv k : ClosureZ s)) = ↑(Finset.univ.image fun k => (gv k : ClosureZ s)) := by simp
    rw [hT]
    refine (finrank_adjoin_finset_le _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hgv_deg i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (gv k : ClosureZ s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine le_pred_expTower_five (le_trans ?_ (pow_le_expTower_four b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, hΘh, hΘdeg, hΘmem⟩ := hPr leafBound (expTower_monotone 3) (fun _ => le_rfl) N b' s (d + 1) gv hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [hgv, Fin.snoc_last]; exact house_mono hHC hX hζhouse (by omega)
      | cast i => simp only [hgv, Fin.snoc_castSucc]; exact house_mono hHC hX (hyhouse i) (by omega)) hrank
  rw [leafBound_pred_expTower_five] at hΘh
  have hb'G : b' ≤ G b := (Nat.sub_le _ _).trans ((expTower_le_add 5 3 b).trans (hGle b))
  have hbG : b ≤ G b := le_trans (by omega) hb'G
  refine ⟨⟨Θ, ⟨house_mono hHC hX hΘh (hGle b), hΘdeg.trans hb'G⟩, χ, hχ, g₀,
    ⟨hg0, S.scale_spec.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := hΘmem (Fin.castSucc i); simp only [hgv, Fin.snoc_castSucc] at h; exact h, house_mono hHC hX (hyhouse i) (by omega), hyχ i⟩,
    ζ, ⟨by have h := hΘmem (Fin.last d); simp only [hgv, Fin.snoc_last] at h; exact h, hζpow, by rw [hζχ]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (IntMvPolynomialIntegralClosure s) (ClosureZ s) with hι
  have gC : ((g₀ : ℤ) : ClosureZ s) ≠ 0 := intCast_closure_ne_zero hg0
  have hqC : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) hqy
    rw [hq_def] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → ClosureZ s := fun i => ((g₀ : ℤ) : ClosureZ s)⁻¹ * ι (y i) with hx_def
  have hx := prod_X_sub_C_smul (inv_ne_zero gC) (fun i => ι (y i)) (fun l => ι (cN l)) hqC
  have hcoef : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : ClosureZ s) := by
    intro l
    rw [hx, coeff_monic_sum]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, hcN, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ gC, one_pow, one_mul]
  have hvieta : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hmat : ∑ l, (S.left (.inl j) l : ClosureZ s) * ι (A l) = (g₀ : ClosureZ s) * ι (toInt (MvPolynomial.X j)) := by
    have hLR : ∀ k, ∑ l, (S.left (.inl j) l : IntMvPolynomialIntegralClosure s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : IntMvPolynomialIntegralClosure s) * A l = (g₀ : IntMvPolynomialIntegralClosure s) * toInt (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hLR]
      simp [hv]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have hxfun : (fun i => (y i : ClosureZ s) / (g₀ : ClosureZ s)) = x := funext fun i => by
    simp [hx_def, hι, div_eq_inv_mul]
  rw [hxfun]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : ClosureZ s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : ClosureZ s) * (ι (A l) / (g₀ : ClosureZ s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← hvieta, hcoef]
    _ = (toInt (MvPolynomial.X j) : ClosureZ s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hmat, mul_div_cancel_left₀ _ gC]
        rfl

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
