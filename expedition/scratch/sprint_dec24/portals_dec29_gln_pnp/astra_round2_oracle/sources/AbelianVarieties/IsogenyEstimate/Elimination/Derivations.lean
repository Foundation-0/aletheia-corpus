import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Derivations
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

noncomputable section

variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem chain {R : Type*} [CommSemiring R] [Algebra R Kf] (d : Derivation ℚ Kf Kf)
    (hd : ∀ r : R, d (algebraMap R Kf r) = 0) (η : Fin 10 → Kf) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem intHyp (d : Derivation ℚ Kf Kf) (r : ℤ) : d (algebraMap ℤ Kf r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem vars_pderiv_sub {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, hiβ⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at hiβ ⊢
    rw [Finsupp.add_apply]; omega

theorem dual_apply (z : ℕ) (η : Fin 10 → Kf) (d : Derivation ℚ Kf Kf) (k : Fin 10) (hk : k.val < z)
    (hd : IsDual z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ sVars z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [chain d (intHyp d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have hjz : j.val < z := by
        have := hp hj; simp only [sVars, Finset.mem_filter] at this; exact this.2
      rw [hd j hjz, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem dual_unique (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (hG : GenPt z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ Kf Kf) (hd : IsDual z η d i) (hd' : IsDual z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (sField z η) Kf := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (sField z η) Kf
  apply IsogenyEstimate.G.EtaleDerivationAndModularRelation.deriv_eq_of_unramified ℚ (sField z η) Kf d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' sSet z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field Kf] [CharZero Kf] in
theorem range_restrict_lt_eq_image_sSet (z : ℕ) (η : Fin 10 → Kf) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' sSet z := by
  ext x; simp [sSet]

theorem ratMap_zero (D : Derivation ℤ Kf Kf) (q : ℚ) : D (algebraMap ℚ Kf q) = 0 := by
  have hden : ((q.den : ℕ) : Kf) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : Kf) * algebraMap ℚ Kf q = ((q.num : ℤ) : Kf) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def toQ (D : Derivation ℤ Kf Kf) : Derivation ℚ Kf Kf :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, ratMap_zero D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem toQ_apply (D : Derivation ℤ Kf Kf) (x : Kf) : toQ D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem dual_exists (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (hG : GenPt z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ Kf Kf, IsDual z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → Kf := fun i => η i.1
  let Rs := Algebra.adjoin ℚ (Set.range x)
  let Ks := IntermediateField.adjoin ℚ (Set.range x)
  have hfin' : FiniteDimensional Ks Kf := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) Kf
    rw [range_restrict_lt_eq_image_sSet]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] Rs := hind.aevalEquiv
  let DR : Derivation ℚ Rs Rs :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := IsogenyEstimate.G.G1i_holds ℤ Rs Ks (nonZeroDivisors Rs) (DR.restrictScalars ℤ)
  obtain ⟨D3, hD3, -⟩ := IsogenyEstimate.G.derivationExtendsUniquely_holds ℤ Ks Kf D1
  refine ⟨toQ D3, fun j hj => ?_⟩
  rw [toQ_apply]
  have hηj : η j = algebraMap Ks Kf (algebraMap Rs Ks (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : Rs) : Kf)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [hηj, hD3, hD1]
  have h2 : (DR.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : Rs) : Kf) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E

theorem E6a_holds : E6a := by
  intro F _ _ Kf _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := DerivationWeightChain.dual_exists z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => DerivationWeightChain.dual_unique z δ ξ m η hG i d' d hd' hd⟩

end IsogenyEstimate.E

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

noncomputable section

variable {Kf : Type} [Field Kf] [CharZero Kf]

abbrev mq (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem aeval_map_rat (η : Fin 10 → Kf) (p : MvPolynomial (Fin 10) ℤ) : aeval η (mq p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem totalDegree_mq (p : MvPolynomial (Fin 10) ℤ) : (mq p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem totalDegree_pderiv_le_totalDegree₂ {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((IsogenyEstimate.G.PolynomialNormAndLatticeGenerators.sum_tsub_le m (Finsupp.single i 1)).trans (le_totalDegree hm))

def PartialDerivativeProduct (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem pp_eq_sdiff_mul (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    PartialDerivativeProduct m T = PartialDerivativeProduct m (T \ S) * PartialDerivativeProduct m S := by
  classical
  unfold PartialDerivativeProduct; rw [Finset.prod_sdiff h]

theorem totalDegree_partialDerivativeProduct_le (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : Tri z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ upSet z) : (PartialDerivativeProduct m S).totalDegree ≤ δ * S.card := by
  unfold PartialDerivativeProduct
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [upSet, Finset.mem_filter] at this; exact this.2
  exact (totalDegree_pderiv_le_totalDegree₂ j (m j)).trans (hT j hz).2.1

theorem rel_deriv (d : Derivation ℚ Kf Kf) (η : Fin 10 → Kf) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ below j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := chain d (intHyp d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem E6b_core (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf)
    (d : Derivation ℚ Kf Kf) (i : Fin 10) (hT : Tri z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : IsDual z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((upSet z).filter (· ≤ j)).card ∧
      aeval η (PartialDerivativeProduct m ((upSet z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((upSet z).filter (· ≤ j)).card ∧
      aeval η (PartialDerivativeProduct m ((upSet z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases hjz : j.val < z
    · have hS : (upSet z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [upSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, PartialDerivativeProduct, Finset.prod_empty, map_one, one_mul, hd j hjz, aeval_C]
      split_ifs <;> simp
    · push_neg at hjz
      set T := (upSet z).filter (· < j) with hTdef
      have hjT : j ∉ T := by simp [T]
      have hSj : (upSet z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, upSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hk1, hk2⟩
          rcases lt_or_eq_of_le hk2 with h | h
          · exact Or.inr ⟨hk1, h⟩
          · exact Or.inl h
        · rintro (h | ⟨hk1, hk2⟩)
          · subst h; exact ⟨hjz, le_refl _⟩
          · exact ⟨hk1, le_of_lt hk2⟩
      have hsub : ∀ k : Fin 10, k < j → (upSet z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, upSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have hIH : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((upSet z).filter (· ≤ k)).card ∧
          aeval η (PartialDerivativeProduct m ((upSet z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! Gk hGk1 hGk2 using hIH
      have hrel := rel_deriv d η j (m j) (hT j hjz).1.1.1 (hm j hjz)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        mq (pderiv k (m j)) * mq (PartialDerivativeProduct m (T \ (upSet z).filter (· ≤ k))) * Gk k, ?_, ?_⟩
      · rw [totalDegree_neg, hSj, Finset.card_insert_of_notMem hjT]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := totalDegree_partialDerivativeProduct_le z δ m hT (T \ (upSet z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (upSet z).filter (· ≤ k)).card + δ * ((upSet z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (totalDegree_pderiv_le_totalDegree₂ k (m j)).trans (hT j hjz).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [totalDegree_mq, totalDegree_mq]
        have h4 := hGk1 k hkj
        nlinarith
      · rw [hSj, PartialDerivativeProduct, Finset.prod_insert hjT, ← PartialDerivativeProduct, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [pp_eq_sdiff_mul m (hsub k hkj), map_mul, map_mul, map_mul, aeval_map_rat, aeval_map_rat, ← hGk2 k hkj]
        ring
  exact fun j => key j.val j rfl

end

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E

open MvPolynomial

theorem E6b_holds : E6b := by
  classical
  intro F _ _ Kf _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, hG1, hG2⟩ := DerivationWeightChain.E6b_core z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (upSet z).filter (· ≤ j) ⊆ upSet z := Finset.filter_subset _ _
  refine ⟨DerivationWeightChain.mq (DerivationWeightChain.PartialDerivativeProduct m (upSet z \ (upSet z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [DerivationWeightChain.totalDegree_mq]
    have h1 := DerivationWeightChain.totalDegree_partialDerivativeProduct_le z δ m hT (upSet z \ (upSet z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (upSet z \ (upSet z).filter (· ≤ j)).card + δ * ((upSet z).filter (· ≤ j)).card =
        δ * (upSet (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (upSet (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (upSet (n := 10) z)
    have h4 : δ * (upSet (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (DerivationWeightChain.PartialDerivativeProduct m (upSet z)) * d (η j) = _
    rw [DerivationWeightChain.pp_eq_sdiff_mul m hsub, map_mul, map_mul, DerivationWeightChain.aeval_map_rat, mul_assoc, hG2]

end IsogenyEstimate.E

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

noncomputable section

variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem D2_deg : (IsogenyEstimate.D2 ℤ).totalDegree ≤ 3 := by
  unfold IsogenyEstimate.D2 IsogenyEstimate.VariableQ IsogenyEstimate.VariableR
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def DerivationProductPolynomial (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (IsogenyEstimate.D2 ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (IsogenyEstimate.D2 ℤ)

def Up (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  Delta z m * DerivationProductPolynomial lam

theorem totalDegree_vp_le_six (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : LinPair δ lam mu) :
    (DerivationProductPolynomial lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (IsogenyEstimate.G.G4subst_holds (Fin 5) (Fin 10) (IsogenyEstimate.D2 ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (IsogenyEstimate.G.G4subst_holds (Fin 5) (Fin 10) (IsogenyEstimate.D2 ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := D2_deg
  omega

theorem Delta_deg (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : Tri z δ m) :
    (Delta z m).totalDegree ≤ 10 * δ := by
  have h := totalDegree_partialDerivativeProduct_le z δ m hT (upSet z) (subset_refl _)
  have h3 : (upSet (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (upSet (n := 10) z)
  have h4 : δ * (upSet (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem Up_deg (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : LinPair δ lam mu)
    (hT : Tri z δ m) : (Up z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (Delta_deg z δ m hT) (totalDegree_vp_le_six δ lam mu hL))

theorem uu_eq_aeval_up (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) :
    uu z lam m η = aeval η (Up z lam m) := by
  unfold uu Up DerivationProductPolynomial
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem exists_totalDegree_le_delta_mul_derivation (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (d : Derivation ℚ Kf Kf) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : Tri z δ m) (hG : GenPt z δ ξ m η) (hΔ : aeval η (Delta z m) ≠ 0)
    (hi : i.val < z) (hd : IsDual z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (Delta z m) * d (aeval η X) = aeval η A := by
  choose Gj hGj1 hGj2 using IsogenyEstimate.E.E6b_holds F Kf z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * Gj j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (totalDegree_pderiv_le_totalDegree₂ j X) (hGj1 j))
  · rw [chain d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hGj2 j]; ring

end

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E

open MvPolynomial

theorem E6c_holds : E6c := by
  intro F _ _ Kf _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (DerivationWeightChain.Up z lam m) ≠ 0 := by rwa [← DerivationWeightChain.uu_eq_aeval_up]
  have hΔ : aeval η (Delta z m) ≠ 0 := by
    intro h; apply hu'; rw [DerivationWeightChain.Up, map_mul, h, zero_mul]
  have hUd := DerivationWeightChain.Up_deg z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨G1, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨G1 + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-G1, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨G1, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨G1 * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * DerivationWeightChain.mq (DerivationWeightChain.Up z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (DerivationWeightChain.mq (DerivationWeightChain.Up z lam m)) c
      rw [DerivationWeightChain.totalDegree_mq] at this
      have h2 : c * (DerivationWeightChain.Up z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, DerivationWeightChain.aeval_map_rat, ← DerivationWeightChain.uu_eq_aeval_up, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨AG, hAG1, hAG2⟩ := DerivationWeightChain.exists_totalDegree_le_delta_mul_derivation z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨AU, hAU1, hAU2⟩ := DerivationWeightChain.exists_totalDegree_le_delta_mul_derivation z δ ξ m η d i hδ hT hG hΔ hi hd
      (DerivationWeightChain.mq (DerivationWeightChain.Up z lam m))
    rw [DerivationWeightChain.totalDegree_mq] at hAU1
    rw [DerivationWeightChain.aeval_map_rat, ← DerivationWeightChain.uu_eq_aeval_up] at hAU2
    have hVd := DerivationWeightChain.totalDegree_vp_le_six δ lam mu hL
    refine ⟨DerivationWeightChain.mq (DerivationWeightChain.Up z lam m) * DerivationWeightChain.mq (DerivationWeightChain.DerivationProductPolynomial lam) * AG -
      C (k : ℚ) * G * DerivationWeightChain.mq (DerivationWeightChain.DerivationProductPolynomial lam) * AU, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [DerivationWeightChain.totalDegree_mq, DerivationWeightChain.totalDegree_mq]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [DerivationWeightChain.totalDegree_mq, totalDegree_C]
        nlinarith
    · have hUV : uu z lam m η = aeval η (Delta z m) * aeval η (DerivationWeightChain.DerivationProductPolynomial lam) := by
        rw [DerivationWeightChain.uu_eq_aeval_up, DerivationWeightChain.Up, map_mul]
      set u := uu z lam m η with hu_def
      set a := aeval η G
      set Δ' := aeval η (Delta z m)
      set v := aeval η (DerivationWeightChain.DerivationProductPolynomial lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, DerivationWeightChain.aeval_map_rat,
        DerivationWeightChain.aeval_map_rat, ← DerivationWeightChain.uu_eq_aeval_up, aeval_C, ← hAG2, ← hAU2, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have hv : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have hΔ'' : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← hu_def, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← hu_def, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end IsogenyEstimate.E

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

noncomputable section

variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem rat_val (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (nu : AddValuation Kf (WithTop ℤ)) (π : Kf)
    (hP : IsogenyEstimate.G.IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ Kf c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (initialCoordinateField z η) Kf]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (initialCoordinateField z η)).injective).mpr hc)

theorem rat_nonneg (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (nu : AddValuation Kf (WithTop ℤ))
    (π : Kf) (hP : IsogenyEstimate.G.IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ Kf c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [rat_val z η w nu π hP c hc]

theorem sAlg_nonneg (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation Kf (WithTop ℤ)) (π : Kf) (hP : IsogenyEstimate.G.IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π) :
    ∀ x ∈ sAlg z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' sSet z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases hjw : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ initialCoordinateField z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact IsogenyEstimate.G.DerivationNonnegBound.alg_nonneg (κ := initialCoordinateField z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact rat_nonneg z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem poly_nonneg (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (hG : GenPt z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation Kf (WithTop ℤ)) (π : Kf)
    (hP : IsogenyEstimate.G.IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    IsogenyEstimate.G.DerivationNonnegBound.integral_nonneg nu (sAlg z η) (sAlg_nonneg z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact rat_nonneg z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem int_clear (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ GZ : MvPolynomial (Fin 10) ℤ, mq GZ = C (b : ℚ) * G ∧
      GZ.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨GZ, hGZ⟩ := hmem
  refine ⟨b, hb0, GZ, hGZ, ?_⟩
  rw [← totalDegree_mq]
  show (map (algebraMap ℤ ℚ) GZ).totalDegree ≤ _
  rw [hGZ]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E

open MvPolynomial

theorem E6d_of_E5c (h5 : E5c) : E6d := by
  intro F _ _ Kf _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ hφ0
  obtain ⟨G, hGd, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (DerivationWeightChain.Up z lam m) ≠ 0 := by rwa [← DerivationWeightChain.uu_eq_aeval_up]
  have ha0 : aeval η G ≠ 0 := by intro h; apply hφ0; rw [h, zero_div]
  obtain ⟨b, hb0, GZ, hGZ, hGZd⟩ := DerivationWeightChain.int_clear G
  have hGZe : aeval η GZ = (b : Kf) * aeval η G := by
    rw [← DerivationWeightChain.aeval_map_rat, hGZ, map_mul, aeval_C]; simp
  have hGZ0 : aeval η GZ ≠ 0 := by
    rw [hGZe]; exact mul_ne_zero (Int.cast_ne_zero.mpr hb0) ha0
  have hnb : nu (b : Kf) = 0 := by
    have := DerivationWeightChain.rat_val z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr hb0)
    simpa using this
  have hA := h5 F Kf z δ (30 * δ * 20) ξ m η GZ w hw hδ (by omega) hT hG (hGZd.trans hGd) hGZ0 nu π hP
  rw [hGZe, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := IsogenyEstimate.G.DerivationNonnegBound.val_coe nu ha0
  have ha1 : 0 ≤ a := by
    have := DerivationWeightChain.poly_nonneg z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have ha2 : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F Kf z δ (10 * δ + 6) ξ m η (DerivationWeightChain.Up z lam m) w hw hδ (by omega) hT hG
    (DerivationWeightChain.Up_deg z δ lam mu m hL hT) hu' nu π hP
  rw [← DerivationWeightChain.uu_eq_aeval_up] at hB
  obtain ⟨c, hc⟩ := IsogenyEstimate.G.DerivationNonnegBound.val_coe nu hu
  have hc1 : 0 ≤ c := by
    have := DerivationWeightChain.poly_nonneg z δ ξ m η hG w hw nu π hP (DerivationWeightChain.mq (DerivationWeightChain.Up z lam m))
    rw [DerivationWeightChain.aeval_map_rat, ← DerivationWeightChain.uu_eq_aeval_up, hc] at this; exact_mod_cast this
  have hc2 : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have hc20 : nu (uu z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [IsogenyEstimate.G.DerivationNonnegBound.val_div nu ha hc20 (pow_ne_zero _ hu)]
  have hd2 : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have n2 : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have n1' : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((deltaPowTwentySeven δ : ℕ) : ℤ) := by
    unfold deltaPowTwentySeven; exact_mod_cast n1
  have n2' : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((deltaPowTwentySeven δ : ℕ) : ℤ) := by
    unfold deltaPowTwentySeven; exact_mod_cast n2
  constructor
  · exact_mod_cast (show -((deltaPowTwentySeven δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((deltaPowTwentySeven δ : ℕ) : ℤ) by omega)

end IsogenyEstimate.E

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

noncomputable section

variable {Kf : Type} [Field Kf] [CharZero Kf]

def pderivAlongList (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem pderivAlongList_cons (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    pderivAlongList (k :: L) p = pderiv k (pderivAlongList L p) := rfl

theorem pderivAlongList_sum (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    pderivAlongList L (∑ x ∈ s, f x) = ∑ x ∈ s, pderivAlongList L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [pderivAlongList_cons, ih, map_sum]; rfl

theorem vars_pderivAlongList_subset (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (pderivAlongList L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (vars_pderiv_sub k _).trans ih

def listCountExponent (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem listCountExponent_apply (L : List (Fin 10)) (k : Fin 10) : listCountExponent L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + listCountExponent L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def PderivMonomialFactor (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem Wt_cons (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    PderivMonomialFactor (k :: L) β = PderivMonomialFactor L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold PderivMonomialFactor
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem pderivAlongList_monomial (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    pderivAlongList L (monomial β c) = monomial (β - listCountExponent L) (c * PderivMonomialFactor L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [pderivAlongList_cons, ih, pderiv_monomial, Wt_cons]
    have he : β - listCountExponent L - Finsupp.single k 1 = β - listCountExponent (k :: L) := by
      ext j
      show β j - listCountExponent L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - listCountExponent (k :: L) j
      rw [listCountExponent_apply, listCountExponent_apply, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, listCountExponent_apply]
    congr 1
    ring

def opL (d : Fin 10 → Derivation ℚ Kf Kf) (L : List (Fin 10)) (x : Kf) : Kf :=
  L.foldr (fun k y => d k y) x

theorem iterated_derivation_zero (d : Fin 10 → Derivation ℚ Kf Kf) (L : List (Fin 10)) : opL d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (opL d L 0) = 0; rw [ih, map_zero]

theorem iterated_derivation_sum_aeval_mul_pow (z : ℕ) (η : Fin 10 → Kf) (d : Fin 10 → Derivation ℚ Kf Kf)
    (hdual : ∀ i : Fin 10, i.val < z → IsDual z η (d i) i) (lv : Kf)
    (hker : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ sVars z) :
    opL d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (pderivAlongList L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (opL d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, hker k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [dual_apply z η (d k) k hk (hdual k hk) _ ((vars_pderivAlongList_subset L _).trans (hp i)), pderivAlongList_cons, mul_comm]

end

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E.DerivationWeightChain

theorem num_bound (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    kRel δ + 1 + NuRel z δ 1 * (2 * (δ ^ 2 * kRel δ) + NuRel z δ 1) + kRel δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have hdbl : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : kRel δ ≤ δ ^ 14 := by
    unfold kRel rho
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h14 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := hdbl 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : kRel δ + 1 ≤ δ ^ 15 := by omega
  have h10 : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : NuRel z δ 1 ≤ δ ^ 166 := by
    unfold NuRel
    have a1 : (kRel δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (kRel δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (kRel δ * 1 + 1) ^ z * (kRel δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul h10 (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := hdbl 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * kRel δ) + NuRel z δ 1 ≤ δ ^ 167 := by
    have b1 : δ ^ 2 * kRel δ ≤ δ ^ 16 :=
      calc δ ^ 2 * kRel δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have b2 := hdbl 16 17 rfl
    have b3 := hp 17 166 (by norm_num)
    have b4 := hdbl 166 167 rfl
    omega
  have hE : NuRel z δ 1 * (2 * (δ ^ 2 * kRel δ) + NuRel z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have c3 := hdbl 333 334 rfl
  have c4 := hdbl 334 335 rfl
  have c5 := hp 335 20000 (by norm_num)
  omega

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E.DerivationWeightChain

open MvPolynomial

theorem exists_int_polynomial_natDegree_le_coeff_le (h5 : E5a) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (Kf : Type) [Field Kf]
    [CharZero Kf] (η : Fin 10 → Kf) (d : Fin 10 → Derivation ℚ Kf Kf)
    (hδ : 1024 ≤ δ) (hS : IsState (xOf y q) z δ ξ lam mu m) (hG : GenPt z δ ξ m η)
    (hdual : ∀ i : Fin 10, i.val < z → IsDual z η (d i) i)
    (hker : ∀ i : Fin 10, i.val < z → d i (yAt lam η 0) = 0) :
    ∃ Pz : Polynomial ℤ, Pz ≠ 0 ∧ Polynomial.aeval (y 0) Pz = 0 ∧ Pz.natDegree ≤ kRel δ ∧
      ∀ n, (Pz.coeff n).natAbs ≤ RelationCoeffBound z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, hi0⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (IsogenyEstimate.G.PolynomialNormAndLatticeGenerators.mvNorm_one_le.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have hker' : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => hker i hi
  have hsum : ∑ i : Fin (kRel δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjz : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j hjz, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have hne : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨β0, hβ0⟩ := hne
  obtain ⟨α, hαU, hαmax⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨β0, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, hβ0⟩⟩
  obtain ⟨i1, -, hαi1⟩ := Finset.mem_biUnion.mp hαU
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := hαmax β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have hαz : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b i1).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, hαi1, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb i1).1 hkv
    simpa [sVars] using this
  set L := (Finsupp.toMultiset α).toList with hLdef
  have hcount : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hLz : ∀ k ∈ L, k.val < z := by
    intro k hk; apply hαz; rw [← hcount]; exact (List.count_pos_iff.mpr hk).ne'
  have hop := iterated_derivation_sum_aeval_mul_pow z η d hdual lv hker' L hLz b (fun i => (hb i).1)
  rw [hsum, iterated_derivation_zero] at hop
  have hpd : ∀ i, pderivAlongList L (b i) = C ((b i).coeff α * PderivMonomialFactor L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [pderivAlongList_sum, Finset.sum_eq_single α]
    · rw [pderivAlongList_monomial, show α - listCountExponent L = 0 by ext k; simp [listCountExponent_apply, hcount]]
      rfl
    · intro β hβ hne
      have hW : PderivMonomialFactor L β = 0 := by
        by_contra hcon
        apply hne (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold PderivMonomialFactor
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [hcount]; exact hk)]; rfl
      rw [pderivAlongList_monomial, hW, mul_zero, monomial_zero]
    · intro hα
      rw [pderivAlongList_monomial, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have hW0 : PderivMonomialFactor L α ≠ 0 := by
    unfold PderivMonomialFactor
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [hcount k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have hsumc : ∑ i : Fin (kRel δ + 1), (((b i).coeff α : ℤ) : Kf) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at hop
    have h' : ∑ i : Fin (kRel δ + 1), (((b i).coeff α : ℤ) : Kf) * ((PderivMonomialFactor L α : ℤ) : Kf) * lv ^ i.val =
        ((PderivMonomialFactor L α : ℤ) : Kf) * ∑ i : Fin (kRel δ + 1), (((b i).coeff α : ℤ) : Kf) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hop] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr hW0))
  have hGq : aeval η (∑ i : Fin (kRel δ + 1), C (((b i).coeff α : ℤ) : ℚ) * mq (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_map_rat, eq_ratCast, Rat.cast_intCast]
    exact hsumc
  have hGqξ := hG.2.2.2.2.2.2 _ hGq
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_map_rat, hy0, eq_ratCast, Rat.cast_intCast] at hGqξ
  refine ⟨∑ i : Fin (kRel δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff i1.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i1 (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp hαi1) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact hGqξ
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < kRel δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end IsogenyEstimate.E.DerivationWeightChain

namespace IsogenyEstimate.E

theorem E6e_of_E5a (h5 : E5a) : E6e := by
  intro F _ _ y q z δ ξ lam mu m Kf _ _ η d hδ hS hG hdual hker
  have hz : z ≤ 10 := hS.1
  obtain ⟨Pz, hPz0, hPz, hdeg, hcb⟩ :=
    DerivationWeightChain.exists_int_polynomial_natDegree_le_coeff_le h5 F y q z δ ξ lam mu m Kf η d hδ hS hG hdual hker
  have hh := IsogenyEstimate.G.height_root_bound F Pz (y 0) hPz0 hPz
  set K := kRel δ with hK
  set E := NuRel z δ 1 * (2 * (δ ^ 2 * K) + NuRel z δ 1) with hE
  have hBRel : RelationCoeffBound z δ 1 (δ ^ 2) = 2 ^ E := by unfold RelationCoeffBound; rfl
  have hnorm : IsogenyEstimate.G.polyNorm Pz ≤ 2 ^ (K + 1 + E) := by
    unfold IsogenyEstimate.G.polyNorm
    calc ∑ i ∈ Pz.support, (Pz.coeff i).natAbs ≤ ∑ i ∈ Pz.support, RelationCoeffBound z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = Pz.support.card * RelationCoeffBound z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * RelationCoeffBound z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [hBRel]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have hlogN : Real.log (IsogenyEstimate.G.polyNorm Pz) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ IsogenyEstimate.G.polyNorm Pz := IsogenyEstimate.G.PolynomialHeightBounds.one_le_polyNorm Pz hPz0
    have h2 : (IsogenyEstimate.G.polyNorm Pz : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlogD : Real.log (Pz.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hdeg)
  have hfin : K + 1 + E + K ≤ Theta δ := by
    unfold Theta; exact DerivationWeightChain.num_bound z δ hz hδ
  calc hgt (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add hlogN hlogD
    _ ≤ (Theta δ : ℝ) := by exact_mod_cast hfin

end IsogenyEstimate.E
