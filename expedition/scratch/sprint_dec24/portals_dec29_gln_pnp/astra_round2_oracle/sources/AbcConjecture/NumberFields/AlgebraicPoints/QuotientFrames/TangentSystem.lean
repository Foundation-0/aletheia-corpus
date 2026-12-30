import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements
import AbcConjecture.NumberFields.Vojta.StrongLangVojta.PolynomialValueHeight

noncomputable section
namespace AbcNumberFields.Points.QuotFrames
open AbcVojtaHyperbolicity NumberField Height MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.Bounded (homogenizeOption isHomogeneous_homogenizeOption eval₂_homogenizeOption
  max_mulHeightBound_map_le)
open Fintype (card)

section Polynomials

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem sum_natAbs_coeff_eq {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem sum_natAbs_coeff_sub_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_natAbs_coeff_eq (P - Q) (support_sub σ P Q),
    sum_natAbs_coeff_eq P Finset.subset_union_left, sum_natAbs_coeff_eq Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem sum_natAbs_coeff_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_natAbs_coeff_eq (P + Q) support_add,
    sum_natAbs_coeff_eq P Finset.subset_union_left, sum_natAbs_coeff_eq Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem sum_natAbs_coeff_sum_le {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_natAbs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem sum_natAbs_coeff_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem bounded_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem bounded_mul_X_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g Q) (i : σ) : Bounded (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (sum_natAbs_coeff_sub_le _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [sum_natAbs_coeff_mul_X, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem sum_abs_coeff_homogenizeOption_le {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : Bounded g P) :
    ∑ s ∈ (homogenizeOption g P).support, |((homogenizeOption g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have hterm : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have hnat : ∑ s ∈ (homogenizeOption g P).support, ((homogenizeOption g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (sum_natAbs_coeff_sum_le _ _).trans ?_
    simp only [hterm]
    exact hP.2
  calc ∑ s ∈ (homogenizeOption g P).support, |((homogenizeOption g P).coeff s : ℝ)|
      = ((∑ s ∈ (homogenizeOption g P).support, ((homogenizeOption g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast hnat

end Polynomials

section Quotients

variable {σ ν κ F : Type} [Field F]

def embed : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem embed_injective : Function.Injective (embed : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def extend {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem extend_comp_embed {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    extend x u ∘ embed = x :=
  funext fun l => by cases l <;> rfl

theorem aeval_extend_rename (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extend x u) (rename embed P) = aeval x P := by
  rw [aeval_rename, extend_comp_embed]

theorem aeval_pderiv_embed (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extend x u) (pderiv (embed l) (rename embed P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename embed_injective, aeval_extend_rename]

theorem pderiv_new_rename (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (embed : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [embed] at hl

theorem sum_extend_rename [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, extend v v' l * aeval (extend x u) (pderiv l (rename embed P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, pderiv_new_rename, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (aeval_pderiv_embed x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (aeval_pderiv_embed x u (.inr j) P))

def withQuotients (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename embed (ρ i))
    fun k => rename embed (q k) * X (.inr (.inr k)) - rename embed (p k)

theorem tangent_withQuotients [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : Tangent ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    Tangent (withQuotients ρ p q) (extend x u) fun s => extend (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_extend_rename x u _).trans (hT.1 i)
    · simp only [withQuotients, Sum.elim_inr, map_sub, map_mul, aeval_extend_rename, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (extend x u) (pderiv (.inr j) (withQuotients ρ p q i))
    have h11 : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact aeval_pderiv_embed x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, withQuotients, pderiv_new_rename]
    have h22 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, withQuotients, pderiv_new_rename, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_extend_rename]
    rw [← Matrix.fromBlocks_toBlocks M, h11, h12, h22, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (sum_extend_rename x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (extend x u) (pderiv l (withQuotients ρ p q (.inr k))) =
          aeval (extend x u) (pderiv l (rename embed (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (extend x u) (pderiv l (rename embed (p k))) := by
        intro l
        simp only [withQuotients, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (extend x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_extend_rename, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [extend, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        sum_extend_rename]
      simp only [extend, Sum.elim_inr]
      linear_combination h

end Quotients

end AbcNumberFields.Points.QuotFrames
