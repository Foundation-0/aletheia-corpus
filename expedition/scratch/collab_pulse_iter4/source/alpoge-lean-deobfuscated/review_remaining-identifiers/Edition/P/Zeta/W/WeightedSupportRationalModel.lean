/- Reading edition
Constructs coprime polynomials f and g whose projective pair has prescribed vanishing
orders at three points. The construction solves a linear system of Taylor-coefficient
conditions, then divides out the common factor.
-/

module
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {k : Type} [Field k]

namespace WeightedSupportModel

private def projectiveJetCoeff (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem vanishingProduct_infty (d j : ℕ) (F G : k[X]) : projectiveJetCoeff d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem vanishingProduct_coe (d j : ℕ) (a : k) (F G : k[X]) :
    projectiveJetCoeff d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [projectiveJetCoeff, smul_eq_C_mul]

private theorem exists_nonzero_pair_vanishing_jets (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, projectiveJetCoeff d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => projectiveJetCoeff d p.1.1 p.2 ∘ₗ
      ((degreeLT k (d + 1)).subtype.prodMap (degreeLT k (d + 1)).subtype)
  have hW : Module.finrank k (degreeLT k (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv k (d + 1)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank k ((Σ v : N, Fin (e v)) → k) <
      Module.finrank k (degreeLT k (d + 1) × degreeLT k (d + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Module.finrank_prod, hW]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort N e, hsum]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Φ.ker_ne_bot_of_finrank_lt hdim)
  have hIndexWeightEq : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, hIndexWeightEq _, hIndexWeightEq _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v hWitness j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, hWitness⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem sub_factor_order_le_target_order {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (hFDeg : F.natDegree ≤ d) (hL : h.natDegree + pairDegree f g ≤ d)
    (hc : ∀ j < e, projectiveJetCoeff d v j (F, G) = 0) (hWitness : targetPolynomial v f g ≠ 0) :
    e - projectiveVanishingOrder v (d - pairDegree f g) h ≤ projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) := by
  induction v with
  | infty =>
    simp only [targetPolynomial, projectiveVanishingOrder, OnePoint.elim_infty] at hWitness ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh hWitness
    have hFDegreeEq : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh hWitness]
    have hfDegreeLePairDegree : f.natDegree ≤ pairDegree f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [vanishingProduct_infty, Nat.sub_sub_self hFDeg] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [targetPolynomial, projectiveVanishingOrder, OnePoint.elim_some] at hWitness ⊢
    have hDiffFactor : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have hNonzero : h * (g - C a * f) ≠ 0 := mul_ne_zero hh hWitness
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, hDiffFactor]; exact hNonzero
      · have := hc j hj
        rwa [vanishingProduct_coe] at this
    rw [hDiffFactor, rootMultiplicity_mul hNonzero] at hle
    omega

private theorem sum_root_multiplicity_le_nat_degree (S : Finset k) (h : k[X]) :
    ∑ a ∈ S, rootMultiplicity a h ≤ h.natDegree := by
  classical
  calc ∑ a ∈ S, rootMultiplicity a h = ∑ a ∈ S, h.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ S ∪ h.roots.toFinset, h.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ h.roots.toFinset, h.roots.count a := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
        exact Multiset.count_eq_zero.2 fun hm => ha (Multiset.mem_toFinset.2 hm)
    _ = Multiset.card h.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

private theorem sum_projective_vanishing_order_le (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, projectiveVanishingOrder v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, projectiveVanishingOrder v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [projectiveVanishingOrder]
    | coe a => simp [projectiveVanishingOrder]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using sum_root_multiplicity_le_nat_degree (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ hWitness
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ hWitness
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem projective_pair_eval_eq_of_order_pos {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (hWitness : targetPolynomial v f g ≠ 0)
    (hpos : 0 < projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g)) : projectivePairEval f g v = v := by
  induction v with
  | infty =>
    simp only [targetPolynomial, projectiveVanishingOrder, projectivePairEval, OnePoint.elim_infty] at hWitness hpos ⊢
    have hc : f.coeff (pairDegree f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [projectiveRatio, if_pos hc]
  | coe a =>
    simp only [targetPolynomial, projectiveVanishingOrder, projectivePairEval, OnePoint.elim_some] at hWitness hpos ⊢
    have hDiffRoot : (g - C a * f).IsRoot a := (rootMultiplicity_pos hWitness).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := hDiffRoot.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have hFEvalNeZero : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [projectiveRatio, if_neg hFEvalNeZero, hga, mul_div_cancel_right₀ _ hFEvalNeZero]

private theorem target_polynomial_ne_zero_of_coprime {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ pairDegree f g) (v : OnePoint k) :
    targetPolynomial v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [targetPolynomial, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [pairDegree, hg] at hL
  | coe a =>
    simp only [targetPolynomial, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold pairDegree at hL
    omega

private theorem eq_of_target_polynomials_eq_zero {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (hWitness : targetPolynomial v f g = 0) (hw : targetPolynomial w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [targetPolynomial, OnePoint.elim_infty, OnePoint.elim_some] at hWitness hw
      rw [hWitness, mul_zero, sub_zero] at hw
      exact absurd ⟨hWitness, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [targetPolynomial, OnePoint.elim_infty, OnePoint.elim_some] at hWitness hw
      rw [hw, mul_zero, sub_zero] at hWitness
      exact absurd ⟨hw, hWitness⟩ hnz
    | coe b =>
      simp only [targetPolynomial, OnePoint.elim_some] at hWitness hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - hWitness
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at hWitness
      exact hnz ⟨hf, hWitness⟩

private theorem target_order_zero_of_pair_degree_zero {f g : k[X]} (hL : pairDegree f g = 0) (v : OnePoint k) :
    projectiveVanishingOrder v 0 (targetPolynomial v f g) = 0 := by
  induction v with
  | infty => simp [projectiveVanishingOrder, targetPolynomial]
  | coe a =>
    simp only [projectiveVanishingOrder, targetPolynomial, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold pairDegree at hL; omega
    have hg : g.natDegree = 0 := by unfold pairDegree at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end WeightedSupportModel

theorem exists_model_for_weighted_support (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (hDegreeLtPairSum : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ pairDegree f g ∧ pairDegree f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - pairDegree f g ∧ ∀ v ∈ N, targetPolynomial v f g ≠ 0 ∧
        (c v < e v → projectivePairEval f g v = v ∧ e v - c v ≤ projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g)) := by
  classical
  obtain ⟨F, G, hFG, hFDeg, hGDegreeLe, hc⟩ := WeightedSupportModel.exists_nonzero_pair_vanishing_jets N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have hIndexWeightEq : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP hDeg12 hp
    rw [hP, natDegree_mul hh hp] at hDeg12
    exact hDeg12
  have hhDegreeLe : h.natDegree ≤ d := by
    by_cases hFZero4 : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, hFZero4, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := hIndexWeightEq hG hGDegreeLe hg0
      omega
    · have := hIndexWeightEq hF hFDeg hFZero4
      omega
  have hDegreeSumLe : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP hDeg12
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact hIndexWeightEq hP hDeg12 hp
  have hDegreeAddPairLe : h.natDegree + pairDegree f g ≤ d := by
    have := hDegreeSumLe hF hFDeg
    have := hDegreeSumLe hG hGDegreeLe
    unfold pairDegree
    omega
  have hVanishingOrderLower : ∀ v ∈ N, targetPolynomial v f g ≠ 0 →
      e v - projectiveVanishingOrder v (d - pairDegree f g) h ≤ projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) :=
    fun v hWitness hNonzero => WeightedSupportModel.sub_factor_order_le_target_order hh hF hG hFDeg hDegreeAddPairLe (hc v hWitness) hNonzero
  have hOrderSumLe : ∑ v ∈ N, projectiveVanishingOrder v (d - pairDegree f g) h ≤ d - pairDegree f g :=
    WeightedSupportModel.sum_projective_vanishing_order_le N (by omega)
  have hOneLePairDegree : 1 ≤ pairDegree f g := by
    by_contra hLNonneg5
    have hLNonneg5 : pairDegree f g = 0 := by omega
    have hZeroTargetCardLeOne : (N.filter fun v => targetPolynomial v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v hWitness w hw =>
        WeightedSupportModel.eq_of_target_polynomials_eq_zero hfg (Finset.mem_filter.1 hWitness).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => targetPolynomial v f g = 0)
    obtain ⟨v, hWitness, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬targetPolynomial v f g = 0).card by omega)
    rw [Finset.mem_filter] at hWitness hw
    have hTargetAtV := hVanishingOrderLower v hWitness.1 hWitness.2
    have hTargetAtW := hVanishingOrderLower w hw.1 hw.2
    rw [hLNonneg5, WeightedSupportModel.target_order_zero_of_pair_degree_zero hLNonneg5] at hTargetAtV hTargetAtW
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset hWitness.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => projectiveVanishingOrder u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [hLNonneg5] at hOrderSumLe
    have := hDegreeLtPairSum v hWitness.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, hOneLePairDegree, by omega, fun v => projectiveVanishingOrder v (d - pairDegree f g) h, hOrderSumLe, fun v hWitness => ?_⟩
  have hNonzero := WeightedSupportModel.target_polynomial_ne_zero_of_coprime hfg hOneLePairDegree v
  refine ⟨hNonzero, fun hlt => ?_⟩
  have hlt' : projectiveVanishingOrder v (d - pairDegree f g) h < e v := hlt
  have hle := hVanishingOrderLower v hWitness hNonzero
  exact ⟨WeightedSupportModel.projective_pair_eval_eq_of_order_pos hfg hNonzero (by omega), hle⟩

end ZetaTheory.WeightedSupport2
