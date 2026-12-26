/- Reading edition
Truncates polynomials modulo powers of the variable ideal with degree control and derives
a pointwise criterion for a family of polynomials to be locally a complete intersection.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.E.NormalizedEvaluationBound
variable {N c : ℕ} {k J : Type} [Field k]

theorem exists_decomposition_of_le_degree (e : ℕ) (α : Fin N →₀ ℕ) (h : e ≤ α.degree) : ∃ (w : Fin e → Fin N) (β : Fin N →₀ ℕ), α = β + ∑ i, Finsupp.single (w i) 1 := by
  induction e with
  | zero => exact ⟨Fin.elim0, α, by simp⟩
  | succ e ih =>
    obtain ⟨w, β, rfl⟩ := ih (by omega)
    obtain ⟨l, hl⟩ : ∃ l, β l ≠ 0 := by
      by_contra! z
      simp [(Finsupp.ext z : β = 0)] at h
    refine ⟨Fin.cons l w, β - Finsupp.single l 1, ?_⟩
    rw [Fin.sum_univ_succ, ← add_assoc, Fin.cons_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hl))]
    rfl

theorem high (e : ℕ) (f : Poly2 N k) (h : f ∈ idealOfVars (Fin N) k ^ e) :
    ∃ r : (Fin e → Fin N) → Poly2 N k, (∀ w, (r w).totalDegree ≤ f.totalDegree) ∧ f = ∑ w, r w * ∏ i, X (w i) := by
  choose w β hβ using fun α : f.support => exists_decomposition_of_le_degree e α.1 ((mem_pow_idealOfVars_iff e f).1 h α.1 α.2)
  refine ⟨fun v => ∑ α with w α = v, monomial (β α) (f.coeff α), fun v => totalDegree_finsetSum_le fun α _ =>
    (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree α.2)), ?_⟩
  · exact Finsupp.degree_mono ((le_self_add).trans_eq (hβ α).symm)
  · refine f.as_sum.trans ((Finset.sum_coe_sort _ _).symm.trans ((Finset.sum_fiberwise _ w _).symm.trans (Finset.sum_congr rfl fun v _ => ?_)))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α m => ?_
    rw [← (Finset.mem_filter.1 m).2]
    simp only [X, ← monomial_sum_one, monomial_mul, mul_one, ← hβ α]

theorem trunc (e : ℕ) (q : Poly2 N k) : ∃ q' : Poly2 N k, q'.totalDegree ≤ e ∧ q - q' ∈ idealOfVars (Fin N) k ^ e := by
  refine ⟨∑ α ∈ q.support with α.degree < e, monomial α (q.coeff α), totalDegree_finsetSum_le fun α m =>
    (totalDegree_monomial_le _ _).trans (Finset.mem_filter.1 m).2.le, ?_⟩
  rw [sub_eq_of_eq_add' (q.as_sum.trans (Finset.sum_filter_add_sum_filter_not _ (fun α => α.degree < e) _).symm)]
  refine Ideal.sum_mem _ fun α m => (mem_pow_idealOfVars_iff e _).2 fun β b => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset b)]
  exact not_lt.1 (Finset.mem_filter.1 m).2

theorem exists_bounded_decomposition_monomials (e : ℕ) {d : ℕ} {H : Fin c → Poly2 N k} {g h : Poly2 N k} (hDegLe48 : ∀ i, (H i).totalDegree ≤ d) (dg : g.totalDegree ≤ d) (m : h * g ∈ gen H) (h0 : constantCoeff h ≠ 0) :
    ∃ (q : Fin c → Poly2 N k) (r : (Fin e → Fin N) → Poly2 N k), (∀ i, (q i).totalDegree ≤ e + d) ∧ (∀ w, (r w).totalDegree ≤ e + d) ∧
      g = ∑ i, q i * H i + ∑ w, r w * ∏ i, X (w i) := by
  have a : 1 - C (constantCoeff h)⁻¹ * h ∈ idealOfVars (Fin N) k := by
    rw [← pow_one (idealOfVars _ _), mem_pow_idealOfVars_iff]
    intro α hα
    refine Nat.pos_of_ne_zero fun z => mem_support_iff.1 hα ?_
    rw [(Finsupp.degree_eq_zero_iff α).1 z]
    change constantCoeff (1 - C (constantCoeff h)⁻¹ * h) = 0
    simp [h0]
  obtain ⟨u, hu⟩ := one_sub_dvd_one_sub_pow (1 - C (constantCoeff h)⁻¹ * h) e
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ (C (constantCoeff h)⁻¹ * u) m)
  choose q' d' t using fun i => trunc e (q i)
  obtain ⟨r, hrSpec, hr⟩ := high e (g - ∑ i, q' i * H i) (by
    have : g - ∑ i, q' i * H i = (1 - C (constantCoeff h)⁻¹ * h) ^ e * g + ∑ i, (q i - q' i) * H i := by
      simp only [sub_mul, Finset.sum_sub_distrib, hq]
      linear_combination g * hu
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow a e)) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (t i)))
  exact ⟨q', r, fun i => (d' i).trans (Nat.le_add_right _ _), fun w => (hrSpec w).trans ((totalDegree_sub _ _).trans (max_le (dg.trans (Nat.le_add_left _ _))
    (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add (d' i) (hDegLe48 i))))), eq_add_of_sub_eq' hr⟩

theorem totalDegree_translate_le2 (x : Fin N → k) (f : Poly2 N k) : (aeval (fun i => X i - C (x i) : Fin N → Poly2 N k) f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun α m => le_trans ?_ (le_totalDegree m)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans ?_))).trans_eq (zero_add _))
  exact mul_le_of_le_one_right' ((totalDegree_sub _ _).trans (by simp))

theorem exists_bounded_decomposition_translates (e : ℕ) {d : ℕ} {H : Fin c → Poly2 N k} {g h : Poly2 N k} (x : Fin N → k) (hDegLe48 : ∀ i, (H i).totalDegree ≤ d) (dg : g.totalDegree ≤ d) (m : h * g ∈ gen H)
    (h0 : eval x h ≠ 0) : ∃ q : Fin c ⊕ (Fin e → Fin N) → Poly2 N k, (∀ i, (q i).totalDegree ≤ e + d) ∧
      g = ∑ i, q i * Sum.elim H (fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) i := by
  let σ : Poly2 N k →ₐ[k] Poly2 N k := aeval fun i => X i - C (x i)
  let τ : Poly2 N k →ₐ[k] Poly2 N k := aeval fun i => X i - C ((-x) i)
  have st : ∀ f, σ (τ f) = f := DFunLike.congr_fun (show σ.comp τ = AlgHom.id k _ from algHom_ext fun i => by simp [σ, τ])
  have ev : ∀ f, constantCoeff (τ f) = eval x f := DFunLike.congr_fun (show constantCoeff.comp (τ : Poly2 N k →+* Poly2 N k) = eval x from
    ringHom_ext (fun a => by simp [τ]) fun i => by simp [τ])
  obtain ⟨q, r, a, b, z⟩ := exists_bounded_decomposition_monomials e (H := fun i => τ (H i)) (g := τ g) (h := τ h) (fun i => (totalDegree_translate_le2 _ _).trans (hDegLe48 i)) ((totalDegree_translate_le2 _ _).trans dg) (by
    obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => τ (q i), by simp only [← map_mul, ← map_sum, hq]⟩) (ev h ▸ h0)
  refine ⟨Sum.elim (fun i => σ (q i)) fun w => σ (r w), fun i => i.casesOn (fun i => (totalDegree_translate_le2 _ _).trans (a i)) fun w => (totalDegree_translate_le2 _ _).trans (b w), ?_⟩
  have := congrArg σ z
  simp only [map_add, map_sum, map_mul, map_prod, st] at this
  simpa [σ] using this

theorem exists_local_minor_of_bounded (hMembership8 : LocalAlgebraicityStatement) [Fintype J] {G : J → Poly2 N k} {x : Fin N → k} (hx : ∀ j, eval x (G j) = 0)
    (h : ∀ e, ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval x (jacobianMinor G ι κ) ≠ 0 ∧ ∀ j, ∃ q : Fin c ⊕ (Fin e → Fin N) → Poly2 N k,
      G j = ∑ i, q i * Sum.elim (G ∘ ι) (fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) i) :
    ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : Poly2 N k), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧ eval x (h * jacobianMinor G ι κ) ≠ 0 := by
  classical
  choose ι κ a b using h
  obtain ⟨ι₀, inf⟩ := Finite.exists_infinite_fiber ι
  replace inf := Set.infinite_coe_iff.1 inf
  obtain ⟨e₀, rfl⟩ : ∃ e, ι e = ι₀ := inf.nonempty
  choose h h0 hm using fun j => (hMembership8 N c k (G ∘ ι e₀) (κ e₀) x (fun i => hx _) (a e₀)).2 (gen (G ∘ ι e₀)) (G j) fun r => by
    obtain ⟨e, he, lt⟩ := inf.exists_gt r
    obtain ⟨q, hq⟩ := b e j
    rw [hq, show ι e = ι e₀ from he]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    rcases i with i | w
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    · refine Ideal.mem_sup_right (Ideal.pow_le_pow_right lt.le ?_)
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin e => RingHom.ker (eval x)) (x := fun i => X (w i) - C (x (w i))) fun i _ => by simp
      simpa using this
  refine ⟨ι e₀, κ e₀, ∏ j, h j, fun j => ?_, ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
    exact Ideal.mul_mem_left _ _ (hm j)
  · rw [map_mul, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h0 j) (a e₀)

theorem isLocalCompleteIntersection_of_local_minors [IsAlgClosed k] {G : J → Poly2 N k} (h : ∀ x : Fin N → k, x ≠ 0 → (∀ j, eval x (G j) = 0) →
    ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : Poly2 N k), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧ eval x (h * jacobianMinor G ι κ) ≠ 0) : IsLocalCompleteIntersection c G := by
  intro K _ φ z hz
  by_contra! n
  refine hz.1 (funext fun l => ?_)
  have : X l ∈ (RingHom.ker (eval₂Hom φ z)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro x hx
    by_contra ne
    obtain ⟨ι, κ, g, a, b⟩ := h x (fun e => ne (by simp [e])) fun j => hx _ (hz.2 _ (Ideal.subset_span ⟨j, rfl⟩))
    exact b (hx _ (n ι κ g a))
  obtain ⟨e, he⟩ := this
  simpa using eq_zero_of_pow_eq_zero ((map_pow (eval₂Hom φ z) _ e).symm.trans he)

end ProjectiveVarieties2.E.NormalizedEvaluationBound
