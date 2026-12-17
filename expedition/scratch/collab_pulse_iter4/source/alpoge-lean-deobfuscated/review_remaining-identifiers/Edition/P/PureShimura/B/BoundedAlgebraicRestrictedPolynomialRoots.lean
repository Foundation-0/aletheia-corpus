/- Reading edition
Shows bounded algebraic integers lie in every valuation subring of ℂ, then restricts
integer multivariate polynomials to one coordinate line and bounds degree and root count
by total degree.
-/

import P.PureShimura.L.LocalToGlobalHeightStatement

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.Y
open MvPolynomial W K Filter
open BoundedIntegralClosure (AlgebraicIntegers)

theorem isBoundedAlgebraic_prod {ι : Type} (s : Finset ι) {d : ι → ℂ} {X : ℝ} (h : ∀ i ∈ s, IsBoundedAlgebraic X (d i)) : IsBoundedAlgebraic (s.card * X) (∏ i ∈ s, d i) :=
  ⟨IsIntegral.prod _ fun i m => (h i m).1, fun σ => by
    rw [map_prod, norm_prod, Real.exp_nat_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (h i m).2 σ⟩
theorem mem_valuation_subring_of_bounded {d : ℂ} {X : ℝ} (h : IsBoundedAlgebraic X d) (O : ValuationSubring ℂ) : d ∈ O :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.1.tower_top (A := O)); e ▸ w.2
variable {e : ℕ} {q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers} {x : Fin e → ℂ}
abbrev htPos2 (q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers) (x : Fin e → ℂ) (i : Fin e) : Polynomial ℂ := (shiftedPolynomial i (q i)).map (evalAlgebraic x)
theorem rootPolynomial_coeff_zero_ne_zero {i} (h : evalAlgebraic x (q i) ≠ 0) : (htPos2 q x i).coeff 0 ≠ 0 := (shift_coeff_zero2 _ x).trans_ne h
theorem rootPolynomial_ne_zero {i} (h : evalAlgebraic x (q i) ≠ 0) : htPos2 q x i ≠ 0 := fun z => rootPolynomial_coeff_zero_ne_zero h (by rw [z, Polynomial.coeff_zero])
theorem mem_roots_rootPolynomial_iff {i} (h : evalAlgebraic x (q i) ≠ 0) {r : ℂ} : r ∈ (htPos2 q x i).roots ↔ evalAlgebraic (x + Pi.single i r) (q i) = 0 := by
  rw [Polynomial.mem_roots (rootPolynomial_ne_zero h), Polynomial.IsRoot, shift_eval_eq]
theorem natDegree_restrict_le_totalDegree (i : Fin e) : (htPos2 q x i).natDegree ≤ (q i).totalDegree := Polynomial.natDegree_map_le.trans shiftedPolynomial_degree_le.1
theorem card_roots_restrict_le_totalDegree (i : Fin e) : (htPos2 q x i).roots.toFinset.card ≤ (q i).totalDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (natDegree_restrict_le_totalDegree i))
theorem size2 (fr : EmbeddingValuationEquidistribution) : IntegralScalingExists := fun e n => by
  obtain ⟨c, h1⟩ := exists_model_valuation_bound fr e n
  have p := (((Place2.const (e + 1)).mul (Place2.identity5.add (Place2.const 2))).mul Place2.identity5)
  replace p := ((p.add p).add (Place2.const 2)).pow c
  obtain ⟨c', h2⟩ := ((((Place2.identity5.pow e).mul p).add p).add ((((Place2.const e).mul Place2.identity5).add (Place2.const 1)).mul Place2.identity5)).exists
  refine ⟨c', fun κ _ ω j o o' q Q w B hn h => ?_⟩
  obtain ⟨numData, hNumPos, hNumSpec⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have hXNonneg : 0 ≤ X := hX ▸ by positivity
  have hTotalBound : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right hNumSpec
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 hNumPos).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.right_base_of_compatible_forms i).2.1
  have n1 := fun i => (h.right_base_of_compatible_forms i).1.1
  have hRoots := fun i => (h.right_base_of_compatible_forms i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have hRootMem : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (htPos2 q x i).roots := fun i c => (mem_roots_rootPolynomial_iff (n0 i)).2 (hRoots i _ c (by simp))
  let F := Fintype.piFinset fun i => (htPos2 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ IsRootTuple q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (mem_roots_rootPolynomial_iff (n0 i)))
  have hz : ∀ s ⊆ F, IsBoundedAlgebraic ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (isBoundedAlgebraic_prod s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (card_roots_restrict_le_totalDegree i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have hDivSubSwap : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) hTotalBound)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (htPos2 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (hRootMem i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (htPos2 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (mem_valuation_subring_of_bounded (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, normalized_coeff_mem_subring (O := O.toSubring) (rootPolynomial_coeff_zero_ne_zero (n0 i)) (k i) _, (congrArg (· ∈ O) (hDivSubSwap _ i l)).mpr (neg_mem (k i _ (hRootMem i l)))]
  · choose f m k using fun i => (htPos2 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (hRootMem i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (htPos2 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 hTotalBound)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (norm_coeff_ratio_le (rootPolynomial_coeff_zero_ne_zero (n0 i)) ((natDegree_restrict_le_totalDegree i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (hDivSubSwap _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (hRootMem i l)).trans t')]

end PureShimura2.ModelValuationsAndHeights.H.Y
