import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part01

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

theorem root_bd {x : ℂ} {c : ℕ → ℂ} {n : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) (hc : ∀ k < n, ‖c k‖ ≤ B * R ^ (n - k)) : ‖x‖ ≤ n * B * R := by
  by_contra hn
  rw [not_le] at hn
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, n = m + 1)
  · simp at h
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hB
  have h2 : R ≤ ‖x‖ := (le_mul_of_one_le_left (by linarith) h1).trans hn.le
  have h3 : ‖x‖ ^ (m + 1) ≤ (m + 1 : ℕ) * (B * R * ‖x‖ ^ m) := by
    rw [← norm_pow, ← neg_eq_of_add_eq_zero_right h, norm_neg, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range]))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have := hc k (by omega)
    rw [show k + j + 1 - k = j + 1 by omega] at this
    rw [norm_mul, norm_pow]
    calc _ ≤ B * R ^ (j + 1) * ‖x‖ ^ k := by gcongr
      _ = B * R * (R ^ j * ‖x‖ ^ k) := by ring
      _ ≤ B * R * (‖x‖ ^ j * ‖x‖ ^ k) := by gcongr
      _ = _ := by ring
  have h4 : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at h3
  nlinarith

variable {σ L : Type} [Field L] {T : σ → L}

theorem HasPolyHouseBound.zero {D : ℕ} {B : ℝ} (h : 0 ≤ B) : HasPolyHouseBound T 0 D B :=
  ⟨zero_mem _, fun φ ρ h1 _ => by rw [val_zero, norm_zero]; positivity⟩

theorem hs_coeff (t : L) {D : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (h : ∀ r ∈ s, HasPolyHouseBound T (t * r) D B) (k : ℕ) :
    HasPolyHouseBound T (t ^ (s.card - k) * (s.map fun r => X - C r).prod.coeff k) ((s.card - k) * D) ((2 * B) ^ s.card) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simpa using HasPolyHouseBound.one
    | succ k => simpa [coeff_one] using HasPolyHouseBound.zero (T := T) (D := 0) zero_le_one
  | cons r s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hr := h r (Multiset.mem_cons_self _ _)
    have p0 : 0 < (2 * B) ^ s.card := by positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C r), pow_succ (2 * B)]
    cases k with
    | zero =>
      have := ((ih 0).mul hr).neg.mono (D' := (s.card + 1 - 0) * D) (B' := (2 * B) ^ s.card * (2 * B))
        (le_of_eq (by simp [Nat.succ_mul])) (by nlinarith)
      convert this using 1
      simp; ring
    | succ k =>
      rw [coeff_mul_X_sub_C, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ s.card
      · have e : s.card - k = s.card - (k + 1) + 1 := by omega
        have := ((ih k).sub (((ih (k + 1)).mul hr).mono (le_of_eq (by rw [e, Nat.succ_mul])) le_rfl)).mono le_rfl
          (B' := (2 * B) ^ s.card * (2 * B)) (by nlinarith)
        convert this using 1
        rw [e]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (n := k + 1) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
          zero_mul, sub_zero]
        exact (ih k).mono le_rfl (by nlinarith)

theorem hs_root {a : L} {D : ℕ} {B : ℝ} (hB : 1 ≤ B) {p : L[X]} (hp : p.Monic) (h0 : p.eval a = 0)
    (h : ∀ k < p.natDegree, HasPolyHouseBound T (p.coeff k) ((p.natDegree - k) * D) B) : HasPolyHouseBound T a D (p.natDegree * B) := by
  have ha : a ∈ AZ T := root_mem_integralClosure hp (fun k => by
    rcases lt_trichotomy k p.natDegree with l | rfl | l
    · exact (h k l).1
    · rw [hp.coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt l]; exact zero_mem _) h0
  refine ⟨ha, fun φ ρ h1 h2 => root_bd (c := fun k => val φ (p.coeff k)) hB (one_le_pow₀ h1) ?_ fun k hk => ?_⟩
  · have m : ∀ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k ∈ IntegralClosureRat T := fun k hk =>
      mul_mem (h k (Finset.mem_range.1 hk)).aq (pow_mem (mem_AQ_of_mem_AZ ha) k)
    have := congrArg (val φ) h0
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, val_zero,
      val_add φ (sum_mem m) (pow_mem (mem_AQ_of_mem_AZ ha) _), val_sum φ _ m, val_pow φ (mem_AQ_of_mem_AZ ha)] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [val_mul φ (h k (Finset.mem_range.1 hk)).aq (pow_mem (mem_AQ_of_mem_AZ ha) k), val_pow φ (mem_AQ_of_mem_AZ ha)]
  · rw [← pow_mul, mul_comm D]; exact (h k hk).2 φ ρ h1 h2

variable [Fintype σ] [CharZero L] [IsAlgClosed L]

theorem ps_of_hs (h0 : H0) (hT : IsTranscendenceBasis ℚ T) {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ}
    (h : HasPolyHouseBound T (intPolyEval T f) D B) : PS f D B := fun t ρ h1 h2 => by
  obtain ⟨φ, hφ⟩ := (h0 σ L T hT ℂ).1 t
  have := h.2 φ ρ h1 fun i => hφ i ▸ h2 i
  rw [jZ_eq_aeval, val_aeval φ (apply_mem_integralClosureRat T)] at this
  simpa only [hφ] using this

theorem conj_prod {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (a : L) : ∃ s : Multiset L,
    s.card = (minpoly K a).natDegree ∧ (minpoly K a).map (algebraMap K L) = (s.map fun r => X - C r).prod ∧
      ∀ r ∈ s, ∃ g : L ≃ₐ[K] L, g a = r := by
  have := normalL (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  refine ⟨_, by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map],
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, fun r hr => minpoly.exists_algEquiv_of_root' hi.isAlgebraic ?_⟩
  rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hr

theorem house (h0 : H0) (hT : IsTranscendenceBasis ℚ T) {a : L} (ha : a ∈ AZ T) :
    ∃ p : (MvPolynomial σ ℤ)[X], p.Monic ∧ p.natDegree = deg T a ∧
    p.map (intPolyEval T) = (minpoly (K0 T) a).map (algebraMap (K0 T) L) ∧ ∀ (t : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), 1 ≤ B →
      HasPolyHouseBound T (intPolyEval T t * a) D B → ∀ k, PS (t ^ (deg T a - k) * p.coeff k) ((deg T a - k) * D) ((2 * B) ^ deg T a) := by
  have := hT.isAlgebraic_field
  have hF := frac_jZ_of_algebraicIndependent hT.1
  obtain ⟨p, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := intPolyEval T) ((lifts_iff_coeff_lifts _).2 fun k => by
    rw [coeff_map]
    exact hF.mem_of_int (mem_integralClosureInt_iff_isIntegralElem.1 (coeff_mem (AZ T) (fun g => map_mem_integralClosureInt (g : L →+* L) (aut_T g) ha) k)))
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := K0 T) a)).map (algebraMap (K0 T) L))
  refine ⟨p, hm, by rw [hd, natDegree_map]; rfl, e, fun t D B hB h k => ps_of_hs h0 hT ?_⟩
  obtain ⟨s, s1, s2, s3⟩ := conj_prod (K := K0 T) a
  rw [map_mul, map_pow, ← coeff_map, e, s2, deg, ← s1]
  refine hs_coeff _ hB s (fun r hr => ?_) k
  obtain ⟨g, rfl⟩ := s3 r hr
  have := h.aut g
  rwa [map_mul, hF.aut] at this

theorem h3_holds (h0 : H0) : H3 := by
  intro σ L _ _ _ _ T hT a ha
  obtain ⟨p, h1, h2, h3, h4⟩ := house h0 hT ha
  exact ⟨p, h1, h2, h3, fun D B hB h k => by simpa using h4 1 D B hB (by simpa using h) k⟩

theorem h4_holds (h0 : H0) (p3 : P3) : H4 := by
  intro σ L _ _ _ _ T hT a D B hB
  refine ⟨fun hK h => ?_, fun p hp e h => hs_root hB hp e h, fun i m ha h => ?_⟩
  · obtain ⟨f, hf⟩ := (frac_jZ_of_algebraicIndependent hT.1).mem_of_int (b := ⟨a, hK⟩) (mem_integralClosureInt_iff_isIntegralElem.1 h.1)
    exact ⟨f, hf, ps_of_hs h0 hT (hf ▸ h)⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := house h0 hT ha
    have hd : (p.map (intPolyEval T)).natDegree = deg T a := (h1.natDegree_map _).trans h2
    have := hs_root (T := T) (a := a) (D := D) (B := (2 * B) ^ deg T a) (one_le_pow₀ (by linarith)) (h1.map (intPolyEval T))
      (by rw [h3, eval_map_algebraMap, minpoly.aeval]) fun k _ => by
        have := h4 (MvPolynomial.X i ^ m) D B hB (by simpa using h) k
        rw [← pow_mul] at this
        rw [hd, coeff_map]
        exact HasPolyHouseBound.poly ((p3 σ _ _ _ i).2.1 _ this)
    rwa [hd] at this

end SiegelZilberPink.ScaleAuxiliaryFunction
