import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.OneConjugateParts

noncomputable section
namespace AbcNumberFields.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem derivation_rename_eq_zero (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem weight_mapDomain_of_comp (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem IsWeightedHomogeneous.rename_of_weight {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_mapDomain_of_comp w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section B3
variable (p : ℕ) (K : Type) [Field K]

theorem nablaY_X_level_zero (j : Fin 3) (hj : j ≠ 1) : nablaY p K (X (j, 0)) = 0 := by
  classical
  simp [nablaY, pderiv_X, hj]

theorem nablaY_lv0_rename (Δ : MvPolynomial (Fin 2) K) :
    nablaY p K (lv0 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : lv0 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [lv0, rename_rename]
    rfl
  rw [this]
  refine derivation_rename_eq_zero _ _ (fun i => ?_) Δ
  fin_cases i
  · exact nablaY_X_level_zero p K 0 (by decide)
  · exact nablaY_X_level_zero p K 2 (by decide)

theorem nablaY_X_zero_pow (k : ℕ) : nablaY p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, nablaY_X_level_zero p K 0 (by decide), smul_zero, smul_zero]

theorem isWeightedHomogeneous_levelZero_rename (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (lv0 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (w6 a p) δ := by
  have : lv0 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [lv0, rename_rename]
    rfl
  rw [this]
  refine IsWeightedHomogeneous.rename_of_weight _ (fun i => ?_) hΔ
  fin_cases i <;> simp [w6, w3]

end B3

section Arithmetic

theorem le_four_mul_k1 (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * k1 p N := by
  unfold k1
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem mul_n0_succ_le (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (n0 a N + 1) ≤ (WeightDegree p a N + k1 p N) * TT a N := by
  have hk := le_four_mul_k1 p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize k1 p (M + 1) = k at hk ⊢
  simp only [n0, WeightDegree, TT, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem weight_projector (p a N : ℕ) (hN : 1 ≤ N) :
    TT a N * WeightDegree p a N + 2 * p * (a * (N - 1)) = p * n0 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [n0, WeightDegree, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem isWeightedHomogeneous_cast_weight_iff {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem isWeightedHomogeneous_pow_mul {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem projector_step : ProjectorStep := by
  intro p _ K _ _ a N δ w0 w1 Q Δ h10 h10w h11 ha hN hg hw1 hgw hw0 hw1w hQ hΔ hmem
  obtain ⟨hlin, hadd, hdiff, hideal⟩ := h10 p K (B3 K) (nablaY p K) (nablaY p K w0) w0 w1 hg rfl hw1
  have hPw : (proj p (nablaY p K) (nablaY p K w0) w0 (Q ^ TT a N)).IsWeightedHomogeneous (w6 a p) (p * n0 a N) := by
    have hw0' : w0.IsWeightedHomogeneous (w6 a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have hgZ := (isWeightedHomogeneous_cast_weight_iff (w6 a p) _ _).2 hgw
    have hw0Z := (isWeightedHomogeneous_cast_weight_iff (w6 a p) _ _).2 hw0'
    rw [Nat.cast_add] at hw0Z
    have hQZ := (isWeightedHomogeneous_cast_weight_iff (w6 a p) _ _).2 (isWeightedHomogeneous_pow_mul hQ (TT a N))
    have h := h10w p K a _ _ _ w0 _ hgZ hw0Z hQZ
    have e : ((TT a N * WeightDegree p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * n0 a N : ℕ) : ℤ) := by
      rw [← weight_projector p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (isWeightedHomogeneous_cast_weight_iff (w6 a p) _ _).1 h
  have hev : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ w0 = 0 →
      eval ξ (proj p (nablaY p K) (nablaY p K w0) w0 (Q ^ TT a N)) =
        eval ξ (nablaY p K w0) ^ (2 * p) * eval ξ Q ^ TT a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ TT a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hαz⟩ := Ideal.mem_span_insert.1 hmem
  have hpowz : (lv0 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ TT a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (WeightDegree p a N + k1 p N)) ^ TT a N ∈ Ideal.span {w0, w1} := by
    rw [← Ideal.Quotient.eq, hαz]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', hEE'⟩ := Ideal.mem_span_pair.1 hpowz
  have hc : nablaY p K (lv0 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * TT a N)) = 0 := by
    rw [Derivation.leibniz_pow, nablaY_lv0_rename, smul_zero, smul_zero]
  have hkey : lv0 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * TT a N) * proj p (nablaY p K) (nablaY p K w0) w0 (Q ^ TT a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((WeightDegree p a N + k1 p N) * TT a N) * proj p (nablaY p K) (nablaY p K w0) w0 (α ^ TT a N) +
        (proj p (nablaY p K) (nablaY p K w0) w0 (w0 * E) + proj p (nablaY p K) (nablaY p K w0) w0 (w1 * E')) := by
    rw [← hlin _ _ hc]
    have e : lv0 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * TT a N) * Q ^ TT a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((WeightDegree p a N + k1 p N) * TT a N) * α ^ TT a N + (w0 * E + w1 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -hEE'
    rw [e, hadd, hadd, hlin _ _ (nablaY_X_zero_pow p K _)]
  have hle := mul_n0_succ_le p a N ha hN
  have hmemI : lv0 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * TT a N) * proj p (nablaY p K) (nablaY p K w0) w0 (Q ^ TT a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (n0 a N + 1)), w0 ^ p, w1]) := by
    have hsub : Ideal.span {w0 ^ p, w1} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (n0 a N + 1)), w0 ^ p, w1]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hkey]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (hideal E).1) (hsub (hideal E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have hgens : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (n0 a N + 1)), w0 ^ p, w1] i).IsWeightedHomogeneous (w6 a p)
      (![p * (n0 a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := isWeightedHomogeneous_pow_mul (isWeightedHomogeneous_X K (w6 a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (n0 a N + 1))
      simpa [w6, w3] using h
    · exact isWeightedHomogeneous_pow_mul hw0 p
    · exact hw1w
  have hPe : (lv0 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * TT a N) * proj p (nablaY p K) (nablaY p K w0) w0 (Q ^ TT a N)).IsWeightedHomogeneous
      (w6 a p) (p * (TT a N * δ + n0 a N)) := by
    have h := (isWeightedHomogeneous_pow_mul (isWeightedHomogeneous_levelZero_rename p K a hΔ) (p * TT a N)).mul hPw
    have e : p * (TT a N * δ + n0 a N) = p * TT a N * δ + p * n0 a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, hcw⟩ := h11 K (w6 a p) _ _ _ _ hgens hPe hmemI
  refine ⟨proj p (nablaY p K) (nablaY p K w0) w0 (Q ^ TT a N), c 0, c 1, c 2, hPw, hev, ?_, (hcw 0).1, (hcw 1).1,
    (hcw 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end AbcNumberFields.D
