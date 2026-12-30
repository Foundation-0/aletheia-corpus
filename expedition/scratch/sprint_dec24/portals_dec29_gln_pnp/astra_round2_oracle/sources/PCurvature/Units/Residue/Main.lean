import PCurvature.Units.Residue.DiagonalEntries

namespace PCurvatureTheory.Diag
open MvPolynomial Finset Residue
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

theorem residue {w : ι → ℕ} (hw : ∀ ν, 0 < w ν) {u : ι → K} (hu : ∀ ν, u ν ≠ 0)
    {ρ : MvPolynomial ι K →ₐ[K] Module.End K (MvPolynomial ι K)} (hρ : ∀ ν, Raises w ν (u ν) (ρ (X ν)))
    {r : ι → ι → ℕ → MvPolynomial ι K} {z : ι → ℕ → MvPolynomial ι K}
    (hr : ∀ i ν, ∃ c : ℤ, ∀ m : ℕ, Low w ((2 * w ν - 1) * m + c) (r i ν m))
    (hz : ∀ ν, ∃ c : ℤ, ∀ m : ℕ, Low w ((2 * w ν - 1) * m + c) (z ν m)) (z0 : ∀ ν, z ν 0 = 1)
    (rel : ∀ ν m, ∑ i, X i * r i ν m = z ν (m + 1) + X ν * z ν m) :
    ∃ c : ℕ, ∀ (f : MvPolynomial ι K) (d : ℕ), Low w d f → constantCoeff f =
      ∑ N ∈ range (c * d + c), (-1) ^ N * ((c * d + c).choose (N + 1) : K) *
        (ρ (f * (Matrix.of fun i ν => (u ν)⁻¹ ^ N • ∑ m ∈ range (N + 1), N.choose m • (X ν ^ (N - m) * r i ν m)).det) 1).coeff
          (Finsupp.equivFunOnFinite.symm fun _ => N) := by
  obtain ⟨c, hr, hz⟩ : ∃ c : ℕ, (∀ i ν (m : ℕ), Low w ((2 * w ν - 1) * m + c) (r i ν m)) ∧
      ∀ ν (m : ℕ), Low w ((2 * w ν - 1) * m + c) (z ν (m + 1)) := by
    choose a ha using hr
    choose b hb using hz
    obtain ⟨c, hc⟩ := Finite.exists_le fun y : ι × ι => (a y.1 y.2).natAbs + (b y.2).natAbs + 2 * w y.2
    exact ⟨c, fun i ν m => low_mono (ha i ν m) (by have := hc (i, ν); dsimp at this; omega),
      fun ν m => low_mono (hb ν (m + 1)) (by have := hc (ν, ν); dsimp at this; push_cast; rw [mul_add]; omega)⟩
  choose! C P hd h1 hP using key hu hρ
  choose B Bd B1 hB using exists_choose (K := K)
  refine ⟨(C + 1) * (Fintype.card ι * c + 1) + 1, fun f d hf => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = d + Fintype.card ι * c + 1 := ⟨_, rfl⟩
  let g (m : ι → ℕ) := f * (Matrix.of fun i ν => r i ν (m ν)).det
  have hg (m : ι → ℕ) : Low w (2 * wz w (m ·) + (M - ∑ i, m i : ℕ) - 1) (g m) := by
    refine low_mono (low_mul hf (low_det 0 (fun ν => 2 * (m ν * w ν) - m ν + c) fun i ν => low_mono (hr i ν _) (by simp; linarith))) ?_
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, wz, Pi.zero_apply, sum_const, card_univ, nsmul_eq_mul]
    rw [← Nat.cast_sum]; omega
  let Q (m : ι → ℕ) := (∏ i, B (m i)) * P m (M - ∑ i, m i) (g m)
  have Q0 (m : ι → ℕ) (h : M ≤ ∑ i, m i) : Q m = 0 :=
    mul_eq_zero_of_right _ (by simpa [Nat.sub_eq_zero_of_le h, Polynomial.mem_degreeLT] using hd _ _ _ (hg m))
  have Qd (m : ι → ℕ) : (Q m).natDegree ≤ M + C * M := by
    obtain h | h := le_total M (∑ i, m i)
    · simp [Q0 m h]
    exact Polynomial.natDegree_mul_le_of_le ((Polynomial.natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => Bd _).trans h))
      ((Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.1 (hd _ _ _ (hg m))).le).trans (by gcongr; omega))
  rw [alternating hr hz z0 rel hf (M := M) (by omega)]
  refine .trans ?_ ((lagrange (P := ∑ m ∈ Fintype.piFinset fun _ : ι => range (M + 1), Q m) ?_).trans (sum_congr rfl fun N _ => ?_))
  · simp only [Polynomial.eval_finsetSum, Q, Polynomial.eval_mul, Polynomial.eval_prod, B1, h1 _ _ _ (hg _)]; rfl
  · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => Qd m).trans_lt ?_
    rw [hM]; linarith [Nat.zero_le ((C + 1) * (Fintype.card ι * c) * d)]
  have QN (m : ι → ℕ) : (Q m).eval (N : K) = (∏ i, (N.choose (m i) : K)) * (P m (M - ∑ i, m i) (g m)).eval (N : K) := by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod, hB]
  congr 1
  simp only [smul_sum, ← Nat.cast_smul_eq_nsmul K, ← smul_mul_assoc]
  rw [det_sum]
  simp only [Polynomial.eval_finsetSum, mul_sum, map_sum, LinearMap.sum_apply, coeff_sum]
  rw [← finsum_eq_sum_of_support_subset, finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun _ : ι => range (N + 1))]
  · refine sum_congr rfl fun m hm => ?_
    rw [QN, hP _ _ _ (hg m) N (by simpa [Nat.lt_succ_iff] using hm), mul_left_comm f]
    simp only [prod_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply, coeff_smul, smul_eq_mul]
    exact mul_left_comm _ _ _
  · refine fun m hm => Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2 <| not_lt.1 fun h => hm ?_
    exact (QN m).trans (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt h])) _)
  · refine fun m hm => Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2 <| not_lt.1 fun h => hm ?_
    simp [Q0 m (h.le.trans (single_le_sum (by simp) (mem_univ i)))]

end PCurvatureTheory.Diag
