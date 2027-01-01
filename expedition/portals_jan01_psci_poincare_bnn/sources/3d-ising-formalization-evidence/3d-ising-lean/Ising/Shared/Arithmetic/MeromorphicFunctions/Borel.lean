import Ising.Shared.Arithmetic.MeromorphicFunctions.Kronecker
import Ising.Shared.Arithmetic.MeromorphicFunctions.Poles

/-!
# The degree-one case of Theorem 1.4: Borel–Pólya–Bertrandias

`artMer_rational_of_meromorphic`: a power series `f ∈ ℚ⟦z⟧` with common denominators
`d_N ≤ D^{N+1}` of its coefficients through degree `N`, convergent near `0`, whose sum agrees near
`0` with a function meromorphic on `ℂ`, is rational. This is the statement "algebraic of degree
one over `Mer(ℂ)` implies algebraic over `ℚ(z)`" of Proposition 9.3, proved without it.

Proof (Borel, Pólya). Clear the poles in the disc `|z| ≤ 2D` by a polynomial `Q`, `Q(0) = 1`, of
degree `m` (`artMer_exists_pole_clearing`): `‖(Q f)ₙ‖ ≤ K (2D)⁻ⁿ`. For `k = m + s`, the row
operations `rowᵢ ↦ Σ_l q_l row_{i-l}` (`i ≥ m`) turn the Hankel matrix `(a_{n+i+j})_{i,j ≤ k}`
into one whose last `s + 1` rows have entries `(Q f)_{n+i+j}`, without changing the determinant
(`artMer_hankel_det_rowop`). Hence `d_{n+2k}^{k+1} det` is an integer of size at most `C θⁿ`,
`θ = (DA)^m / 2^{s+1} < 1` for `s` large (`|aₙ| ≤ S Aⁿ`); it vanishes for large `n`. Kronecker's
criterion (`artMer_kronecker`) gives a linear recurrence, i.e. `q f` is a polynomial.
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial NNReal

namespace Ising3D

/-- Row-wise determinant bound: if `‖M i j‖ ≤ b i`, then `‖det M‖ ≤ r! Π_i b i`. -/
theorem artMer_norm_det_le {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (b : Fin r → ℝ)
    (hb : ∀ i j, ‖M i j‖ ≤ b i) : ‖M.det‖ ≤ r.factorial * ∏ i, b i := by
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ (norm_nonneg _).trans (hb i i)
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin r), ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ i, b i := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hσ : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hσ, norm_prod]
        calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, b (σ i) :=
              Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hb _ _
          _ = ∏ i, b i := Equiv.prod_comp σ b
    _ = r.factorial * ∏ i, b i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

/-- **Row operations by a polynomial.** If `Q(0) = 1` and `deg Q ≤ m`, replacing the rows
`i ≥ m` of the Hankel matrix `(a_{n+i+j})` by `Σ_l q_l row_{i-l}` gives the rows
`((Q f)_{n+i+j})_j`, and does not change the determinant. -/
theorem artMer_hankel_det_rowop (aC : ℕ → ℂ) (fc : ℂ⟦X⟧) (hfc : ∀ n, coeff n fc = aC n)
    (Q : ℂ[X]) (hQ0 : Q.coeff 0 = 1) (m k : ℕ) (hm : Q.natDegree ≤ m) (n : ℕ) :
    (artMerHankel aC k n).det = (Matrix.of fun i j : Fin (k + 1) ↦
      if (i : ℕ) < m then aC (n + i + j) else coeff (n + i + j) ((Q : ℂ⟦X⟧) * fc)).det := by
  classical
  set L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun i i' ↦
    if (i : ℕ) < m then (if i = i' then 1 else 0)
    else (if (i' : ℕ) ≤ i then Q.coeff (i - i') else 0) with hL
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L ?_]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [hL, Matrix.of_apply, ↓reduceIte, le_refl, Nat.sub_self, hQ0]
      split_ifs <;> rfl
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      simp only [hL, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · exact absurd (h2 ▸ hij') (lt_irrefl _)
      · rfl
      · omega
      · rfl
  have hLM : L * artMerHankel aC k n = Matrix.of fun i j : Fin (k + 1) ↦
      if (i : ℕ) < m then aC (n + i + j) else coeff (n + i + j) ((Q : ℂ⟦X⟧) * fc) := by
    ext i j
    simp only [Matrix.mul_apply, hL, artMerHankel, Matrix.of_apply]
    split_ifs with hi
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · push Not at hi
      simp only [ite_mul, zero_mul]
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ coeff x (Q : ℂ⟦X⟧) * coeff y fc)]
      rw [Fin.sum_univ_eq_sum_range (fun i' ↦ if i' ≤ (i : ℕ) then
        Q.coeff (i - i') * aC (n + i' + j) else 0) (k + 1)]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (k + 1)).filter (· ≤ (i : ℕ)) = Finset.range (i + 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, ← Finset.sum_range_reflect]
      have hsub : Finset.range (i + 1) ⊆ Finset.range (n + i + j + 1) :=
        Finset.range_subset_range.mpr (by omega)
      rw [← Finset.sum_subset hsub fun x hx hx' ↦ by
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by simp only [Finset.mem_range] at hx hx'; omega), zero_mul]]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [Polynomial.coeff_coe, hfc]
      congr 2 <;> omega
  rw [← hLM, Matrix.det_mul, hLdet, one_mul]

/-- **Integrality of Hankel determinants.** If `d a_l ∈ ℤ` for `l ≤ n + 2k` and
`d^{k+1} |det(a_{n+i+j})| < 1`, then the determinant vanishes. -/
theorem artMer_hankel_det_eq_zero_of_small (a : ℕ → ℚ) (k n d : ℕ) (hd : 0 < d)
    (hint : ∀ l ≤ n + 2 * k, ∃ z : ℤ, (d : ℚ) * a l = z)
    (hsmall : (d : ℝ) ^ (k + 1) * |(((artMerHankel a k n).det : ℚ) : ℝ)| < 1) :
    (artMerHankel a k n).det = 0 := by
  classical
  choose z hz using hint
  set zM : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    Matrix.of fun i j ↦ z (n + i + j) (by omega) with hzM
  have hmap : (Int.castRingHom ℚ).mapMatrix zM = (d : ℚ) • artMerHankel a k n := by
    ext i j
    simp only [hzM, artMerHankel, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, eq_intCast]
    exact (hz _ _).symm
  have hdet : ((zM.det : ℤ) : ℚ) = (d : ℚ) ^ (k + 1) * (artMerHankel a k n).det := by
    have h1 := (Int.castRingHom ℚ).map_det zM
    rw [hmap, Matrix.det_smul, Fintype.card_fin] at h1
    simpa using h1
  have hz0 : zM.det = 0 := by
    rw [← Int.abs_lt_one_iff]
    have h2 : ((|zM.det| : ℤ) : ℝ) < 1 := by
      rw [Int.cast_abs, ← Rat.cast_intCast, hdet, Rat.cast_mul, abs_mul, Rat.cast_pow,
        Rat.cast_natCast, abs_pow, Nat.abs_cast]
      exact hsmall
    exact_mod_cast h2
  have h3 : (d : ℚ) ^ (k + 1) * (artMerHankel a k n).det = 0 := by
    rw [← hdet, hz0, Int.cast_zero]
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ (by exact_mod_cast hd.ne'))

/-- `Π_{i ≤ k} (if i < m then x else y) = x^m y^{s+1}` for `k = m + s`. -/
theorem artMer_prod_ite_fin (m s : ℕ) (x y : ℝ) :
    ∏ i : Fin (m + s + 1), (if (i : ℕ) < m then x else y) = x ^ m * y ^ (s + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ if i < m then x else y) (m + s + 1),
    show m + s + 1 = m + (s + 1) by omega, Finset.prod_range_add]
  congr 1
  · have e : ∀ i ∈ Finset.range m, (if i < m then x else y) = x := fun i hi ↦ by
      simp only [Finset.mem_range.mp hi, ↓reduceIte]
    rw [Finset.prod_congr rfl e, Finset.prod_const, Finset.card_range]
  · have e : ∀ i ∈ Finset.range (s + 1), (if m + i < m then x else y) = y := fun i _ ↦ by
      simp only [show ¬ (m + i < m) by omega, ↓reduceIte]
    rw [Finset.prod_congr rfl e, Finset.prod_const, Finset.card_range]

/-- **Stage M1' (degree one: Borel-Pólya-Bertrandias).** Under the same arithmetic and
convergence hypotheses, if the sum of `f` agrees near `0` with a function meromorphic on `ℂ`,
then `f` is rational. -/
theorem artMer_rational_of_meromorphic (f : ℚ⟦X⟧) (D : ℕ) (hD : 1 ≤ D)
    (hden : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
      ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * coeff n f = a)
    (ρ : ℝ) (hρ : 0 < ρ) (hconv : Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n)
    (c : ℂ → ℂ) (hc : MeromorphicOn c Set.univ)
    (hcf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z = artMerSum (map (algebraMap ℚ ℂ) f) z) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ (q : ℚ⟦X⟧) * f = (p : ℚ⟦X⟧) := by
  classical
  set a : ℕ → ℚ := fun n ↦ coeff n f with ha
  set fc : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) f with hfcdef
  set aC : ℕ → ℂ := fun n ↦ ((a n : ℚ) : ℂ) with haC
  have hfc : ∀ n, coeff n fc = aC n := fun n ↦ by
    rw [hfcdef, coeff_map, eq_ratCast]
  -- the coefficient bound `|aₙ| ≤ S Aⁿ`
  set S : ℝ := ∑' n, |((coeff n f : ℚ) : ℝ)| * ρ ^ n with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  set A : ℝ := max 1 ρ⁻¹ with hAdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  have haA : ∀ n, ‖aC n‖ ≤ S * A ^ n := fun n ↦ by
    have h1 : |((coeff n f : ℚ) : ℝ)| * ρ ^ n ≤ S :=
      hconv.le_tsum n fun j _ ↦ by positivity
    have h2 : |((coeff n f : ℚ) : ℝ)| ≤ S * ρ⁻¹ ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h1
    rw [haC, Complex.norm_ratCast]
    exact h2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) hS0)
  have hgeo : artMerGeom fc := ⟨S, A, hA0, fun n ↦ by rw [hfc]; exact haA n⟩
  -- clear the poles in the disc of radius `2D`
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨Q, hQ0, Kg, hKg⟩ := artMer_exists_pole_clearing fc hgeo c hc hcf
    (2 * D : ℝ≥0) (mul_pos two_pos (Nat.cast_pos.mpr hD))
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at hKg
  have hKg0 : 0 ≤ Kg := by simpa using (norm_nonneg _).trans (hKg 0)
  set m := Q.natDegree with hmdef
  set ε : ℝ := (2 * D : ℝ)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact inv_le_one_of_one_le₀ (by linarith [(by exact_mod_cast hD : (1 : ℝ) ≤ D)])
  -- the number of `g`-rows
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (((D : ℝ) * A) ^ m) one_lt_two
  set k := m + s with hk
  set θ : ℝ := (D : ℝ) ^ (k + 1) * A ^ m * ε ^ (s + 1) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    have e : θ = ((D : ℝ) * A) ^ m * ((D : ℝ) * ε) ^ (s + 1) := by
      rw [hθ, hk, mul_pow, mul_pow]
      ring
    have hDε : (D : ℝ) * ε = 1 / 2 := by
      rw [hε]
      field_simp
    rw [e, hDε, div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    exact hs.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ s))
  set C0 : ℝ := (D : ℝ) ^ ((2 * k + 1) * (k + 1)) * (k + 1).factorial *
    (S ^ m * A ^ (2 * k * m)) * Kg ^ (s + 1) with hC0
  have hev : ∀ᶠ n in atTop, C0 * θ ^ n < 1 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C0
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  -- the Hankel determinants vanish for `n ≥ n₀`
  have hdet : ∀ n ≥ n₀, (artMerHankel a k n).det = 0 := by
    intro n hn
    obtain ⟨d, hd0, hdD, hint⟩ := hden (n + 2 * k)
    refine artMer_hankel_det_eq_zero_of_small a k n d hd0 hint ?_
    -- the complex determinant
    have hmapdet : (((artMerHankel a k n).det : ℚ) : ℂ) = (artMerHankel aC k n).det := by
      rw [← eq_ratCast (algebraMap ℚ ℂ), RingHom.map_det]
      congr 1
    have hrow := artMer_hankel_det_rowop aC fc hfc Q hQ0 m k (le_refl _) n
    have hbound : ‖(artMerHankel aC k n).det‖ ≤
        (k + 1).factorial * ((S * A ^ (n + 2 * k)) ^ m * (Kg * ε ^ n) ^ (s + 1)) := by
      rw [hrow]
      have := artMer_norm_det_le (Matrix.of fun i j : Fin (k + 1) ↦
        if (i : ℕ) < m then aC (n + i + j) else coeff (n + i + j) ((Q : ℂ⟦X⟧) * fc))
        (fun i : Fin (k + 1) ↦
        if (i : ℕ) < m then S * A ^ (n + 2 * k) else Kg * ε ^ n) fun i j ↦ by
          simp only [Matrix.of_apply]
          split_ifs with hi
          · exact (haA _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hA1 (by omega)) hS0)
          · refine (hKg _).trans (mul_le_mul_of_nonneg_left ?_ hKg0)
            exact pow_le_pow_of_le_one hε0.le hε1 (by omega)
      rw [hk] at this ⊢
      rwa [artMer_prod_ite_fin] at this
    have hd' : (d : ℝ) ^ (k + 1) ≤ (D : ℝ) ^ ((n + 2 * k + 1) * (k + 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdD) _
    have habs : |(((artMerHankel a k n).det : ℚ) : ℝ)| = ‖(artMerHankel aC k n).det‖ := by
      rw [← hmapdet, Complex.norm_ratCast]
    rw [habs]
    calc (d : ℝ) ^ (k + 1) * ‖(artMerHankel aC k n).det‖
        ≤ (D : ℝ) ^ ((n + 2 * k + 1) * (k + 1)) *
          ((k + 1).factorial * ((S * A ^ (n + 2 * k)) ^ m * (Kg * ε ^ n) ^ (s + 1))) :=
          mul_le_mul hd' hbound (norm_nonneg _) (by positivity)
      _ = C0 * θ ^ n := by
          rw [hC0, hθ, hk]
          ring
      _ < 1 := hn₀ n hn
  -- Kronecker: a linear recurrence
  obtain ⟨μ, ⟨j₀, hj₀, hμ⟩, N, hN⟩ := artMer_kronecker k a n₀ hdet
  set q : ℚ[X] := ∑ l ∈ Finset.range (k + 1), Polynomial.C (μ (k - l)) * Polynomial.X ^ l with hq
  have hqcoeff : ∀ l, q.coeff l = if l ≤ k then μ (k - l) else 0 := fun l ↦ by
    rw [hq, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨trunc (N + k) ((q : ℚ⟦X⟧) * f), q, ?_, ?_⟩
  · intro h0
    apply hμ
    have := hqcoeff (k - j₀)
    rw [h0, Polynomial.coeff_zero] at this
    simp only [Nat.sub_le, ↓reduceIte, Nat.sub_sub_self hj₀] at this
    exact this.symm
  · ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · push Not at hn
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ coeff x (q : ℚ⟦X⟧) * coeff y f)]
      have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_subset_range.mpr (by omega)
      rw [← Finset.sum_subset hsub fun x hx hx' ↦ by
        have hxk : ¬ x ≤ k := by simp only [Finset.mem_range] at hx'; omega
        rw [Polynomial.coeff_coe, hqcoeff]
        simp only [hxk, ↓reduceIte, zero_mul]]
      rw [← hN (n - k) (by omega), ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [Polynomial.coeff_coe, hqcoeff]
      split_ifs with hxk
      swap
      · omega
      have e1 : k + 1 - 1 - x = k - x := by omega
      rw [e1, show k - (k - x) = x by omega, show n - (k - x) = n - k + x by omega]

end Ising3D
