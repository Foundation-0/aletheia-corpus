import Ising.Shared.Lattice.Coefficients.CoeffModelDefs

/-!
# Kronecker substitution: coefficients as base-`B` digits
-/

namespace Ising3D

/-- A finite sum of base-`B` digits placed at distinct positions below `p` is `< B ^ p`. -/
theorem sum_mul_pow_lt_pow_of_injOn {ι : Type*} (s : Finset ι) (pos : ι → ℕ) (c : ι → ℕ)
    (B p : ℕ) (hB : 0 < B) (hc : ∀ i ∈ s, c i < B) (hinj : Set.InjOn pos s)
    (hp : ∀ i ∈ s, pos i < p) :
    ∑ i ∈ s, c i * B ^ pos i < B ^ p := by
  have hgeom : ∀ n : ℕ, ∑ t ∈ Finset.range n, (B - 1) * B ^ t + 1 = B ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
      have : B - 1 + 1 = B := Nat.sub_add_cancel hB
      calc B ^ n + (B - 1) * B ^ n = (B - 1 + 1) * B ^ n := by ring
        _ = B ^ n * B := by rw [this, mul_comm]
  calc ∑ i ∈ s, c i * B ^ pos i ≤ ∑ i ∈ s, (B - 1) * B ^ pos i :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _ (by have := hc i hi; omega)
    _ = ∑ t ∈ s.image pos, (B - 1) * B ^ t :=
        (Finset.sum_image (f := fun t ↦ (B - 1) * B ^ t) fun x hx y hy h ↦ hinj hx hy h).symm
    _ ≤ ∑ t ∈ Finset.range p, (B - 1) * B ^ t := by
        apply Finset.sum_le_sum_of_subset
        intro t ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        exact Finset.mem_range.2 (hp i hi)
    _ < B ^ p := by have := hgeom p; omega

/-- Base-`B` digit extraction: in a sum of digits `c i < B` placed at distinct positions `pos i`,
the digit at position `pos i₀` is `c i₀`. -/
theorem sum_mul_pow_div_pow_mod_of_injOn {ι : Type*} (s : Finset ι) (pos : ι → ℕ) (c : ι → ℕ)
    (B : ℕ) (hc : ∀ i ∈ s, c i < B) (hinj : Set.InjOn pos s) (i₀ : ι) (hi₀ : i₀ ∈ s) :
    (∑ i ∈ s, c i * B ^ pos i) / B ^ pos i₀ % B = c i₀ := by
  classical
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hc i₀ hi₀)
  set p := pos i₀ with hpdef
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ pos i < p)]
  have hhi : ∑ i ∈ s.filter (fun i ↦ ¬pos i < p), c i * B ^ pos i =
      B ^ p * ∑ i ∈ s.filter (fun i ↦ ¬pos i < p), c i * B ^ (pos i - p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : p ≤ pos i := by have := (Finset.mem_filter.1 hi).2; omega
    calc c i * B ^ pos i = c i * B ^ (p + (pos i - p)) := by rw [Nat.add_sub_cancel' hle]
      _ = B ^ p * (c i * B ^ (pos i - p)) := by rw [pow_add]; ring
  have hlo : ∑ i ∈ s.filter (fun i ↦ pos i < p), c i * B ^ pos i < B ^ p :=
    sum_mul_pow_lt_pow_of_injOn _ pos c B p hB (fun i hi ↦ hc i (Finset.mem_filter.1 hi).1)
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
      (fun i hi ↦ (Finset.mem_filter.1 hi).2)
  rw [hhi, Nat.add_mul_div_left _ _ (pow_pos hB p), Nat.div_eq_of_lt hlo, zero_add]
  have hmem : i₀ ∈ s.filter (fun i ↦ ¬pos i < p) := Finset.mem_filter.2 ⟨hi₀, lt_irrefl _⟩
  rw [← Finset.add_sum_erase _ _ hmem, Nat.sub_self, pow_zero, mul_one]
  have hdvd : B ∣ ∑ i ∈ (s.filter (fun i ↦ ¬pos i < p)).erase i₀, c i * B ^ (pos i - p) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.1 hi
    obtain ⟨his, hle⟩ := Finset.mem_filter.1 hi'
    have hlt : p < pos i := by
      rcases lt_or_eq_of_le (not_lt.1 hle) with h | h
      · exact h
      · exact absurd (hinj his hi₀ h.symm) hne
    exact Dvd.dvd.mul_left (dvd_pow_self B (by omega)) _
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc i₀ hi₀)]

/-- The Kronecker position `a + D j + D² k` determines `(a, j)` and `k` when `a, j < D`. -/
theorem kronPos_inj {D a j k a' j' k' : ℕ} (ha : a < D) (hj : j < D) (ha' : a' < D)
    (hj' : j' < D) (h : kronPos D a j k = kronPos D a' j' k') : a = a' ∧ j = j' ∧ k = k' := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) ha
  have e : ∀ x y z : ℕ, kronPos D x y z = x + D * (y + D * z) := fun x y z ↦ by
    unfold kronPos; ring
  rw [e, e] at h
  have h1 : a = a' := by
    have := congrArg (· % D) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  subst h1
  have h2 : j + D * k = j' + D * k' := Nat.eq_of_mul_eq_mul_left hD (by omega)
  have h3 : j = j' := by
    have := congrArg (· % D) h2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using this
  subst h3
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hD (by omega)⟩

/-- If every coefficient of `Q` is `< B` and every exponent of `Q` is `< D`, the coefficients of
`Q` are the base-`B` digits of `Q(B, B^D, B^(D²))`. -/
theorem coeff_eq_digitAt_eval (Q : MvPolynomial (Fin 3) ℕ) (B D : ℕ) (hB : ∀ k, Q.coeff k < B)
    (hD : ∀ k ∈ Q.support, ∀ d, k d < D) (k : Fin 3 →₀ ℕ) :
    Q.coeff k =
      digitAt (MvPolynomial.eval ![B, B ^ D, B ^ (D * D)] Q) B D (k 0) (k 1) (k 2) := by
  set pos : (Fin 3 →₀ ℕ) → ℕ := fun k' ↦ kronPos D (k' 0) (k' 1) (k' 2) with hpos
  have heval : MvPolynomial.eval ![B, B ^ D, B ^ (D * D)] Q =
      ∑ k' ∈ Q.support, Q.coeff k' * B ^ pos k' := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hpos, kronPos]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  by_cases hk : k 0 < D ∧ k 1 < D ∧ k 2 < D
  · have hkD : ∀ d, k d < D := by
      intro d
      fin_cases d
      exacts [hk.1, hk.2.1, hk.2.2]
    have hall : ∀ k' ∈ insert k Q.support, ∀ d, k' d < D := by
      intro k' hk'
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      · exact hkD
      · exact hD k' hk'
    have hinj : Set.InjOn pos (insert k Q.support : Finset _) := by
      intro x hx y hy hxy
      obtain ⟨h0, h1, h2⟩ := kronPos_inj (hall x hx 0) (hall x hx 1) (hall y hy 0)
        (hall y hy 1) hxy
      ext d
      fin_cases d
      exacts [h0, h1, h2]
    have hsum : ∑ k' ∈ Q.support, Q.coeff k' * B ^ pos k' =
        ∑ k' ∈ insert k Q.support, Q.coeff k' * B ^ pos k' := by
      refine Finset.sum_subset (Finset.subset_insert _ _) fun x _ hx ↦ ?_
      rw [MvPolynomial.notMem_support_iff.1 hx, zero_mul]
    rw [digitAt, ite_eq_left_of_eq_true _ _ (eq_true hk), heval, hsum]
    exact (sum_mul_pow_div_pow_mod_of_injOn _ pos Q.coeff B (fun i _ ↦ hB i) hinj k
      (Finset.mem_insert_self _ _)).symm
  · have hnot : k ∉ Q.support := fun hmem ↦ hk ⟨hD k hmem 0, hD k hmem 1, hD k hmem 2⟩
    rw [MvPolynomial.notMem_support_iff.1 hnot, digitAt, ite_eq_right_of_eq_false _ _ (eq_false hk)]

/-- A coefficient of a power of a polynomial with natural coefficients is at most the power of
the sum of its coefficients. -/
theorem coeff_pow_le_eval_one_pow (Q : MvPolynomial (Fin 3) ℕ) (r : ℕ) (k : Fin 3 →₀ ℕ) :
    (Q ^ r).coeff k ≤ MvPolynomial.eval (fun _ ↦ 1) Q ^ r := by
  rw [← map_pow, MvPolynomial.eval_eq']
  simp only [one_pow, Finset.prod_const_one, mul_one]
  by_cases hk : k ∈ (Q ^ r).support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
  · rw [MvPolynomial.notMem_support_iff.1 hk]
    exact Nat.zero_le _

/-- Exponents of a power are at most `r` times the exponent bound. -/
theorem le_of_mem_support_pow (Q : MvPolynomial (Fin 3) ℕ) (N : ℕ)
    (hQ : ∀ k ∈ Q.support, ∀ d, k d ≤ N) (r : ℕ) :
    ∀ k ∈ (Q ^ r).support, ∀ d, k d ≤ r * N := by
  induction r with
  | zero =>
    intro k hk d
    rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hk
    have : (0 : Fin 3 →₀ ℕ) = k := by
      by_contra h
      exact hk (by simp [h])
    simp [← this]
  | succ r ih =>
    intro k hk d
    rw [pow_succ] at hk
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hk)
    rw [Finsupp.add_apply, Nat.succ_mul]
    exact Nat.add_le_add (ih x hx d) (hQ y hy d)

end Ising3D
