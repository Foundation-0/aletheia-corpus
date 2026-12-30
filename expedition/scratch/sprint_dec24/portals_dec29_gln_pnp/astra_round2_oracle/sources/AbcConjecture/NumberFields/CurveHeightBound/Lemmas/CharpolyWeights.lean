import AbcConjecture.NumberFields.CurveHeightBound.RepresentativeStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

variable {K : Type} [Field K]

private theorem natDegree_sum_le_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → K[X]) (b : ℤ)
    (h : ∀ x ∈ s, f x ≠ 0 → ((f x).natDegree : ℤ) ≤ b) :
    ∑ x ∈ s, f x ≠ 0 → ((∑ x ∈ s, f x).natDegree : ℤ) ≤ b := by
  refine Finset.sum_induction f (fun p : K[X] => p ≠ 0 → (p.natDegree : ℤ) ≤ b) ?_ ?_ h
  · intro p q hp hq hpq
    by_cases h1 : p = 0
    · rw [h1, zero_add] at hpq ⊢
      exact hq hpq
    by_cases h2 : q = 0
    · rw [h2, add_zero] at hpq ⊢
      exact hp hpq
    have e1 := hp h1
    have e2 := hq h2
    rcases le_max_iff.mp (natDegree_add_le p q) with h3 | h3
    · have h4 : ((p + q).natDegree : ℤ) ≤ p.natDegree := by exact_mod_cast h3
      linarith
    · have h4 : ((p + q).natDegree : ℤ) ≤ q.natDegree := by exact_mod_cast h3
      linarith
  · intro h0
    exact absurd rfl h0

private theorem wt_zero {a : ℕ} {b : ℤ} : HasWeightedDegreeLE a b (0 : K[X][X]) := by
  intro i hi
  simp at hi

private theorem wt_add {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a b u) (hv : HasWeightedDegreeLE a b v) :
    HasWeightedDegreeLE a b (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact hv i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have e1 := hu i h1
  have e2 := hv i h2
  rcases le_max_iff.mp (natDegree_add_le (u.coeff i) (v.coeff i)) with h3 | h3
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by
      exact_mod_cast h3
    linarith
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by
      exact_mod_cast h3
    linarith

private theorem wt_neg {a : ℕ} {b : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a b u) : HasWeightedDegreeLE a b (-u) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [natDegree_neg]
  exact hu i (neg_ne_zero.mp hi)

private theorem wt_sub {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a b u) (hv : HasWeightedDegreeLE a b v) :
    HasWeightedDegreeLE a b (u - v) := by
  rw [sub_eq_add_neg]
  exact wt_add hu (wt_neg hv)

private theorem wt_units_smul {a : ℕ} {b : ℤ} (s : ℤˣ) {u : K[X][X]} (hu : HasWeightedDegreeLE a b u) :
    HasWeightedDegreeLE a b (s • u) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hu
  · simpa using wt_neg hu

private theorem wt_mul {a : ℕ} {n m : ℤ} {u v : K[X][X]} (hu : HasWeightedDegreeLE a n u) (hv : HasWeightedDegreeLE a m v) :
    HasWeightedDegreeLE a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key := natDegree_sum_le_of_ne_zero (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => u.coeff x.1 * v.coeff x.2) (n + m - a * k) (by
      rintro ⟨i, j⟩ hx hne
      have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : u.coeff i ≠ 0 := left_ne_zero_of_mul hne
      have h2 : v.coeff j ≠ 0 := right_ne_zero_of_mul hne
      have e1 := hu i h1
      have e2 := hv j h2
      have e3 : ((u.coeff i * v.coeff j).natDegree : ℤ) ≤
          (u.coeff i).natDegree + (v.coeff j).natDegree := by
        exact_mod_cast natDegree_mul_le
      subst hij
      push_cast
      linarith) hk
  linarith

private theorem wt_sum {a : ℕ} {b : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (h : ∀ i ∈ s, HasWeightedDegreeLE a b (f i)) : HasWeightedDegreeLE a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasWeightedDegreeLE a b) (fun _ _ => wt_add) wt_zero h

private theorem wt_C_mul_X_pow {a : ℕ} {b : ℤ} {c : K[X]} {k : ℕ}
    (h : c ≠ 0 → (c.natDegree : ℤ) + a * k ≤ b) : HasWeightedDegreeLE a b (C c * X ^ k) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    exact h hi
  · exact absurd rfl hi

private theorem wt_C {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    HasWeightedDegreeLE a b (C c) := by
  have e : (C c : K[X][X]) = C c * X ^ 0 := by simp
  rw [e]
  exact wt_C_mul_X_pow fun hc => by simpa using h hc

private theorem wt_prod {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, HasWeightedDegreeLE a (b i) (f i)) : HasWeightedDegreeLE a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (wt_C (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact wt_mul (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem wt_modByMonic {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : HasWeightedDegreeLE a (a * N : ℤ) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → HasWeightedDegreeLE a n u → HasWeightedDegreeLE a n (u %ₘ G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · rwa [(modByMonic_eq_self_iff hG).2 hb]
  rw [not_lt] at hb
  have hG0 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hG0 hb
  have hNk : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]
    exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with hwdef
  have hwW : HasWeightedDegreeLE a (n - a * N) w := by
    refine wt_C_mul_X_pow fun _ => ?_
    have g := hu k hlc
    rw [Nat.cast_sub hNk]
    linarith
  have hwG : HasWeightedDegreeLE a n (w * G) := by
    have := wt_mul hwW hw
    rwa [sub_add_cancel] at this
  have hmod : u %ₘ G = (u - w * G) %ₘ G := by
    conv_lhs => rw [← sub_add_cancel u (w * G)]
    rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hG).2 (dvd_mul_left G w), add_zero]
  rw [hmod]
  by_cases hu' : u - w * G = 0
  · rw [hu', zero_modByMonic]
    exact wt_zero
  have hdeg : (w * G).degree = u.degree := by
    rw [hG.degree_mul, hwdef, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNk]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hwdef, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt hdeg.symm hu0 hlead
  have hnat : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  exact ih _ hnat n (u - w * G) rfl (wt_sub hu hwG)

private theorem leftMulMatrix_powerBasis'_apply {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

theorem wt_charpoly_leftMulMatrix {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hGw : HasWeightedDegreeLE a (a * N : ℤ) G) (hu : HasWeightedDegreeLE a (n : ℤ) u) :
    HasWeightedDegreeLE n ((N * n : ℕ) : ℤ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hMdef
  have hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hMdef, leftMulMatrix_powerBasis'_apply] at h ⊢
    have hx : (X : K[X][X]) ^ (j : ℕ) = C 1 * X ^ (j : ℕ) := by simp
    have hxw : HasWeightedDegreeLE a ((a : ℤ) * (j : ℕ)) ((X : K[X][X]) ^ (j : ℕ)) := by
      rw [hx]
      exact wt_C_mul_X_pow fun _ => by simp
    exact wt_modByMonic hG hN hGw _ _ _ rfl (wt_mul hu hxw) i h
  have hE : ∀ i j : Fin (AdjoinRoot.powerBasis' hG).dim, HasWeightedDegreeLE n ((n : ℤ) + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : M.charmatrix i i = X - C (M i i) := by simp
      have e2 : ((n : ℤ) + a * (i : ℕ) - a * (i : ℕ)) = n := by ring
      rw [e1, e2]
      have hX : HasWeightedDegreeLE n (n : ℤ) (X : K[X][X]) := by
        have e3 : (X : K[X][X]) = C 1 * X ^ 1 := by simp
        rw [e3]
        exact wt_C_mul_X_pow fun _ => by simp
      refine wt_sub hX (wt_C fun h => ?_)
      have := hM i i h
      linarith
    · have e1 : M.charmatrix i j = -C (M i j) := by simp [hij]
      rw [e1]
      refine wt_neg (wt_C fun h => ?_)
      have := hM i j h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  apply wt_sum
  intro σ _
  apply wt_units_smul
  have e := Equiv.sum_comp σ (fun j : Fin (AdjoinRoot.powerBasis' hG).dim => (a : ℤ) * (j : ℕ))
  have hsum : ∑ j : Fin (AdjoinRoot.powerBasis' hG).dim, ((n : ℤ) + a * (j : ℕ) - a * ((σ j : Fin _) : ℕ)) = ((N * n : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, add_sub_cancel_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← hsum]
  exact wt_prod _ _ _ fun j _ => hE (σ j) j

theorem charpoly_coeff_weight : CharpolyWeight := by
  intro K _ a N n G u hG hN hGw hu i hi
  have hGw' : HasWeightedDegreeLE a ((a : ℤ) * N) G := by
    rwa [Nat.cast_mul] at hGw
  have h := wt_charpoly_leftMulMatrix hG hN hGw' hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have e := h (N - i) h0
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ ((i * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi] at e ⊢
      nlinarith
    exact_mod_cast key

end AbcNumberFields.D
