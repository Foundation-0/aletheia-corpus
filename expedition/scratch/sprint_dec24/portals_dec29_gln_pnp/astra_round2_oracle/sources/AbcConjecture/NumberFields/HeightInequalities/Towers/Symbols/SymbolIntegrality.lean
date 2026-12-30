module
public import AbcConjecture.NumberFields.TorusDescent.Saturation
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SymbolDegrees

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
namespace SymbolIntegers
open Polynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws

variable {σ : Type}

def ScaledSmall (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧ AbcNumberFields.V.EffectiveHeightInequalities.Bounded s F

theorem pow_le_two_pow_mul (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem bounded_C_pow {D y g : ℕ} (h : D * y ≤ g) :
    AbcNumberFields.V.EffectiveHeightInequalities.Bounded g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  bounded_C (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (pow_le_two_pow_mul D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem ScaledSmall.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : ScaledSmall D x s q) (hs : s ≤ s') :
    ScaledSmall D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, bounded_mono hs hb⟩

theorem scaledSmall_zero (D x s : ℕ) : ScaledSmall D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, bounded_zero s⟩

theorem ScaledSmall.raise {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : ScaledSmall D x s q) (y : ℕ) :
    ScaledSmall D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, bounded_mul (bounded_C_pow le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem bounded_mul_apply {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded g (A i j)) (hB : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded h (B i j)) (i j : Fin n) :
    AbcNumberFields.V.EffectiveHeightInequalities.Bounded (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using bounded_sum Finset.univ _ fun l _ => bounded_mul (hA i l) (hB l j)

theorem bounded_pow_apply {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded g (A i j)) (m : ℕ) (i j : Fin n) :
    AbcNumberFields.V.EffectiveHeightInequalities.Bounded (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact bounded_C (by simp)
    · exact bounded_zero _
  | succ m ih =>
    rw [pow_succ]
    exact bounded_mono (le_of_eq (by ring)) (bounded_mul_apply (fun i j => ih i j) hA i j)

theorem optionEquivLeft_rename_some (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem bounded_charpoly_coeff {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded s (A i j)) (k : ℕ) :
    AbcNumberFields.V.EffectiveHeightInequalities.Bounded (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact bounded_add (bounded_mono (by omega) (bounded_X _))
        (bounded_mono (by omega) (bounded_neg (bounded_rename (hA i j) _)))
    · rw [zero_add]; exact bounded_mono (by omega) (bounded_neg (bounded_rename (hA i j) _))
  have hdet := bounded_det B hB
  have hmap : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, optionEquivLeft_rename_some, MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, optionEquivLeft_rename_some]
  have h := (boundedPoly_optionEquivLeft hdet).2 k
  rw [hmap] at h
  simpa using h

theorem coeff_comp_C_mul_X {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem charpoly_smul_comp {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R) (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem scaledSmall_charpoly_coeff {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (Az : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hAz : Az.map (MvPolynomial.map (Int.castRingHom ℚ)) = (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded s (Az i j)) (k : ℕ) :
    ScaledSmall D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((SymbolDegrees.natDegree_charpoly A).trans_lt hk)]
    exact scaledSmall_zero _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * Az.charpoly.coeff k, ?_,
    bounded_mul (bounded_C_pow (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (bounded_charpoly_coeff Az hs k)⟩
  have h1 := congrArg (fun p => p.coeff k) (charpoly_smul_comp (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeff_comp_C_mul_X, coeff_C_mul, Fintype.card_fin] at h1
  rw [← hAz, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem scaledSmall_monicDerivative {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, ScaledSmall D x s (g.coeff i)) (i : ℕ) :
    ScaledSmall D (x + 1) (D + s) ((monicDerivative n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [monicDerivative, coeff_smul, coeff_derivative, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using scaledSmall_zero (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, bounded_mul (bounded_C ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, monicDerivative, coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le

theorem exponent_split {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring

theorem scaledSmall_criticalValues {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, ScaledSmall D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    ScaledSmall D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((criticalValues n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := scaledSmall_monicDerivative hD hg hc
  choose H hH hHb using hh
  choose G hG hGb using hc
  let Cz : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have hCz : Cz.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      companion n (monicDerivative n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [Cz, companion, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have hCb : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded (D + s) (Cz i j) := by
    intro i j
    simp only [Cz, Matrix.of_apply]
    split_ifs
    · exact bounded_neg (hHb i)
    · exact bounded_C_pow (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact bounded_zero _
  have hpow : ∀ m, (Cz ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      companion n (monicDerivative n g) ^ m := fun m => by
    rw [Matrix.map_pow, hCz, _root_.smul_pow]
  let Az : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G (m + k)) • Cz ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have hAz : Az.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (companion n (monicDerivative n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [Az]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply, Matrix.sum_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpm := congrFun (congrFun (hpow m) i) j
    rw [Matrix.map_apply] at hpm
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hpm, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, exponent_split hm', pow_add, pow_add, pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have hAb : ∀ i j, AbcNumberFields.V.EffectiveHeightInequalities.Bounded
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (Az i j) := by
    intro i j
    simp only [Az, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := bounded_sum (Finset.range (n + 2)) _ fun m hm => bounded_mono (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (bounded_mul (bounded_mul (bounded_mul (bounded_C_pow (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (bounded_C (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_)) (hGb (m + k)))
        (bounded_pow_apply hCb m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := scaledSmall_charpoly_coeff _ Az hAz hAb i
  simpa [criticalValues] using this

theorem scaledSmall_criticalValues_le {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, ScaledSmall D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    ScaledSmall D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D)) ((criticalValues n k g).coeff i) := by
  refine (scaledSmall_criticalValues hD hk hg hc hxs i).mono ?_
  have hnD : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

theorem scaledSmall_symbols {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, ScaledSmall D x s (g.coeff i)) →
    ∀ q ∈ symbols n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      ScaledSmall D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [symbols] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [symbols, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have hfac' : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [symbols] at hq
      obtain ⟨x', hx', h'⟩ := scaledSmall_symbols hD0 n (x + 1) (D + s) (monicDerivative n g) hfac'
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (scaledSmall_monicDerivative hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤ 13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have hnD : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := scaledSmall_symbols hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (criticalValues n k g) hfac' (SymbolDegrees.natDegree_charpoly _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (scaledSmall_criticalValues_le hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring

end SymbolIntegers
end AbcNumberFields.TorusTowers
