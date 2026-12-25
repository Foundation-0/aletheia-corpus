import Conjectures.TriangularDnQuadruples.Large

/-!
# No solution of the Pell system with `l ≤ 4` (Section 6)

For `l ≤ 4` the value `2 n c' = Uy l · Uy (l + 1)` is one of `6, 210, 7140, 242556`, which, with
`p ≡ 3, 5 (mod 8)`, leaves fourteen pairs `(l, p)` with `p` prime (for `l = 3` the composite `p = 69`
also passes the divisibility test).  For each of them the gap principle, iterated from
`k₀ = 26, 7, 5, 4` (for `l = 1, 2, 3, 4`), bounds `j ≤ 105, 46, 45, 45`.
For every remaining `j` either `2 n ∤ Uy j · Uy (j + 1)`, or `8 p² c' d' + 1` is not a square modulo
one of two or three listed moduli; this check is `rangeOK`, evaluated by the kernel.
-/

namespace TriangularDnQuadruples

noncomputable section

/-- `true` when `r` is not a square modulo `m`. -/
def nonSq (r m : ℕ) : Bool := (List.range m).all fun z => z * z % m != r

/-- `true` when no `d'` with `2 n d' = Uy j · Uy (j + 1)` makes `8 p² c' d' + 1` a square, as
witnessed by one of the moduli `ms`. -/
def jOK (p n c' j : ℕ) (ms : List ℕ) : Bool :=
  Uy j * Uy (j + 1) % (2 * n) != 0 ||
    ms.any fun m => decide (0 < m) && nonSq ((8 * p ^ 2 * c' * (Uy j * Uy (j + 1) / (2 * n)) + 1) % m) m

/-- `jOK` for every `j` with `l < j ≤ J`. -/
def rangeOK (p n c' l J : ℕ) (ms : List ℕ) : Bool :=
  (List.range' (l + 1) (J - l)).all fun j => jOK p n c' j ms

theorem nonSq_spec (r m Z : ℕ) (hm : 0 < m) (h : nonSq r m = true) : Z ^ 2 % m ≠ r := by
  intro hZ
  unfold nonSq at h
  rw [List.all_eq_true] at h
  have := h (Z % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  simp only [bne_iff_ne, ne_eq] at this
  apply this
  rw [← Nat.mul_mod, ← pow_two]
  exact hZ

theorem rangeOK_spec (p n c' l J j d' Z' : ℕ) (ms : List ℕ) (hn : 0 < n)
    (h : rangeOK p n c' l J ms = true) (hlj : l < j) (hjJ : j ≤ J)
    (hd : 2 * n * d' = Uy j * Uy (j + 1)) (hZ : 8 * p ^ 2 * c' * d' + 1 = Z' ^ 2) : False := by
  unfold rangeOK at h
  rw [List.all_eq_true] at h
  have hj := h j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  unfold jOK at hj
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hj
  rcases hj with hj | ⟨m, -, hm, hns⟩
  · apply hj
    rw [← hd]
    exact Nat.mul_mod_right _ _
  · have hb : Uy j * Uy (j + 1) / (2 * n) = d' := by
      rw [← hd]; exact Nat.mul_div_cancel_left d' (by omega)
    rw [hb, hZ] at hns
    exact nonSq_spec _ m Z' hm hns rfl

/-- One pair `(l, p)`: the gap principle from `k₀` bounds `j ≤ J`, and `rangeOK` excludes the rest. -/
theorem tuple_case (p n c' d' Z' l j k₀ J : ℕ) (ms : List ℕ) (hn : 8 * n + 1 = p ^ 2)
    (hsol : PellSolution p n c' d' Z' l j) (hk₀ : 1 ≤ k₀) (hn0 : 0 < n)
    (hM : 1 < ((Tp l ^ 2 : ℕ) : ℝ))
    (hr : 5 * (5 / 3) * (1 + 5 * (((Tp l ^ 2 : ℕ) : ℝ) + 1) / 2) *
      (8 * (4 / 27) * (1 / ((Tp l ^ 2 : ℕ) : ℝ)) ^ 2 / (1 - 1 / ((Tp l ^ 2 : ℕ) : ℝ)) ^ 2) ≤ 1)
    (hg : 8 * (4 / 27) * (1 / ((Tp l ^ 2 : ℕ) : ℝ)) ^ 2 / (1 - 1 / ((Tp l ^ 2 : ℕ) : ℝ)) ^ 2 < 1)
    (hA : 4 * Pb (k₀ + 1) ((Tp l ^ 2 : ℕ) : ℝ) * (2 * (p : ℝ) ^ 2 * ((Tp l ^ 2 : ℕ) : ℝ)) *
      Rb k₀ ((Tp l ^ 2 : ℕ) : ℝ) < 1)
    (hJ : 2 * Pb k₀ ((Tp l ^ 2 : ℕ) : ℝ) * (2 * (p : ℝ) ^ 2 * ((Tp l ^ 2 : ℕ) : ℝ)) <
      ((p * Tp l * Sp (J + 1) : ℕ) : ℝ))
    (hchk : rangeOK p n c' l J ms = true) : False := by
  have hq := q_le_of_gap p n c' d' Z' l j hn hsol k₀ hk₀
    (fun k hk => step_of_ratio _ _ hM (by positivity) k₀ hr hA k hk)
    (fun ε hε => Rb_lim_of _ hM hg k₀ ε hε)
  have hlt : p * Tp l * Sp j < p * Tp l * Sp (J + 1) := by exact_mod_cast hq.trans_lt hJ
  have hjJ : j < J + 1 := Sp_strictMono.lt_iff_lt.mp (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨_, hlj, _, _, h3, _, h5⟩ := hsol
  have hd : 2 * n * d' = Uy j * Uy (j + 1) := by have := Sp_sq j; linarith
  exact rangeOK_spec p n c' l J j d' Z' ms hn0 hchk hlj (by omega) hd h5

set_option maxRecDepth 100000 in
/-- `l = 1`. -/
theorem small_1 (p n c' d' Z' j : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hsol : PellSolution p n c' d' Z' 1 j) : False := by
  have hsol' := hsol
  obtain ⟨_, _, h1, _, _, _, _⟩ := hsol
  have hT : Tp 1 = 7 := by decide +kernel
  have hS : Sp 1 = 5 := by decide +kernel
  have hSJ : Sp 106 = 1201367788940883386608106326277517887229955760074430326257614092462940564167109645 := by decide +kernel
  rw [hS] at h1
  have hnc : n * c' = 3 := by nlinarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have hdvd : n ∣ 3 := ⟨c', hnc.symm⟩
  have hnA : n ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hpB : p < 6 := by nlinarith
  have hpn : (p ^ 2 - 1) / 8 = n := by rw [← hn]; omega
  have key : ∀ p < 6, (p % 8 = 3 ∨ p % 8 = 5) → (p ^ 2 - 1) / 8 ∣ 3 → p = 3 ∨ p = 5 := by
    decide +kernel
  rcases key p hpB hp8 (hpn ▸ hdvd) with rfl | rfl
  · have hn' : n = 1 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 3 := by omega
    subst hc'
    exact tuple_case 3 1 3 d' Z' 1 j 26 105 [179, 593, 89] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 3 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 1 := by omega
    subst hc'
    exact tuple_case 5 3 1 d' Z' 1 j 26 105 [59, 439, 97] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
set_option maxRecDepth 100000 in
/-- `l = 2`. -/
theorem small_2 (p n c' d' Z' j : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hsol : PellSolution p n c' d' Z' 2 j) : False := by
  have hsol' := hsol
  obtain ⟨_, _, h1, _, _, _, _⟩ := hsol
  have hT : Tp 2 = 41 := by decide +kernel
  have hS : Sp 2 = 29 := by decide +kernel
  have hSJ : Sp 47 = 816855266853924917324142465625655521 := by decide +kernel
  rw [hS] at h1
  have hnc : n * c' = 105 := by nlinarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have hdvd : n ∣ 105 := ⟨c', hnc.symm⟩
  have hnA : n ≤ 105 := Nat.le_of_dvd (by norm_num) hdvd
  have hpB : p < 30 := by nlinarith
  have hpn : (p ^ 2 - 1) / 8 = n := by rw [← hn]; omega
  have key : ∀ p < 30, (p % 8 = 3 ∨ p % 8 = 5) → (p ^ 2 - 1) / 8 ∣ 105 → p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 29 := by
    decide +kernel
  rcases key p hpB hp8 (hpn ▸ hdvd) with rfl | rfl | rfl | rfl | rfl
  · have hn' : n = 1 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 105 := by omega
    subst hc'
    exact tuple_case 3 1 105 d' Z' 2 j 7 46 [179, 599, 11] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 3 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 35 := by omega
    subst hc'
    exact tuple_case 5 3 35 d' Z' 2 j 7 46 [577, 37, 19] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 15 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 7 := by omega
    subst hc'
    exact tuple_case 11 15 7 d' Z' 2 j 7 46 [59, 191] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 21 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 5 := by omega
    subst hc'
    exact tuple_case 13 21 5 d' Z' 2 j 7 46 [97, 761] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 105 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 1 := by omega
    subst hc'
    exact tuple_case 29 105 1 d' Z' 2 j 7 46 [241, 887] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
set_option maxRecDepth 100000 in
/-- `l = 3`. -/
theorem small_3 (p n c' d' Z' j : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hsol : PellSolution p n c' d' Z' 3 j) : False := by
  have hsol' := hsol
  obtain ⟨_, _, h1, _, _, _, _⟩ := hsol
  have hT : Tp 3 = 239 := by decide +kernel
  have hS : Sp 3 = 169 := by decide +kernel
  have hSJ : Sp 46 = 140150206800346058651802181530039845 := by decide +kernel
  rw [hS] at h1
  have hnc : n * c' = 3570 := by nlinarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have hdvd : n ∣ 3570 := ⟨c', hnc.symm⟩
  have hnA : n ≤ 3570 := Nat.le_of_dvd (by norm_num) hdvd
  have hpB : p < 170 := by nlinarith
  have hpn : (p ^ 2 - 1) / 8 = n := by rw [← hn]; omega
  have key : ∀ p < 170, (p % 8 = 3 ∨ p % 8 = 5) → (p ^ 2 - 1) / 8 ∣ 3570 → p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 29 ∨ p = 69 := by
    decide +kernel
  rcases key p hpB hp8 (hpn ▸ hdvd) with rfl | rfl | rfl | rfl | rfl | rfl
  · have hn' : n = 1 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 3570 := by omega
    subst hc'
    exact tuple_case 3 1 3570 d' Z' 3 j 5 45 [457, 229, 11] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 3 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 1190 := by omega
    subst hc'
    exact tuple_case 5 3 1190 d' Z' 3 j 5 45 [113, 349, 19] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 15 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 238 := by omega
    subst hc'
    exact tuple_case 11 15 238 d' Z' 3 j 5 45 [251, 1181] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 21 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 170 := by omega
    subst hc'
    exact tuple_case 13 21 170 d' Z' 3 j 5 45 [337, 613] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 105 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 34 := by omega
    subst hc'
    exact tuple_case 29 105 34 d' Z' 3 j 5 45 [389, 151] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · exact absurd hp (by norm_num)
set_option maxRecDepth 100000 in
/-- `l = 4`. -/
theorem small_4 (p n c' d' Z' j : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hsol : PellSolution p n c' d' Z' 4 j) : False := by
  have hsol' := hsol
  obtain ⟨_, _, h1, _, _, _, _⟩ := hsol
  have hT : Tp 4 = 1393 := by decide +kernel
  have hS : Sp 4 = 985 := by decide +kernel
  have hSJ : Sp 46 = 140150206800346058651802181530039845 := by decide +kernel
  rw [hS] at h1
  have hnc : n * c' = 121278 := by nlinarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have hdvd : n ∣ 121278 := ⟨c', hnc.symm⟩
  have hnA : n ≤ 121278 := Nat.le_of_dvd (by norm_num) hdvd
  have hpB : p < 986 := by nlinarith
  have hpn : (p ^ 2 - 1) / 8 = n := by rw [← hn]; omega
  have key : ∀ p < 986, (p % 8 = 3 ∨ p % 8 = 5) → (p ^ 2 - 1) / 8 ∣ 121278 → p = 3 ∨ p = 5 := by
    decide +kernel
  rcases key p hpB hp8 (hpn ▸ hdvd) with rfl | rfl
  · have hn' : n = 1 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 121278 := by omega
    subst hc'
    exact tuple_case 3 1 121278 d' Z' 4 j 4 45 [389, 541] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)
  · have hn' : n = 3 := by norm_num at hn; omega
    subst hn'
    have hc' : c' = 40426 := by omega
    subst hc'
    exact tuple_case 5 3 40426 d' Z' 4 j 4 45 [293, 919, 7] hn hsol' (by norm_num) (by norm_num)
      (by rw [hT]; norm_num) (by rw [hT]; norm_num) (by rw [hT]; norm_num)
      (by rw [hT]; norm_num [Pb, Rb]) (by rw [hT, hSJ]; norm_num [Pb])
      (by decide +kernel)

/-- **No solution with `l ≤ 4`.** -/
theorem no_small (p n c' d' Z' l j : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (hn : 8 * n + 1 = p ^ 2) (hsol : PellSolution p n c' d' Z' l j) (hl : l ≤ 4) : False := by
  have h1 : 1 ≤ l := hsol.1
  interval_cases l
  · exact small_1 p n c' d' Z' j hp hp8 hn hsol
  · exact small_2 p n c' d' Z' j hp hp8 hn hsol
  · exact small_3 p n c' d' Z' j hp hp8 hn hsol
  · exact small_4 p n c' d' Z' j hp hp8 hn hsol

end

end TriangularDnQuadruples
