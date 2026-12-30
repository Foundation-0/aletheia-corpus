import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.RiccatiLemmas
import AbelianVarieties.IsogenyEstimate.Multiplicity.DeterminantFromRiccati

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.NoRiccatiSolution

open Polynomial

noncomputable section

section Coeff

variable {kap : Type} [Field kap]

theorem coeff_X2_deriv (G : (kap[X])[X]) (i : ℕ) :
    ((X : (kap[X])[X]) ^ 2 * derivative G).coeff i = ((i : kap[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem coeff_Lop (G : (kap[X])[X]) (i : ℕ) :
    (Lop G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : kap[X]) + 1)) - ((i : kap[X]) - 1) * (X * G).coeff i := by
  rw [Lop, coeff_sub, coeff_C_mul, coeff_coefficientwiseDerivative, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    coeff_X2_deriv]
  ring

theorem coeff_C_sub_C_mul_X_mul (G : (kap[X])[X]) (b c : kap[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section Ev

variable {kap K : Type} [Field kap] [Field K] [Algebra kap K]

theorem L_id (l r : K) (G : (kap[X])[X]) (hG : G ≠ 0) (hev : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (hmin : ∀ H : (kap[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : kap[X], C c ∣ G → IsUnit c) (hL : ev l r (Lop G) = 0) :
    ∃ b : kap[X], Lop G = (C b - C (G.natDegree : kap[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := Lop G + C (m : kap[X]) * X * G with hH
  have hHc : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, coeff_Lop, show C (m : kap[X]) * X * G = C (m : kap[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have hHd : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr hHc
  have hevH : ev l r H = 0 := by
    rw [hH, ev_add, ev_mul, ev_mul, hL, hev]; simp
  set H' := C g * H - C (H.coeff m) * G with hH'
  have hevH' : ev l r H' = 0 := by
    rw [hH', ev_sub, ev_mul, ev_mul, hevH, hev]; simp
  have hH'c : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [hH', coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases him : i = m
    · subst him
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [hHc i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have hH'0 : H' = 0 := hmin H' hevH' (by
    have := natDegree_le_iff_coeff_eq_zero.mpr hH'c
    omega)
  have hdiv : C g ∣ C (H.coeff m) * G := ⟨H, by rw [hH', sub_eq_zero] at hH'0; rw [hH'0]⟩
  obtain ⟨b, hb⟩ := gauss G hprim g hg0 (H.coeff m) hdiv
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [hH', sub_eq_zero] at hH'0; rw [hH'0, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end Ev

section Pure

variable {kap : Type} [Field kap]

theorem c1 (p : kap[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : kap) * p.coeff n - ((n : kap) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : kap[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem c1zero (p : kap[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem c2 (q : kap[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem c2zero (q : kap[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (kap[X])[X]) (b : kap[X])

theorem E_eq (hLb : Lop G = (C b - C (G.natDegree : kap[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : kap) + 1) * G.coeff (i + 1))
      - C ((i : kap) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : kap) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) hLb
  simp only [coeff_Lop, coeff_C_sub_C_mul_X_mul] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem b_root (hprim : ∀ c : kap[X], C c ∣ G → IsUnit c)
    (hLb : Lop G = (C b - C (G.natDegree : kap[X]) * X) * G) (c : kap) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (hall i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, hjmin⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact hjmin j' (by omega)
  have h := congrArg (eval c) (E_eq G b hLb j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : kap) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : kap) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section Pure2

variable {kap : Type} [Field kap] (G : (kap[X])[X])

theorem exists_top (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, hk0⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, hk0.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem coeff_coeff_X_mul_eq_zero (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem b_zero (b : kap[X]) (hLb : Lop G = (C b - C (G.natDegree : kap[X]) * X) * G) (hG : G ≠ 0)
    (hb0 : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at hb0 hb1 hb
    simp at hb0 hb1
    rw [hb0, add_zero] at hb1
    apply hb; rw [hb0, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, hk0⟩ := exists_top G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (E_eq G b hLb i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases hd0 : d = 0
    · rw [eq_C_of_natDegree_eq_zero hd0]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : kap[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have e3 := natDegree_mul_le (p := (2 * X * (X - 1) : kap[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : kap) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : kap[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : kap) + 1) (G.coeff (i₀ + 1))
      have e3 := natDegree_mul_le (p := (X ^ 2 - X : kap[X])) (q := C ((i₀ : kap) + 1) * G.coeff (i₀ + 1))
      have e4 := hk (i₀ + 1) hz
      omega
  have t3 := coeff_coeff_X_mul_eq_zero G k hk i₀ (b.natDegree + d) (by omega)
  have t4 : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, t3, t4] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end Pure2

section Top

variable {kap : Type} [Field kap] [CharZero kap] (G : (kap[X])[X])

theorem top_false (hLb : Lop G = (C 0 - C (G.natDegree : kap[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, hk0⟩ := exists_top G hG
  set m := G.natDegree with hm
  have F1 : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have hmk : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have E0 : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : kap) + 1) * G.coeff (i + 1))
      - C ((i : kap) - 1) * (X * G).coeff i + C (m : kap) * (X * G).coeff i = 0 := by
    intro i; linear_combination E_eq G 0 hLb i
  set a : ℕ → kap := fun i => (G.coeff i).coeff (k - i) with ha
  have norms_le_uniformBound : ∀ j, k < j → a j = 0 := fun j hj => F1 j (k - j) (by omega)
  have hXC : ∀ (c : kap) (p : kap[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have hXa : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (norms_le_uniformBound i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have R0 : 2 * (k : kap) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (E0 0)
    simp only [coeff_add, coeff_sub, coeff_zero, c1, c2, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := hXa 1
    rw [F1 0 (k + 1) (by omega), F1 (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have Rs : ∀ j, 2 * ((k : kap) - j - 1) * a (j + 1) - ((j : kap) + 2) * a (j + 2)
      + ((m : kap) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [norms_le_uniformBound j hjk, norms_le_uniformBound (j + 1) (by omega), norms_le_uniformBound (j + 2) (by omega)]; ring
    by_cases hjk' : j = k
    · subst hjk'
      have h := congrArg (fun p => p.coeff 0) (E0 (j + 1))
      simp only [coeff_add, coeff_sub, c1zero, c2zero, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [norms_le_uniformBound (j + 1) (by omega), norms_le_uniformBound (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (E0 (j + 1))
    simp only [coeff_add, coeff_sub, c1, c2, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact hXa (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have e3 : (G.coeff (j + 1)).coeff (n + 1) = 0 := F1 _ _ (by omega)
    have e4 : (G.coeff (j + 1 + 1)).coeff n = 0 := F1 _ _ (by omega)
    have e5 : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, e3, e4, e5] at h
    have hn' : (n : kap) = (k : kap) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : kap[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with hAdef
  have hAc : ∀ j, A.coeff j = a j := by
    intro j
    simp only [hAdef, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [norms_le_uniformBound j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : kap)) + C (m : kap) * X) * A := by
    have e : (X + C (1 : kap)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, hAc]
      linear_combination -R0
    · simp [coeff_X_pow_mul', coeff_derivative, hAc, coeff_X_mul]
      linear_combination -(Rs 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, hAc, coeff_X_mul]
      have := Rs (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have hA0 : A ≠ 0 := by
    intro h0
    have := hAc i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine no_poly A hA0 (2 * (k : kap)) (m : kap) hA ?_
  have e : (2 * (k : kap) - m) = ((2 * k - m : ℕ) : kap) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem noRiccati : RiccatiHasNoSolution := by
  intro kap K _ _ _ _ s dd l hS r hric
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := transcendental_of_derivation_ne_zero₂ dd l hdl
  have hinj : Function.Injective (aeval l : kap[X] →ₐ[kap] K) := transcendental_iff_injective.mp hl
  obtain ⟨G0, hG0, hev0⟩ := exists_rel l r hl (isAlgebraic_over_l s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (kap[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, G0, hG0, hev0, rfl⟩
  have hex2 : ∃ d, ∃ G : (kap[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, hev, hm⟩, hd⟩ := Nat.find_spec hex2
  have hmin : ∀ H : (kap[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra hH0
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, hH0, hH, rfl⟩
  have hprim : ∀ c : kap[X], C c ∣ G → IsUnit c := by
    rintro c ⟨G1, hG1⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hG1; exact hG hG1
    have hG10 : G1 ≠ 0 := by rintro rfl; simp at hG1; exact hG hG1
    have hev1 : ev l r G1 = 0 := by
      rw [hG1, ev_mul, ev_C] at hev
      exact (mul_eq_zero.mp hev).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have hdeg1 : G1.natDegree = Nat.find hex := by rw [← hm, hG1, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + G1.leadingCoeff.natDegree := by
      rw [hG1, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr hG10)]
    have h1 := Nat.find_min' hex2 ⟨G1, ⟨hG10, hev1, hdeg1⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have h00 : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h00, ev_C] at hev
    have : G.coeff 0 = 0 := hinj (by rw [hev, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero h00, this, map_zero])
  have hL := ev_Lop dd l r hdl hric G hev
  obtain ⟨b, hb⟩ := L_id l r G hG hev hm1 hmin hprim hL
  have hb0 := b_root G b hprim hb 0 (by ring)
  have hb1 := b_root G b hprim hb 1 (by ring)
  have hbz := b_zero G b hb hG hb0 hb1
  rw [hbz] at hb
  exact top_false G hb hG hm1

theorem m3_of_m2 (hM2 : M2) : M3 := m3_of hM2 noRiccati

end Main

end

end IsogenyEstimate.M.NoRiccatiSolution
