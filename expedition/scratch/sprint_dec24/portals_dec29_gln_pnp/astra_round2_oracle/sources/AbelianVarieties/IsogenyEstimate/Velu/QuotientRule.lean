import Mathlib
import AbelianVarieties.IsogenyEstimate.Velu.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.RatFuncLeadingTerm

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def LeadAt (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem top_mul {p q : K[X]} {a b : ℕ} {α β : K} (hp : LeadAt p a α) (hq : LeadAt q b β) :
    LeadAt (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem top_add {p q : K[X]} {d : ℕ} {α β : K} (hp : LeadAt p d α) (hq : LeadAt q d β) :
    LeadAt (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem top_sub {p q : K[X]} {d : ℕ} {α β : K} (hp : LeadAt p d α) (hq : LeadAt q d β) :
    LeadAt (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem top_low {p : K[X]} {d : ℕ} (h : p.natDegree < d) : LeadAt p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem top_raise {p : K[X]} {d : ℕ} {α : K} (h : LeadAt p d α) : LeadAt p (d + 1) 0 :=
  top_low (Nat.lt_succ_of_le h.1)

theorem top_congr {p : K[X]} {d d' : ℕ} {α α' : K} (h : LeadAt p d α) (hd : d = d') (ha : α = α') :
    LeadAt p d' α' := hd ▸ ha ▸ h

theorem top_C (a : K) : LeadAt (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem top_X : LeadAt (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem top_monic {p : K[X]} (h : p.Monic) : LeadAt p p.natDegree 1 := ⟨le_rfl, h⟩

theorem top_zero {d : ℕ} {α : K} (h : LeadAt (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem top_deriv_mul {p q : K[X]} {a b D : ℕ} {α β : K} (hp : LeadAt p a α) (hq : LeadAt q b β)
    (hD : D + 1 = a + b) : LeadAt (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : LeadAt (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact top_congr (top_mul hd hq) (by omega) (by ring)

theorem top_wd {p q : K[X]} {a b D : ℕ} {α β : K} (hp : LeadAt p a α) (hq : LeadAt q b β)
    (hD : D + 1 = a + b) :
    LeadAt (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := top_deriv_mul hp hq hD
  have h2 := top_deriv_mul hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact top_congr (top_sub h1 h2) rfl (by ring)

theorem ratFuncDeriv_div (p q : K[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with hzdef
  have hv : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero hv
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [hzdef, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have key' := congrArg derivative key
  simp only [derivative_mul] at key'
  unfold ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * key' - (derivative z.denom * q + derivative q * z.denom) * key

theorem ratFuncDeriv_sub (z w : RatFunc K) : ratFuncDeriv (z - w) = ratFuncDeriv z - ratFuncDeriv w := by
  obtain ⟨u, v, hv, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', hv2, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero hv
  have h2 := RatFunc.algebraMap_ne_zero hv2
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, ratFuncDeriv_div _ _ (mul_ne_zero hv hv2), ratFuncDeriv_div _ _ hv, ratFuncDeriv_div _ _ hv2]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem sum_proper {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, hUB, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, hv, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, hv.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hv0 : v.degree ≠ ⊥ := degree_ne_bot.2 hv.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right hv0 hUB
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero hv.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem monic_eq_of_wd {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have hdeg : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := top_wd (top_monic hP) (top_monic hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := top_zero t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra hne
  have hW : P - Q ≠ 0 := sub_ne_zero.2 hne
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, hdeg])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← hdeg]; exact natDegree_lt_natDegree hW hlt
  have tW : LeadAt (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := top_wd tW (top_monic hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := top_zero t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section Curve

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

theorem cstar_finite (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (Cstar l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (Leg l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem term_proper (a b c : Om) : ∃ u v : Om[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap Om (RatFunc Om) a / (RatFunc.X - algebraMap Om (RatFunc Om) b) +
      2 * algebraMap Om (RatFunc Om) c / (RatFunc.X - algebraMap Om (RatFunc Om) b) ^ 2 =
    algebraMap Om[X] (RatFunc Om) u / algebraMap Om[X] (RatFunc Om) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have hne : (RatFunc.X - algebraMap Om (RatFunc Om) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem veluX_eq_div_monic (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    ∃ U B : Om[X], B.Monic ∧ U.degree < B.degree ∧
      VeluX₂ l C = algebraMap Om[X] (RatFunc Om) (X * B + U) / algebraMap Om[X] (RatFunc Om) B := by
  obtain ⟨U, B, hB, hUB, hs⟩ := sum_proper (cstar_finite l C).toFinset
    (fun T => algebraMap Om (RatFunc Om) ((derivative (f l)).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) +
      2 * algebraMap Om (RatFunc Om) ((f l).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2) (fun T _ => term_proper _ _ _)
  refine ⟨U, B, hB, hUB, ?_⟩
  rw [VeluX₂, finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem dn_monic (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] : (KernelXPolynomial l C).Monic := by
  rw [KernelXPolynomial, finprod_mem_eq_finite_toFinset_prod _ (cstar_finite l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem dn_eval (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (t : Om) :
    (KernelXPolynomial l C).eval t = 0 ↔ ∃ T ∈ Cstar l C, t = xc T := by
  rw [KernelXPolynomial, finprod_mem_eq_finite_toFinset_prod _ (cstar_finite l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem f_top (l : Om) : LeadAt (f l) 3 1 := by
  have h1 : LeadAt (X - 1 : Om[X]) 1 1 :=
    top_congr (top_sub top_X (top_low (p := (1 : Om[X])) (by simp))) rfl (by ring)
  have h2 : LeadAt (X - C l) 1 1 := top_congr (top_sub top_X (top_low (by simp))) rfl (by ring)
  exact top_congr (top_mul (top_mul top_X h1) h2) rfl (by ring)

theorem f_squarefree {l : Om} (hl0 : l ≠ 0) (hl1 : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : Om) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hl0)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hl1)).isUnit)

theorem ord_ne_zero (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (ord l C : Om) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end Curve

theorem key5 [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hAu : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, hπA⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA0
  obtain ⟨k, u, hu, hAk⟩ := WfDvdMonoid.max_power_factor hA0 hπ
  have hπB : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' hπA hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at hAk; exact hu (hAk ▸ hπA)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [hAk, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hπw : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have hπ0 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have hd0 : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at hπ0; exact lt_irrefl 0 hπ0
          have := natDegree_le_of_dvd h1 hd0
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact hπB h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * hAk
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have hcop2 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 hπw).pow
  have hf2 : π ^ 2 ∣ f := hcop2.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem v5_of (hV2a : V2a) : V5 := by
  intro Om _ _ _ l hl0 hl1 C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [D2, VariableQ, VariableR, vel] at hD
    linear_combination hD
  have hn := ord_ne_zero l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : Om, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : Om, e = (ord l C : Om) * r - a2 l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : Om, e2 = -(a2 l / 3) - 2 * (ord l C : Om) * r := ⟨_, rfl⟩
  have hQd : 9 * (ord l C : Om) ^ 2 * Q l C = a2 l ^ 2 - 3 * (l - 5 * t1 l C) := by
    unfold Q; field_simp
  have hRd : 2 * (ord l C : Om) ^ 3 * R l C =
      2 * a2 l ^ 3 / 27 - a2 l * (l - 5 * t1 l C) / 3 + (-4 * a2 l * t1 l C - 7 * t2 l C) := by
    unfold R; field_simp
  have c1 : l - 5 * t1 l C = e ^ 2 + 2 * e * e2 := by
    rw [he, he2]; linear_combination (1 / 3 : Om) * hQd - 3 * (ord l C : Om) ^ 2 * hQ
  have c0 : -4 * a2 l * t1 l C - 7 * t2 l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, he2] at this ⊢
    linear_combination -hRd + 2 * (ord l C : Om) ^ 3 * hR + (a2 l / 3) * this
  have c2 : a2 l = -(2 * e + e2) := by rw [he, he2]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, hUB, hX⟩ := veluX_eq_div_monic l C
  have h2 := hV2a Om l hl0 hl1 C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have hdegA : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have hlow : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree hUB.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt hlow, hXB]
  have hA0 : A ≠ 0 := by intro h0; rw [h0] at hdegA; simp at hdegA
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨B1, hB1⟩ := gcd_dvd_right A B
  have hcop0 := isCoprime_div_gcd_div_gcd (p := A) hB0
  have hG0 : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 hcop0 hG0
  have hcop : IsCoprime A1 B1 := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ hG0, mul_div_cancel_left₀ _ hG0] at hcop0
    exact hcop0
  have hA10 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact hA0 hA1
  have hB10 : B1 ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have hdeg1 : A1.natDegree = B1.natDegree + 1 := by
    rw [hA1, natDegree_mul hG0 hA10] at hdegA
    rw [hB1, natDegree_mul hG0 hB10] at hdegA
    omega
  have hXr : VeluX₂ l C = algebraMap Om[X] (RatFunc Om) (A1 + Polynomial.C e * B1) /
      algebraMap Om[X] (RatFunc Om) B1 := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * B1) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hG0)]
  rw [hXr, ratFuncDeriv_div _ _ hB10] at h2
  have hB1' := RatFunc.algebraMap_ne_zero hB10
  refine key5 (e - e2) (f_squarefree hl0 hl1) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective Om
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem top_sq {p : K[X]} {a : ℕ} {α : K} (h : LeadAt p a α) : LeadAt (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact top_mul h h

theorem wd_identity (f N B N' B' : K[X]) (a c1 c0 : K)
    (E1 : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * E1 - B ^ 4 * E2

section V4

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

theorem v2_poly (hV2a : V2a) (l : Om) (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] {U B : Om[X]} (hB : B.Monic)
    (hX : VeluX₂ l C = algebraMap Om[X] (RatFunc Om) (X * B + U) / algebraMap Om[X] (RatFunc Om) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (a2 l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * t1 l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * a2 l * t1 l C - 7 * t2 l C) * B ^ 3) * B := by
  have h := hV2a Om l hl0 hl1 C
  rw [hX, ratFuncDeriv_div _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective Om
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem le_of_dn {l : Om} (C C' : AddSubgroup (Leg l).toAffine.Point) [Finite C] [Finite C']
    (h : KernelXPolynomial l C = KernelXPolynomial l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨hT'm, hT'0⟩, hx⟩ := (dn_eval l C' (xc T)).1
    (by rw [← h]; exact (dn_eval l C (xc T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) hT'0
    | some x' y' hxy' =>
      simp only [xc] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact hT'm
      · subst hy
        have := C'.neg_mem hT'm
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem v4_of (hV1a : V1a) (hV2a : V2a) (hV3a : V3a) : V4 := by
  intro Om _ _ _ l hl0 hl1 C C' _ _ hn hv
  have hP : P l C = P l C' := by simpa [vel] using congrFun hv 2
  have hQ : Q l C = Q l C' := by simpa [vel] using congrFun hv 3
  have hR : R l C = R l C' := by simpa [vel] using congrFun hv 4
  have hn0 := ord_ne_zero l C
  have hn0' := ord_ne_zero l C'
  have ht1 : t1 l C = t1 l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hn0'))).1 hQ
    linear_combination this / 15
  have ht2 : t2 l C = t2 l C' := by
    unfold R at hR; rw [hn, ht1] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hn0'))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, hUB, hX⟩ := veluX_eq_div_monic l C
  obtain ⟨U', B', hB', hUB', hX'⟩ := veluX_eq_div_monic l C'
  have E1 := v2_poly hV2a l hl0 hl1 C hB hX
  have E2 := v2_poly hV2a l hl0 hl1 C' hB' hX'
  rw [← ht1, ← ht2] at E2
  have hid := wd_identity _ _ _ _ _ _ _ _ E1 E2
  have hXX : VeluX₂ l C = VeluX₂ l C' := by
    by_contra hne
    set W := (X * B + U) * B' - (X * B' + U') * B with hWdef
    have hW0 : W ≠ 0 := by
      intro h0; apply hne
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have hBB : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← hBB]
      refine natDegree_lt_natDegree hW0 ?_
      have hW : W = U * B' - U' * B := by rw [hWdef]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hB0' : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0' hUB
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 hUB'
    have hN : LeadAt (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree hUB.le
      exact top_congr (top_add (top_mul top_X (top_monic hB)) (top_low (by omega))) (by omega)
        (by ring)
    have hN' : LeadAt (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree hUB'.le
      exact top_congr (top_add (top_mul top_X (top_monic hB')) (top_low (by omega))) (by omega)
        (by ring)
    have hAd := top_wd hN (top_monic hB) (D := B.natDegree + B.natDegree) (by omega)
    have hAd' := top_wd hN' (top_monic hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := top_add (top_mul hAd (top_sq (top_monic hB')))
      (top_congr (top_mul hAd' (top_sq (top_monic hB))) (add_comm _ _) rfl)
    have hPP := top_mul (top_monic hB) (top_monic hB')
    have hWt : LeadAt W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have hWd := top_wd hWt hPP (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := top_mul (top_mul (f_top l) hWd) hS
    have hS1 := top_mul (top_sq hN) (top_sq (top_monic hB'))
    have hS2 := top_mul (top_mul hN hN') hPP
    have hS3 := top_mul (top_sq hN') (top_sq (top_monic hB))
    have hS4 := top_raise (top_mul (top_mul (top_C (a2 l))
      (top_add (top_mul hN (top_monic hB')) (top_congr (top_mul hN' (top_monic hB)) (by omega) rfl)))
      hPP)
    have hS5 := top_raise (top_raise (top_mul (top_C (l - 5 * t1 l C)) (top_sq hPP)))
    have hSig := top_add (top_add (top_add (top_add hS1 (top_congr hS2 (by omega) rfl))
      (top_congr hS3 (by omega) rfl)) (top_congr hS4 (by omega) rfl)) (top_congr hS5 (by omega) rfl)
    have hRt := top_mul (top_mul hWt hSig) hPP
    rw [← hid] at hRt
    have hc := hRt.2.symm.trans (top_congr hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hW0
    have hcast : ((2 * W.natDegree : ℕ) : Om) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : Om) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (Lam l C - Lam l C') = 0 := by
    have h1 := hV1a Om l C
    have h2 := hV1a Om l C'
    have hXh : VeluXNormalised l C = VeluXNormalised l C' := by unfold VeluXNormalised; rw [hXX, hn]
    rw [hXh, h2, hp] at h1
    unfold M at h1 ⊢
    rw [ratFuncDeriv_sub]
    linear_combination h1
  have hL := (hV3a Om l hl0 hl1 (Lam l C - Lam l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((ord l C' : ℕ) : RatFunc Om) ≠ 0 := by
    rw [← map_natCast (algebraMap Om (RatFunc Om))]
    exact (_root_.map_ne_zero _).2 hn0'
  have hD0 := RatFunc.algebraMap_ne_zero (dn_monic l C).ne_zero
  have hD0' := RatFunc.algebraMap_ne_zero (dn_monic l C').ne_zero
  unfold Lam at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR hD0')] at hL
  have hwd : derivative (KernelXPolynomial l C) * KernelXPolynomial l C' = KernelXPolynomial l C * derivative (KernelXPolynomial l C') := by
    apply RatFunc.algebraMap_injective Om
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have hDD := monic_eq_of_wd (dn_monic l C) (dn_monic l C') hwd
  exact le_antisymm (le_of_dn C C' hDD) (le_of_dn C' C hDD.symm)

end V4

theorem v5good_of (hV2a : V2a) : V5good := by
  intro Om _ _ _ l hl0 hl1 C _
  refine ⟨?_, v5_of hV2a Om l hl0 hl1 C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  simp [r0, VariableL, VariableA, vel, a]
  field_simp
  ring

end

end IsogenyEstimate.V.RatFuncLeadingTerm
