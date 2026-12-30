import AbcConjecture.NumberFields.CurveHeightBound.RepresentativeStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

private theorem exists_eq_C_mul_add_coeff_mod {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem eq_of_dvd_sub_of_degree_lt' {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem rep_weights (h0 : WeightLaws) : RepWeights := by
  unfold RepWeights
  intro K _ _ p _ _ a N G b c Δ hA hp q qs qt R R' hrep hsm
  unfold WeightLaws at h0
  obtain ⟨hmul, hadd, hmono, hdt, hder, hmod, hCmul, hmon⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨wR, wR'⟩ := hsm
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have hG1 : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have hEq : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by rw [natDegree_pow, hA.dΔ]
  have hEne : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.a1; have := hA.N2
    have : 0 < p * (a * N * (N - 1)) :=
      Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    omega
  have hh0 : Δ ^ p ≠ 0 := fun h => hEne (by rw [h, natDegree_zero])
  rw [← hEq] at wR wR'
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have hpaN : (0 : ℤ) ≤ p * a * N := by positivity
  have haN1 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have W1 : HasWeightedDegreeLE a 0 (1 : K[X][X]) := by simpa using hmon 0 0
  have Wpow : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), HasWeightedDegreeLE a n x → HasWeightedDegreeLE a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using W1
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have Wg : HasWeightedDegreeLE a (a * N - a) (derivative G) := hder _ _ hA.wG
  have WGt : HasWeightedDegreeLE a (a * N - 1) (dt G) := hdt _ _ hA.wG
  have wOf : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → HasWeightedDegreeLE a n Y →
      HasWeightedDegreeLE a (n - (Δ ^ p).natDegree) x := fun n x Y hxY hY =>
    (hCmul (n - (Δ ^ p).natDegree) (Δ ^ p) x hh0).1 (by rw [sub_add_cancel, hxY]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := exists_eq_C_mul_add_coeff_mod ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have Wρ : HasWeightedDegreeLE a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ hEne
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG hG1
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have hmk : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have eu := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, hmk] at e1 e2 eu
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul hh0]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt' ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hmk]
    linear_combination e1 + AdjoinRoot.mk G c * eu
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt' ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hmk]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * eu
  have ht : C (Δ ^ p) * ((qt - dt G ^ p * m) %ₘ G) = (R' + dt G ^ p * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt' ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hmk]
    linear_combination e2 + AdjoinRoot.mk G (dt G) ^ p * eu
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (qt - dt G ^ p * m) %ₘ G, And.intro ?_ ?_, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmk]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmk]
    linear_combination e2 - AdjoinRoot.mk G (dt G) ^ p * AdjoinRoot.mk G m * hD
  · have wR0 : HasWeightedDegreeLE a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) wR
    have W := wOf _ _ _ hq (hmod N _ G _ hG hA.deg hA.wG (hadd _ _ _ wR0 (hmul _ _ _ _ hA.wc Wρ)).1).1
    refine hmono _ _ _ ?_ W
    unfold WeightDegree; push_cast; nlinarith
  · have W := wOf _ _ _ hs (hmod N _ G _ hG hA.deg hA.wG (hmul _ _ _ _ (Wpow p _ _ Wg) Wρ)).1
    refine hmono _ _ _ ?_ W
    unfold WeightDegree; push_cast; nlinarith
  · have wR0 : HasWeightedDegreeLE a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) wR'
    have W := wOf _ _ _ ht
      (hmod N _ G _ hG hA.deg hA.wG (hadd _ _ _ wR0 (hmul _ _ _ _ (Wpow p _ _ WGt) Wρ)).1).1
    refine hmono _ _ _ ?_ W
    unfold WeightDegree; push_cast; nlinarith

end AbcNumberFields.D
