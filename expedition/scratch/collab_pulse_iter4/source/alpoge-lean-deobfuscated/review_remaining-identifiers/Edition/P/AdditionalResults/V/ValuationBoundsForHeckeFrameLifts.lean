/- Reading edition
Transfers Frobenius congruences from torsion values to j and constructs nearby frames
whose invariant differences have the same valuation as the corresponding j difference.
-/

module
public import P.AdditionalResults.F.FrickeAdditionAndHeckeIntegrality

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace LargeGaloisImages.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem valuation_le_one_of_mem3 {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem mem_maxIdeal_iff {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem valuation_nat_eq_one_of_inv_mem {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (valuation_le_one_of_mem3 (natCast_mem O n)) (by
    have := valuation_le_one_of_mem3 h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem valuation_two_three_p_eq_one (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨valuation_nat_eq_one_of_inv_mem (n := 2) (by simp) (inverses_mem_of_six_level_inv_mem h).1, valuation_nat_eq_one_of_inv_mem (n := 3) (by simp) (inverses_mem_of_six_level_inv_mem h).2.1,
    valuation_nat_eq_one_of_inv_mem (Fact.out : p.Prime).ne_zero (inverses_mem_of_six_level_inv_mem h).2.2⟩
theorem c6_mem_of_c4_mem {P : SixthRootPoint} (c : P.c₄ ∈ O) : P.c₆ ∈ O := mem_of_pow_mem3 (n := 2) (by simp) (by
  rw [← j_sub_1728_eq_c6_sq, j_eq_c4_cube]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem torsion_value_mem_of_j_mem (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : modularJ τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : frickeTorsionValue p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := exists_frame_over τ
  have c := mem_of_pow_mem3 (n := 3) (by simp) (j_eq_c4_cube P ▸ c)
  rw [scaledTorsionX_eq]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (c6_mem_of_c4_mem c)) (torsion_x_mem h c ha)
theorem valuation_twelve_mul (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, valuation_two_three_p_eq_one h, mul_one]

theorem j_frobenius_bound_of_torsion (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : SixthRootPoint} (hValC4_2 : O.valuation P.c₄ = 1)
    (hValC6 : O.valuation P.c₆ = 1) {τ : ℍ} (hj : modularJ τ ∈ O) {N : ModMatrix p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (frickeTorsionValue p (N *ᵥ a) τ - frickeTorsionValue p a P.τ ^ l) ≤ ε) :
    O.valuation (modularJ τ - modularJ P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (valuation_le_one_of_mem3 c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have hJMem9 : modularJ P.τ ∈ O := j_eq_c4_cube P ▸ pow_mem (mem_maxIdeal_iff hValC4_2.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, torsion_value_mem_of_j_mem h hj (nz ha)⟩ = f ⟨_, torsion_value_mem_of_j_mem h hJMem9 ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), XCoordinateRelation p (f ⟨_, hJMem9⟩) (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h1⟩)
      (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h2⟩) (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h3⟩) (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h4⟩) ∧ XCoordinateRelation p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h1⟩) (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h2⟩) (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h3⟩) (f ⟨_, torsion_value_mem_of_j_mem h hJMem9 h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨XCoordinateRelation.map f (Subtype.ext (torsionX_relation _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := torsionX_relation τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact XCoordinateRelation.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (j_eq_of_xCoordinate_relations r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := torsion_x_sub_not_mem_nonunits h (mem_maxIdeal_iff hValC4_2.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (valuation_le_one_of_mem3 (sub_mem (torsion_x_mem h (mem_maxIdeal_iff hValC4_2.le) (n 1 (by simp))) (torsion_x_mem h (mem_maxIdeal_iff hValC4_2.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, torsion_value_mem_of_j_mem h hJMem9 (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, torsion_value_mem_of_j_mem h hJMem9 (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, hJMem9⟩ * (⟨_, hJMem9⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (frickeTorsionValue p _ _ - frickeTorsionValue p _ _) * (modularJ _ * (modularJ _ - 1728))) = 1
    rw [j_sub_1728_eq_c6_sq, j_eq_c4_cube, scaledTorsionX_eq, scaledTorsionX_eq, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, valuation_two_three_p_eq_one h, hValC4_2, hValC6, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem exists_congruent_nth_root {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem exists_frame_of_cube_sq {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (hbNe24 : b ≠ 0) (ha : a ^ 3 = modularJ τ) (hb : b ^ 2 = modularJ τ - 1728) :
    ∃ Q : SixthRootPoint, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := exists_frame_over τ
  rw [j_sub_1728_eq_c6_sq] at hb
  rw [j_eq_c4_cube] at ha
  have u := frame_u_ne_zero P
  have hC4Eq : latticeC4 P.τ = P.c₄ * P.u ^ 2 := by simp only [SixthRootPoint.c₄]; field_simp
  have hC6Eq : latticeC6 P.τ = P.c₆ * P.u ^ 3 := by simp only [SixthRootPoint.c₆]; field_simp
  have hC4Ne : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have hC6Ne : P.c₆ ≠ 0 := fun z => hbNe24 (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.u_pow_six]; field_simp; grind
  · rw [SixthRootPoint.c₄, hC4Eq]; field_simp; grind
  · rw [SixthRootPoint.c₆, hC6Eq]; field_simp; grind

theorem eventually_eq_of_pow {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem valuation_mul_sub_mul_lt_one3 {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem exists_frame_close_of_j_close (h : (6 * p : ℂ)⁻¹ ∈ O) {P : SixthRootPoint} (hValC4_2 : O.valuation P.c₄ = 1) (hValC6 : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (modularJ τ - modularJ P.τ) < 1) : ∃ Q : SixthRootPoint, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (modularJ τ - modularJ P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (modularJ τ - modularJ P.τ) := by
  obtain ⟨a, ha, hRootSpec⟩ := exists_congruent_nth_root (n := 3) (by simp) (j_eq_c4_cube P ▸ hj)
  obtain ⟨b, hb, nb⟩ := exists_congruent_nth_root (O := O) (n := 2) (c := P.c₆) (t := modularJ τ - 1728) (by simp) (by
    rwa [← j_sub_1728_eq_c6_sq, sub_sub_sub_cancel_right])
  have hValEqOne := eventually_eq_of_pow hValC4_2 hRootSpec
  have ub := eventually_eq_of_pow hValC6 nb
  obtain ⟨Q, e, rfl, rfl⟩ := exists_frame_of_cube_sq (fun z => by simp [z] at hValEqOne) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, j_eq_c4_cube, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      eventually_eq_of_pow (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, valuation_two_three_p_eq_one h, hValC4_2, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ hValEqOne.le hValC4_2.le) hValC4_2.le)).trans_lt hRootSpec
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : modularJ τ - modularJ P.τ = _), ← hb, j_sub_1728_eq_c6_sq, sq_sub_sq, map_mul,
      eventually_eq_of_pow (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, valuation_two_three_p_eq_one h, hValC6, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem hecke_reduction_lift (Φ : ModularPolynomialCongruence) (hl : l.Prime) (h6 : ¬l ∣ 6 * p) (hValLtOne28 : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : SixthRootPoint} (hValC4_2 : O.valuation P.c₄ = 1) (hValC6 : O.valuation P.c₆ = 1) (hValC4 : O.valuation P'.c₄ = 1)
    (hProductMap : O.valuation P'.c₆ = 1) {M : ModMatrix p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (frickeTorsionValue p (M *ᵥ a) P'.τ - frickeTorsionValue p a P.τ ^ l) < 1)
    (hj : O.valuation (modularJ P'.τ - modularJ P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (modularJ (heckeAction l B P.τ) - modularJ P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (modularJ (heckeAction l B P.τ) - modularJ P'.τ) < 1 ∧ ∃ (Q : SixthRootPoint) (X : EntrywiseBound), IsMobiusTransform X P.τ Q.τ ∧
        X.det = l ∧ reduceMod p X = M ∧ modularJ Q.τ = modularJ (heckeAction l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (modularJ Q.τ - modularJ P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (modularJ Q.τ - modularJ P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ frickeTorsionValue p a Q.τ = frickeTorsionValue p b (heckeAction l B P.τ) := by
  have hJMem9 : modularJ P.τ ∈ O := j_eq_c4_cube P ▸ pow_mem (mem_maxIdeal_iff hValC4_2.le) 3
  have hlNeZero : (l : ZMod p) ≠ 0 := fun z => h6 (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have hDetEq : ∀ B, (reduceMod p (heckeMatrix l B)).det = l := fun B => by rw [H.det_reduce, (heckeMatrix_affineCompatible_and_det hl.pos B P.τ).2]; simp
  have nz : ∀ {N : ModMatrix p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ hlNeZero) z)
  have hInvariant := j_hecke_action_mem Φ hl hJMem9
  obtain ⟨u, hu, g⟩ := exists_integral_combination_valuation_le (O := O) (fun B a => frickeTorsionValue p a P.τ ^ l - frickeTorsionValue p (reduceMod p (heckeMatrix l B) *ᵥ a) (heckeAction l B P.τ))
    (univ.filter (· ≠ 0))
  have k := valuation_le_one_of_mem3 (eval_hecke_polynomial_div_mem hl h6 (mem_maxIdeal_iff hValC4_2.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * frickeTorsionValue p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (torsion_value_mem_of_j_mem h hJMem9 (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (frickeTorsionValue p a P.τ ^ l - frickeTorsionValue p (reduceMod p (heckeMatrix l B) *ᵥ a) (heckeAction l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, kroneckerPolynomial, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, frickeTorsionValue, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (frickeTorsionValue p (reduceMod p (heckeMatrix l B) *ᵥ a) (heckeAction l B P.τ) - frickeTorsionValue p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (modularJ (heckeAction l B P.τ) - modularJ P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (modularJ P.τ ^ l)]
    exact Valuation.map_sub_le _ (j_frobenius_bound_of_torsion hl h hValC4_2 hValC6 (hInvariant B) (hDetEq B ▸ hlNeZero) (max_lt b hValLtOne28) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt hValLtOne28⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) hValLtOne28)
  have hDetUnit : IsUnit (reduceMod p (heckeMatrix l B)).det := (hDetEq B ▸ hlNeZero).isUnit
  obtain ⟨γ, hγ⟩ := Modular2.exists_sl2_lift_of_det_eq_one (Fact.out : p.Prime).pos (M := M * (reduceMod p (heckeMatrix l B))⁻¹) (by
    rw [det_mul, hM, ← hDetEq B, ← det_mul, mul_nonsing_inv _ hDetUnit, det_one])
  have hMatProd : reduceMod p γ.1 * reduceMod p (heckeMatrix l B) = M := by rw [reduceMod, hγ, nonsing_inv_mul_cancel_right _ _ hDetUnit]
  have hOrbitEq := ((j_invariant_core_facts.1.2 (heckeAction l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, hQc4, hQc6⟩ := exists_frame_close_of_j_close h hValC4 hProductMap (hOrbitEq ▸ t1)
  refine ⟨t1, Q, γ.1 * heckeMatrix l B, e ▸ H.affineCompatible_mul (H.affineCompatible_sl2_smul γ _) (heckeMatrix_affineCompatible_and_det hl.pos B _).1,
    by rw [det_mul, γ.2, (heckeMatrix_affineCompatible_and_det hl.pos B P.τ).2, one_mul], (H.reduceMod_mul2 _ _ _).trans hMatProd, e ▸ hOrbitEq, e ▸ hQc4, e ▸ hQc6,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ hlNeZero).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : frickeTorsionValue p (M *ᵥ a) Q.τ = frickeTorsionValue p (reduceMod p (heckeMatrix l B) *ᵥ a) (heckeAction l B P.τ) := by
    rw [frickeTorsionValue, frickeTorsionValue, e, ← hMatProd, ← mulVec_mulVec, modular_polynomial_facts.2.1]
  refine ⟨?_, _, nz (hDetEq B) a0, ex⟩
  rw [hOrbitEq] at hQc4 hQc6
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := eventually_eq_of_pow hValC4 (hQc4 ▸ t1)
  have hValUnit := eventually_eq_of_pow hProductMap (hQc6 ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, valuation_twelve_mul h, one_mul]
    exact (mul_le_of_le_one_left' (valuation_le_one_of_mem3 (torsion_x_mem h (mem_maxIdeal_iff hValC4.le) ha))).trans_lt (valuation_mul_sub_mul_lt_one3 u4.le hProductMap.le (hQc4 ▸ t1) (hQc6 ▸ t1)))
  rw [← ex, scaledTorsionX_eq Q, scaledTorsionX_eq P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, valuation_twelve_mul h, u4, hValUnit, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end LargeGaloisImages.I
