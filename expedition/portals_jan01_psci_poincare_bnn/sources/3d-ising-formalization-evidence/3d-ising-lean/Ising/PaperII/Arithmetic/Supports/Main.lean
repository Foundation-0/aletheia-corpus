import Ising.PaperII.Arithmetic.Supports.Shell
import Ising.PaperII.Arithmetic.Supports.Torus

set_option autoImplicit false

/-!
# Paper II, stage P2J: the statements of Appendix A

Source: `appendices/A-finite-lattice.tex` of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. Polynomials in `(t, y)` are elements of
`(ℤ[X])[X]` (outer variable `t`); `G_m` is `exAE_q m`, `Q_V` is `exAH_Q L` (`V = L³`), `Q_{abc}` is
`p2J_Qbox a b c`, `H_m[Q]` is `p2B_H Q m`, and `𝒞_m[Q]` is `p2B_cycPoly` over `E = ℚ(y)` and
`p2B_normPoly` in `ℤ[y][t]` (`p2B_cycPoly_int`).

* `p2J_Hrec` (`cor:Hrec`), `p2J_Huniv_spec`, `p2J_Huniv_vars` ("the recursion involves no
  division"), `p2J_cubic_log` (eq:cubic-logarithm);
* `p2J_support_lat`, `p2J_support_torus`: `lem:support` for regions of `ℤ³` and for the torus;
* `p2J_H_torus`, `p2J_H_box`: the support expansion for the torus and for a box;
* `p2J_placement_box` (eq:placement), `p2J_D_box`, `p2J_sumD_box` (eq:sumD);
* `p2J_Qbox_perm`, `p2J_sum_ordered`: isotropy and the grouping of ordered triples;
* `p2J_shell` (`thm:shell`, eq:shell), `p2J_shellBoxes_mem`, `p2J_shells_card`, `p2J_intro`;
* `p2J_shell_cyclo`, `p2J_shell_eval`, `p2J_shell_exact`: the form with cyclotomic norms, its
  evaluation at `M = 2^{9N}`, and the exactness of the division by `V`.
-/

open Polynomial

namespace Ising3D

/-! ### The logarithmic recursion -/

/-- **Corollary `cor:Hrec` (eq:logarithmic-recursion).** For `Q = Σ_j Q_j t^j ∈ ℤ[y][t]` with
`Q_0 = 1` and `m ≥ 1`, `[t^m] 𝒞_m[Q] = m Q_m - Σ_{j=1}^{m-1} Q_j [t^{m-j}] 𝒞_{m-j}[Q]`: first in
`ℤ[y]`, then in `E = ℚ(y)` with `𝒞_m[Q]` the product of the cyclotomic norms. (For `Q ∈ E[t]` the
second clause is `p2B_cyclo_paper_Hrec`.) -/
theorem p2J_Hrec (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) :
    (p2B_normPoly Q m).coeff m = (m : ℤ[X]) * Q.coeff m -
        ∑ j ∈ Finset.Ico 1 m, Q.coeff j * (p2B_normPoly Q (m - j)).coeff (m - j) ∧
      (p2B_cycPoly (RatFunc ℚ) (Q.map p2B_iota) m).coeff m =
        (m : RatFunc ℚ) * p2B_iota (Q.coeff m) -
          ∑ j ∈ Finset.Ico 1 m, p2B_iota (Q.coeff j) *
            (p2B_cycPoly (RatFunc ℚ) (Q.map p2B_iota) (m - j)).coeff (m - j) := by
  refine ⟨p2B_Hrec Q hQ m hm, ?_⟩
  have h := p2B_cyclo_paper_Hrec (Q.map p2B_iota) (by rw [coeff_map, hQ, map_one]) m hm
  simpa only [coeff_map] using h

/-- `H_m[Q]` only depends on the coefficients `Q_0, …, Q_m`. -/
theorem p2J_H_congr {R : Type*} [CommRing R] (P Q : R[X]) (hP : P.coeff 0 = 1)
    (hQ : Q.coeff 0 = 1) (m : ℕ) (h : ∀ j ≤ m, P.coeff j = Q.coeff j) :
    p2B_H P m = p2B_H Q m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [p2B_H_rec P hP, p2B_H_rec Q hQ, h m le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [h j (by omega), ih (m - j) (by omega) fun i hi ↦ h i (by omega)]

/-- The coefficients of `1 + Σ_{j=1}^{m} q_j t^j`. -/
theorem p2J_Qgen_coeff (m j : ℕ) :
    (p2J_Qgen m).coeff j = if j = 0 then 1 else if j ≤ m then MvPolynomial.X j else 0 := by
  rw [p2J_Qgen, coeff_add, finsetSum_coeff, coeff_one]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq' (Finset.Icc 1 m) j]
  by_cases hj : j = 0
  · simp [hj]
  · have h1 : 1 ≤ j := by omega
    simp [hj, h1]

/-- **"The recursion involves no division"**: one polynomial `p2J_Huniv m ∈ ℤ[q_1, q_2, …]` gives
`H_m[Q]` for every polynomial `Q` with `Q_0 = 1` over every commutative ring, by `q_j ↦ Q_j`. -/
theorem p2J_Huniv_spec {R : Type*} [CommRing R] (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) :
    MvPolynomial.aeval (fun j ↦ Q.coeff j) (p2J_Huniv m) = p2B_H Q m := by
  have h0 : (p2J_Qgen m).coeff 0 = 1 := by simp [p2J_Qgen_coeff]
  have h1 := p2B_H_map (MvPolynomial.aeval (R := ℤ) fun j ↦ Q.coeff j).toRingHom (p2J_Qgen m) h0 m
  have h2 : p2B_H ((p2J_Qgen m).map (MvPolynomial.aeval (R := ℤ) fun j ↦ Q.coeff j).toRingHom) m =
      p2B_H Q m := by
    refine p2J_H_congr _ Q (by rw [coeff_map, h0, map_one]) hQ m fun j hj ↦ ?_
    rw [coeff_map, p2J_Qgen_coeff]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hQ]
    · simp [hj0.ne', hj]
  rw [← h2, h1]
  rfl

/-- The universal polynomial `p2J_Huniv m` only involves `q_1, …, q_m`. -/
theorem p2J_Huniv_vars (m : ℕ) : (p2J_Huniv m).vars ⊆ Finset.Icc 1 m := by
  have h0 : (p2J_Qgen m).coeff 0 = 1 := by simp [p2J_Qgen_coeff]
  have hc : ∀ j, (p2J_Qgen m).coeff j ∈
      MvPolynomial.supported ℤ ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
    intro j
    rw [p2J_Qgen_coeff]
    split_ifs with h1 h2
    · exact one_mem _
    · exact MvPolynomial.X_mem_supported.2 (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, h2⟩))
    · exact zero_mem _
  have hH : ∀ k, p2B_H (p2J_Qgen m) k ∈
      MvPolynomial.supported ℤ ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rw [p2B_H_rec _ h0 k]
      refine sub_mem (mul_mem (natCast_mem _ k) (hc k)) (sum_mem fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      exact mul_mem (hc j) (ih (k - j) (by omega))
  exact Finset.coe_subset.1 (MvPolynomial.mem_supported.1 (hH m))

/-- **(eq:cubic-logarithm).** `H_1 = Q_1`, `H_2 = 2Q_2 - Q_1²`, `H_3 = 3Q_3 - 3Q_1Q_2 + Q_1³`, over
any commutative ring. -/
theorem p2J_cubic_log {R : Type*} [CommRing R] (Q : R[X]) (hQ : Q.coeff 0 = 1) :
    p2B_H Q 1 = Q.coeff 1 ∧ p2B_H Q 2 = 2 * Q.coeff 2 - Q.coeff 1 ^ 2 ∧
      p2B_H Q 3 = 3 * Q.coeff 3 - 3 * Q.coeff 1 * Q.coeff 2 + Q.coeff 1 ^ 3 := by
  have h1 : p2B_H Q 1 = Q.coeff 1 := by
    rw [p2B_H_rec Q hQ 1]
    simp
  have h2 : p2B_H Q 2 = 2 * Q.coeff 2 - Q.coeff 1 ^ 2 := by
    rw [p2B_H_rec Q hQ 2, Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self,
      Finset.sum_empty, h1]
    push_cast
    ring
  refine ⟨h1, h2, ?_⟩
  rw [p2B_H_rec Q hQ 3, Finset.sum_Ico_succ_top (by norm_num),
    Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.sum_empty]
  simp only [Nat.reduceSub, h1, h2]
  push_cast
  ring

/-! ### Lemma `lem:support` for the lattice and the torus -/

/-- **Lemma `lem:support` for a finite region `Λ` of `ℤ³`** (in particular a box) with plus boundary
conditions: the three clauses of `p2J_support`, without any hypothesis. -/
theorem p2J_support_lat (Λ : Finset Site) :
    p2J_logQ (p2J_lat 3) Λ = ∑ A ∈ Λ.powerset, p2J_L (p2J_lat 3) A ∧
      (∀ A ⊆ Λ, ¬p2J_conn (p2J_lat 3) A → p2J_L (p2J_lat 3) A = 0) ∧
      ∀ A ⊆ Λ, (A.card : ℕ∞) ≤ (p2J_spec Λ (p2J_L (p2J_lat 3) A)).order :=
  p2J_support (p2J_lat 3) p2J_edgesIn_lat_le Λ

open Classical in
/-- **Lemma `lem:support` for the torus `(ℤ/L)³`**: the three clauses of `p2J_support`, without
any hypothesis. -/
theorem p2J_support_torus (L : ℕ) [NeZero L] :
    p2J_logQ (p2J_torus L) Finset.univ = ∑ A : Finset (InfraSite L), p2J_L (p2J_torus L) A ∧
      (∀ A, ¬p2J_conn (p2J_torus L) A → p2J_L (p2J_torus L) A = 0) ∧
      ∀ A : Finset (InfraSite L),
        (A.card : ℕ∞) ≤ (p2J_spec Finset.univ (p2J_L (p2J_torus L) A)).order := by
  obtain ⟨h1, h2, h3⟩ := p2J_support (p2J_torus L) (p2J_edgesIn_torus_le L) Finset.univ
  rw [Finset.powerset_univ] at h1
  exact ⟨h1, fun A ↦ h2 A (Finset.subset_univ A), fun A ↦ h3 A (Finset.subset_univ A)⟩

/-! ### The support expansion and the placement count on boxes -/

/-- The library's box `[0, a) × [0, b) × [0, c)` is the box of the general theory. -/
theorem p2J_box_eq (a b c : ℕ) : p2J_box ![(a : ℤ), (b : ℤ), (c : ℤ)] = box ![a, b, c] := by
  rw [p2J_box, box]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `Q_{abc}` is the polynomial `Σ_S t^{|S|} y^{3|S| - e(S)}` of the box, `e(S)` the number of
nearest-neighbour pairs of `ℤ³` inside `S`. -/
theorem p2J_Qbox_eq (a b c : ℕ) : p2J_Qbox a b c =
    exAH_gen (p2J_gwt 3 (p2J_lat 3)) (p2J_box ![(a : ℤ), (b : ℤ), (c : ℤ)]) := by
  rw [p2J_Qbox, exAH_QV_eq_cgen, p2J_box_eq, show p2J_gwt 3 (p2J_lat 3) = exAH_cW unitVec from
    funext p2J_wt_lat3]

/-- `Q_{abc}` has constant term one. -/
theorem p2J_Qbox_coeff_zero (a b c : ℕ) : (p2J_Qbox a b c).coeff 0 = 1 := by
  rw [p2J_Qbox_eq, exAH_gen_coeff_zero, p2J_gwt_empty]

/-- `H_m[Q_{abc}]` is the box function `p2J_HZ` of the general theory at the sides `(a, b, c)`. -/
theorem p2J_Qbox_H (a b c m : ℕ) :
    p2B_H (p2J_Qbox a b c) m = p2J_HZ (p2J_wt (p2J_lat 3)) m ![(a : ℤ), (b : ℤ), (c : ℤ)] := by
  rw [p2J_Qbox_eq, p2J_HZ]

open Classical in
/-- The support expansion for a box with plus boundary conditions:
`H_m[Q_{abc}] = Σ_{A connected, 1 ≤ |A| ≤ m} U_m(A)`, `A` in the box. -/
theorem p2J_H_box (a b c m : ℕ) :
    p2B_H (p2J_Qbox a b c) m =
      ∑ A ∈ (box ![a, b, c]).powerset.filter
        (fun A ↦ p2J_conn (p2J_lat 3) A ∧ 1 ≤ A.card ∧ A.card ≤ m),
        p2J_U (p2J_wt (p2J_lat 3)) m A := by
  have h : p2J_Qbox a b c = exAH_gen (p2J_gwt 3 (p2J_lat 3)) (box ![a, b, c]) := by
    rw [p2J_Qbox_eq, p2J_box_eq]
  rw [h]
  exact p2J_H_graph 3 (p2J_lat 3) p2J_edgesIn_lat_le m _

open Classical in
/-- The support expansion for the torus of side `L ≥ 3`:
`H_m[Q_V] = Σ_{A connected, 1 ≤ |A| ≤ m} U_m(A)`, `A` a set of vertices of the torus. -/
theorem p2J_H_torus (L : ℕ) [NeZero L] (hL : 3 ≤ L) (m : ℕ) :
    p2B_H (exAH_Q L) m =
      ∑ A ∈ (Finset.univ : Finset (InfraSite L)).powerset.filter
        (fun A ↦ p2J_conn (p2J_torus L) A ∧ 1 ≤ A.card ∧ A.card ≤ m),
        p2J_U (p2J_wt (p2J_torus L)) m A := by
  have h : exAH_Q L = exAH_gen (p2J_gwt 3 (p2J_torus L)) Finset.univ := by
    rw [exAH_Q_eq_cgen, ← show p2J_wt (p2J_torus L) = exAH_cW (infraUnit L) from
      funext (p2J_wt_torus L hL)]
  rw [h]
  exact p2J_H_graph 3 (p2J_torus L) (p2J_edgesIn_torus_le L) m _

/-- **(eq:placement).**
`H_{abc,m} = Σ_{[A] connected, |A| ≤ m} U_m(A) (a - r_1 + 1)₊ (b - r_2 + 1)₊ (c - r_3 + 1)₊`. -/
theorem p2J_placement_box (a b c m : ℕ) :
    p2B_H (p2J_Qbox a b c) m = ∑ A ∈ p2J_classes 3 m,
      (max ((a : ℤ) - p2J_side A 0 + 1) 0 * max ((b : ℤ) - p2J_side A 1 + 1) 0 *
        max ((c : ℤ) - p2J_side A 2 + 1) 0) • p2J_U (p2J_wt (p2J_lat 3)) m A := by
  rw [p2J_Qbox_H]
  refine (p2J_placement_lat m _).trans (Finset.sum_congr rfl fun A _ ↦ ?_)
  rw [Fin.prod_univ_three]
  rfl

/-! ### Finite differences in the side lengths -/

/-- `H_{abc,m}` for integer sides, zero when a side is nonpositive: `H_m[Q_{abc}]` of the box
with sides `a⁺, b⁺, c⁺`. -/
noncomputable def p2J_Habc (m : ℕ) (a b c : ℤ) : ℤ[X] :=
  if 0 < a ∧ 0 < b ∧ 0 < c then p2B_H (p2J_Qbox a.toNat b.toNat c.toNat) m else 0

/-- `H_{abc,m}` is the box function `p2J_HZ` at integer sides. -/
theorem p2J_Habc_eq (m : ℕ) (a b c : ℤ) :
    p2J_Habc m a b c = p2J_HZ (p2J_gwt 3 (p2J_lat 3)) m ![a, b, c] := by
  rw [p2J_Habc]
  split_ifs with h
  · rw [p2J_Qbox_H, Int.toNat_of_nonneg h.1.le, Int.toNat_of_nonneg h.2.1.le,
      Int.toNat_of_nonneg h.2.2.le]
  · refine (p2J_HZ_eq_zero _ (p2J_gwt_empty 3 _) m _ ?_).symm
    by_contra hno
    push Not at hno
    exact h ⟨hno 0, hno 1, hno 2⟩

/-- A sum over the positive integer vectors of `ℤ³` with sum at most `K` as a sum over triples of
natural numbers. -/
theorem p2J_sum_posBox3 {M : Type*} [AddCommMonoid M] (K : ℕ) (f : (Fin 3 → ℤ) → M) :
    ∑ v ∈ p2J_posBox 3 (K : ℤ), f v =
      ∑ p ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
        (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 ≤ K),
        f ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)] := by
  have hvec : ∀ v ∈ p2J_posBox 3 (K : ℤ),
      ![(((v 0).toNat : ℕ) : ℤ), (((v 1).toNat : ℕ) : ℤ), (((v 2).toNat : ℕ) : ℤ)] = v := by
    intro v hv
    have h1 := (p2J_mem_posBox.1 hv).1
    funext i
    fin_cases i
    · exact Int.toNat_of_nonneg (by have := h1 0; omega)
    · exact Int.toNat_of_nonneg (by have := h1 1; omega)
    · exact Int.toNat_of_nonneg (by have := h1 2; omega)
  refine Finset.sum_nbij' (fun v ↦ ((v 0).toNat, (v 1).toNat, (v 2).toNat))
    (fun p ↦ ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)]) ?_ ?_ hvec ?_ ?_
  · intro v hv
    obtain ⟨h1, h2⟩ := p2J_mem_posBox.1 hv
    rw [Fin.sum_univ_three] at h2
    have h3 := h1 0
    have h4 := h1 1
    have h5 := h1 2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · rintro ⟨a, b, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [p2J_mem_posBox, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · show (1 : ℤ) ≤ (a : ℤ)
        omega
      · show (1 : ℤ) ≤ (b : ℤ)
        omega
      · show (1 : ℤ) ≤ (c : ℤ)
        omega
    · show (a : ℤ) + (b : ℤ) + (c : ℤ) ≤ K
      omega
  · rintro ⟨a, b, c⟩ _
    rfl
  · intro v hv
    rw [hvec v hv]

/-- **`D H_{abc,m} = Σ_{[A] connected, |A| ≤ m, r(A) = (a,b,c)} U_m(A)`**, with
`D = Δ_a² Δ_b² Δ_c²`. -/
theorem p2J_D_box (m : ℕ) (a b c : ℤ) :
    p2J_D3 (p2J_Habc m) a b c =
      ∑ A ∈ (p2J_classes 3 m).filter
        (fun A ↦ p2J_side A 0 = a ∧ p2J_side A 1 = b ∧ p2J_side A 2 = c),
        p2J_U (p2J_wt (p2J_lat 3)) m A := by
  have h1 : (fun v : Fin 3 → ℤ ↦ p2J_Habc m (v 0) (v 1) (v 2)) =
      p2J_HZ (p2J_gwt 3 (p2J_lat 3)) m := by
    funext v
    rw [p2J_Habc_eq]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [p2J_D3_eq, h1]
  refine (p2J_D_H _ (p2J_gwt_empty 3 _) (p2J_gwt_mul 3 _ p2J_edgesIn_lat_le)
    (p2J_lat_wt_add 3) m _).trans ?_
  refine Finset.sum_congr (Finset.filter_congr fun A _ ↦ ?_) fun _ _ ↦ rfl
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- **(eq:sumD).** `-G_m = Σ_{a,b,c ≥ 1, a+b+c ≤ N+2} D H_{abc,m}` for `1 ≤ m ≤ N`. -/
theorem p2J_sumD_box (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    -exAE_q m = ∑ p ∈ (Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2)).filter
        (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ N + 2),
      p2J_D3 (p2J_Habc m) p.1 p.2.1 p.2.2 := by
  have h := p2J_sumD (p2J_gwt 3 (p2J_lat 3)) (p2J_gwt_empty 3 _)
    (p2J_gwt_mul 3 _ p2J_edgesIn_lat_le) (p2J_lat_wt_add 3) m ((N + 2 : ℕ) : ℤ) (by
      push_cast
      omega)
  rw [p2J_stable m hm]
  refine h.symm.trans ((p2J_sum_posBox3 (N + 2) _).trans (Finset.sum_congr rfl fun q _ ↦ ?_))
  rw [p2J_D3_eq]
  congr 1
  funext v
  rw [p2J_Habc_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### Isotropy and ordered triples -/

/-- **"By isotropy, permutations of the side lengths preserve `Q_{abc}`"**: for every permutation
`σ` of the three axes. -/
theorem p2J_Qbox_perm (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ℕ) :
    p2J_Qbox (a (σ 0)) (a (σ 1)) (a (σ 2)) = p2J_Qbox (a 0) (a 1) (a 2) := by
  have h := p2J_gen_box_perm 3 σ fun i ↦ ((a i : ℕ) : ℤ)
  rw [p2J_Qbox_eq, p2J_Qbox_eq]
  have h1 : ![((a (σ 0) : ℕ) : ℤ), ((a (σ 1) : ℕ) : ℤ), ((a (σ 2) : ℕ) : ℤ)] =
      (fun i ↦ ((a i : ℕ) : ℤ)) ∘ σ := by
    funext i
    fin_cases i <;> rfl
  have h2 : ![((a 0 : ℕ) : ℤ), ((a 1 : ℕ) : ℤ), ((a 2 : ℕ) : ℤ)] = fun i ↦ ((a i : ℕ) : ℤ) := by
    funext i
    fin_cases i <;> rfl
  rw [h1, h2]
  exact h

/-- **"Grouping the ordered triples produces `ν_{abc}`"**: for a symmetric function `f`, the sum
over the ordered triples of positive integers with `a + b + c ≤ K` is the sum over
`a ≤ b ≤ c` with the multiplicity `ν_{abc}`, the number of distinct permutations. -/
theorem p2J_sum_ordered {M : Type*} [AddCommGroup M] (K : ℕ) (f : ℕ → ℕ → ℕ → M)
    (h₁ : ∀ a b c, f a b c = f b a c) (h₂ : ∀ a b c, f a b c = f a c b) :
    ∑ p ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
        (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ K), f p.1 p.2.1 p.2.2 =
      ∑ p ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
        (fun p ↦ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ K),
        p2J_nu p.1 p.2.1 p.2.2 • f p.1 p.2.1 p.2.2 := by
  set T := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter
    (fun q : ℕ × ℕ × ℕ ↦ q.1 + q.2.1 + q.2.2 ≤ K) with hT
  set g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun q ↦ (min q.1 (min q.2.1 q.2.2),
    max (min q.1 q.2.1) (min (max q.1 q.2.1) q.2.2), max q.1 (max q.2.1 q.2.2)) with hg
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ
    Finset.Icc 1 K).filter (fun q : ℕ × ℕ × ℕ ↦ q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧
      q.1 + q.2.1 + q.2.2 ≤ K))]
  · refine Finset.sum_congr rfl ?_
    rintro ⟨a, b, c⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    have hfib : T.filter (fun q ↦ g q = (a, b, c)) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [hT, hg, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hfib, p2J_nu, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq' ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h₂ a c b
    · exact h₁ b a c
    · exact (h₂ b c a).trans (h₁ b a c)
    · exact (h₁ c a b).trans (h₂ a c b)
    · exact ((h₁ c b a).trans (h₂ b c a)).trans (h₁ b a c)
  · rintro ⟨x, y, z⟩ hq
    simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    simp only [hg, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

/-! ### Theorem `thm:shell` -/

/-- The boxes of (eq:weights): `1 ≤ a ≤ b ≤ c` and `0 ≤ r ≤ 5` for the integer
`r = N + 2 - a - b - c`. -/
theorem p2J_shellBoxes_mem (N a b c : ℕ) :
    (a, b, c) ∈ p2J_shellBoxes N ↔ 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
      0 ≤ (N : ℤ) + 2 - a - b - c ∧ (N : ℤ) + 2 - a - b - c ≤ 5 := by
  simp only [p2J_shellBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- **"At most six consecutive shells contribute"**: the values of `a + b + c` on the boxes of
(eq:weights) lie in `{N - 3, …, N + 2}`. -/
theorem p2J_shells_card (N : ℕ) :
    ((p2J_shellBoxes N).image fun p ↦ p.1 + p.2.1 + p.2.2) ⊆ Finset.Icc (N - 3) (N + 2) ∧
      ((p2J_shellBoxes N).image fun p ↦ p.1 + p.2.1 + p.2.2).card ≤ 6 := by
  have h : ((p2J_shellBoxes N).image fun p ↦ p.1 + p.2.1 + p.2.2) ⊆
      Finset.Icc (N - 3) (N + 2) := by
    intro k hk
    obtain ⟨⟨a, b, c⟩, hq, rfl⟩ := Finset.mem_image.1 hk
    rw [p2J_shellBoxes_mem] at hq
    rw [Finset.mem_Icc]
    dsimp only
    omega
  refine ⟨h, (Finset.card_le_card h).trans ?_⟩
  rw [Nat.card_Icc]
  omega

/-- The weight of the general theory in dimension three at the cutoff `K = N + 2`. -/
theorem p2J_shellWt_three (N a b c : ℕ) :
    p2J_shellWt 3 ((N + 2 : ℕ) : ℤ) ![(a : ℤ), (b : ℤ), (c : ℤ)] =
      (-1) ^ (N + 2 - (a + b + c)) * ((Nat.choose 5 (N + 2 - (a + b + c)) : ℕ) : ℤ) := by
  have h : (((N + 2 : ℕ) : ℤ) - ∑ i, (![(a : ℤ), (b : ℤ), (c : ℤ)] : Fin 3 → ℤ) i).toNat =
      N + 2 - (a + b + c) := by
    rw [Fin.sum_univ_three]
    show (((N + 2 : ℕ) : ℤ) - ((a : ℤ) + (b : ℤ) + (c : ℤ))).toNat = _
    omega
  rw [p2J_shellWt, h]

/-- **Theorem `thm:shell` (Finite-shell identity, eq:shell).** For `1 ≤ m ≤ N`, in `ℤ[y]`,
`G_m(y) = -Σ_{a ≤ b ≤ c} ω_{abc} H_m[Q_{abc}](y)`, with `ω_{abc} = ν_{abc} (-1)^r binom(5, r)`,
`r = N + 2 - a - b - c`, summed over the boxes `1 ≤ a ≤ b ≤ c`, `0 ≤ r ≤ 5`. The boxes and the
weights do not depend on `m`. -/
theorem p2J_shell (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    exAE_q m = -∑ p ∈ p2J_shellBoxes N,
      (p2J_omega N p.1 p.2.1 p.2.2 : ℤ[X]) * p2B_H (p2J_Qbox p.1 p.2.1 p.2.2) m := by
  have h := p2J_shell_gen (d := 3) (by norm_num) (p2J_gwt 3 (p2J_lat 3)) (p2J_gwt_empty 3 _)
    (p2J_gwt_mul 3 _ p2J_edgesIn_lat_le) (p2J_lat_wt_add 3) m ((N + 2 : ℕ) : ℤ) (by
      push_cast
      omega)
  have hs := p2J_stable m hm
  have h3 := (p2J_sum_posBox3 (N + 2) fun a ↦ p2J_shellWt 3 ((N + 2 : ℕ) : ℤ) a •
    p2J_HZ (p2J_gwt 3 (p2J_lat 3)) m a).symm.trans (h.trans hs.symm)
  have h4 := p2J_sum_ordered (N + 2) (fun a b c : ℕ ↦
    p2J_shellWt 3 ((N + 2 : ℕ) : ℤ) ![(a : ℤ), (b : ℤ), (c : ℤ)] •
      p2J_HZ (p2J_gwt 3 (p2J_lat 3)) m ![(a : ℤ), (b : ℤ), (c : ℤ)]) (fun a b c ↦ ?_)
      fun a b c ↦ ?_
  · rw [← neg_eq_iff_eq_neg, ← h3]
    refine h4.trans (Finset.sum_subset_zero_on_sdiff (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      fun q hq ↦ ?_).symm
    · obtain ⟨a, b, c⟩ := q
      rw [p2J_shellBoxes_mem] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · obtain ⟨a, b, c⟩ := q
      rw [Finset.mem_sdiff, p2J_shellBoxes_mem] at hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      dsimp only
      rw [p2J_shellWt_three N a b c, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · obtain ⟨a, b, c⟩ := q
      dsimp only
      rw [p2J_shellWt_three N a b c, p2J_Qbox_H, p2J_omega, ← natCast_zsmul, smul_smul,
        zsmul_eq_mul]
  · rw [← p2J_Qbox_H, ← p2J_Qbox_H, p2J_shellWt_three, p2J_shellWt_three, add_comm a b,
      ← show p2J_Qbox b a c = p2J_Qbox a b c from p2J_Qbox_perm (Equiv.swap 0 1) ![a, b, c]]
  · rw [← p2J_Qbox_H, ← p2J_Qbox_H, p2J_shellWt_three, p2J_shellWt_three, add_right_comm a b c,
      ← show p2J_Qbox a c b = p2J_Qbox a b c from p2J_Qbox_perm (Equiv.swap 1 2) ![a, b, c]]

/-- **The claim of the introduction of Appendix A.** For every cutoff `N` there are finitely many
boxes and integer weights such that for each order `1 ≤ m ≤ N` the same integer combination of the
coefficients of `t^m` in `t ∂_t log Q_{abc}` is the normalized Newton sum `G_m(y)`, which on the
periodic cube of side `L ≥ 2m` is `-V⁻¹ H_m[Q_V]`; the equality holds in `ℤ[y]`. -/
theorem p2J_intro (N : ℕ) : ∃ (s : Finset (ℕ × ℕ × ℕ)) (w : ℕ × ℕ × ℕ → ℤ),
    ∀ m, 1 ≤ m → m ≤ N →
      exAE_q m = ∑ p ∈ s, (w p : ℤ[X]) * p2B_H (p2J_Qbox p.1 p.2.1 p.2.2) m ∧
        ∀ (L : ℕ) [NeZero L], 2 * m ≤ L →
          p2B_H (exAH_Q L) m = -((L : ℤ[X]) ^ 3 *
            ∑ p ∈ s, (w p : ℤ[X]) * p2B_H (p2J_Qbox p.1 p.2.1 p.2.2) m) := by
  refine ⟨p2J_shellBoxes N, fun q ↦ -p2J_omega N q.1 q.2.1 q.2.2, fun m hm hmN ↦ ?_⟩
  have h : exAE_q m = ∑ p ∈ p2J_shellBoxes N, ((-p2J_omega N p.1 p.2.1 p.2.2 : ℤ) : ℤ[X]) *
      p2B_H (p2J_Qbox p.1 p.2.1 p.2.2) m := by
    rw [p2J_shell N m hm hmN, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Int.cast_neg, neg_mul]
  refine ⟨h, fun L _ hL ↦ ?_⟩
  rw [← h]
  exact p2B_H_torus L m hm hL

/-! ### Cyclotomic norms and the evaluation at `M = 2^{9N}` -/

/-- The finite-shell identity with the cyclotomic norms, "substituting (eq:cyclo) in (eq:shell)":
`G_m(y) = -V⁻¹ [t^m] 𝒞_m[Q_V](t, y) = -Σ_{a ≤ b ≤ c} ω_{abc} [t^m] 𝒞_m[Q_{abc}](t, y)` in
`E = ℚ(y)`, for `1 ≤ m ≤ N` and `L > 2m`. -/
theorem p2J_shell_cyclo (N m L : ℕ) [NeZero L] (hm : 1 ≤ m) (hmN : m ≤ N) (hL : 2 * m < L) :
    p2B_iota (exAE_q m) =
        -(((L : RatFunc ℚ) ^ 3)⁻¹ * (p2B_cycPoly (RatFunc ℚ) (p2B_QV L) m).coeff m) ∧
      p2B_iota (exAE_q m) = -∑ p ∈ p2J_shellBoxes N,
        (p2J_omega N p.1 p.2.1 p.2.2 : RatFunc ℚ) *
          (p2B_cycPoly (RatFunc ℚ) ((p2J_Qbox p.1 p.2.1 p.2.2).map p2B_iota) m).coeff m := by
  refine ⟨p2B_bulk_galois_norm L m m hL hm le_rfl, ?_⟩
  rw [p2J_shell N m hm hmN, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_mul, map_intCast, p2B_cycPoly_int _ m hm, coeff_map,
    p2B_normPoly_coeff _ (p2J_Qbox_coeff_zero _ _ _) m hm]

/-- **The evaluated form of `thm:shell`** (display after the proof). For `1 ≤ m ≤ N`, `L > 2m` and
`M = 2^{9N}`,
`g_m = G_m(M) = -V⁻¹ [t^m] 𝒞_m[Q_V](t, M) = -Σ_{a ≤ b ≤ c} ω_{abc} [t^m] 𝒞_m[Q_{abc}](t, M)`;
the polynomials `𝒞_m[Q](t, M)` are the specializations at `y = M` of `𝒞_m[Q] ∈ ℤ[y][t]`. The
first equality is in `ℚ`, the second in `ℤ`. -/
theorem p2J_shell_eval (N m L : ℕ) [NeZero L] (hm : 1 ≤ m) (hmN : m ≤ N) (hL : 2 * m < L) :
    (((exAE_q m).eval (2 ^ (9 * N) : ℤ) : ℤ) : ℚ) =
        -(((L : ℚ) ^ 3)⁻¹ *
          ((((p2B_normPoly (exAH_Q L) m).map (evalRingHom (2 ^ (9 * N) : ℤ))).coeff m : ℤ) : ℚ)) ∧
      (exAE_q m).eval (2 ^ (9 * N) : ℤ) = -∑ p ∈ p2J_shellBoxes N,
        p2J_omega N p.1 p.2.1 p.2.2 *
          ((p2B_normPoly (p2J_Qbox p.1 p.2.1 p.2.2) m).map
            (evalRingHom (2 ^ (9 * N) : ℤ))).coeff m := by
  constructor
  · have h := congrArg (fun P : ℤ[X] ↦ P.eval (2 ^ (9 * N) : ℤ))
      (p2B_bulk_galois_norm_int L m m hL hm le_rfl)
    have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
    rw [coeff_map, coe_evalRingHom]
    simp only [eval_neg, eval_mul, eval_pow, eval_natCast] at h
    rw [h]
    push_cast
    rw [mul_neg, neg_neg, inv_mul_cancel_left₀ hL0]
  · rw [p2J_shell N m hm hmN, eval_neg, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [eval_mul, eval_intCast, p2B_eval_cyclo _ (p2J_Qbox_coeff_zero _ _ _) m hm]
    rfl

/-- **"The normalization by `V` is exact, since (eq:logarithmic-recursion) gives integer
coefficients on every box and the weights are integers."** In `ℤ[y]`,
`[t^m] 𝒞_m[Q_V] = V Σ_{a ≤ b ≤ c} ω_{abc} [t^m] 𝒞_m[Q_{abc}]`; after the evaluation at
`M = 2^{9N}` (or at any integer) `V` divides `[t^m] 𝒞_m[Q_V](t, M)` in `ℤ`, and the quotient is the
integer `Σ ω_{abc} [t^m] 𝒞_m[Q_{abc}](t, M)`. -/
theorem p2J_shell_exact (N m L : ℕ) [NeZero L] (hm : 1 ≤ m) (hmN : m ≤ N) (hL : 2 * m < L) :
    (p2B_normPoly (exAH_Q L) m).coeff m = (L : ℤ[X]) ^ 3 * ∑ p ∈ p2J_shellBoxes N,
        (p2J_omega N p.1 p.2.1 p.2.2 : ℤ[X]) *
          (p2B_normPoly (p2J_Qbox p.1 p.2.1 p.2.2) m).coeff m ∧
      ∀ M : ℤ, ((p2B_normPoly (exAH_Q L) m).map (evalRingHom M)).coeff m =
        (L : ℤ) ^ 3 * ∑ p ∈ p2J_shellBoxes N, p2J_omega N p.1 p.2.1 p.2.2 *
          ((p2B_normPoly (p2J_Qbox p.1 p.2.1 p.2.2) m).map (evalRingHom M)).coeff m := by
  have h : (p2B_normPoly (exAH_Q L) m).coeff m = (L : ℤ[X]) ^ 3 * ∑ p ∈ p2J_shellBoxes N,
      (p2J_omega N p.1 p.2.1 p.2.2 : ℤ[X]) *
        (p2B_normPoly (p2J_Qbox p.1 p.2.1 p.2.2) m).coeff m := by
    have hc : ∀ a b c, (p2B_normPoly (p2J_Qbox a b c) m).coeff m = p2B_H (p2J_Qbox a b c) m :=
      fun a b c ↦ p2B_normPoly_coeff _ (p2J_Qbox_coeff_zero a b c) m hm
    simp only [hc]
    rw [p2B_bulk_galois_norm_int L m m hL hm le_rfl, p2J_shell N m hm hmN, mul_neg, neg_neg]
  refine ⟨h, fun M ↦ ?_⟩
  rw [coeff_map, h, map_mul, map_pow, map_natCast, map_sum]
  simp only [map_mul, map_intCast, coeff_map, Int.cast_id]

end Ising3D
