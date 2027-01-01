import Ising.PaperII.Arithmetic.IsotropicCoefficients.Glue

set_option autoImplicit false

/-!
# Paper II, stage P2O: the Mayer function and the height of `C_n^{(4)}(𝐲)` on the unit torus

Source: Appendix H of the paper, l.109-145 (`appendices/H-four-dimensional-model.tex`).

* The Mayer function of the lattice-gas representation (`p2O_mayer_spec`, `p2O_lattice_gas`), the
  bound `|1 + f| ≤ 1` and the sum over a leaf (`p2O_leaf_sum`, `p2O_leaf_four`), H.11.
* The tree-graph bound for `G_m^{(d)}` with one weight per axis (`p2O_treebound`) and
  `|G_m^{(4)}| ≤ 51^{m-1}` on the unit torus (`p2O_G_circle`), H.12.
* (eq:four-raw-height) (`p2O_raw_height`), H.13.
* The coefficient array (`p2O_C_expansion`), H.10, and `|a^A_{n,𝐤}| < 54^n < 2^{8n}`
  (`p2O_arr_height`), H.14. Cauchy's estimate in four variables is obtained from the estimate in one
  variable for the Kronecker substitution `P(X, X^b, X^{b²}, X^{b³})`, whose coefficients are those
  of `P` (`p2O_kron_coeff`).

Every statement that does not contain an explicit constant is proved in dimension `d`.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

variable {d : ℕ}

/-! ### The Mayer function (H.11) -/

/-- (Appendix H l.119-122) The Mayer function "is `-1` when the two particles occupy the same
vertex, `y_i⁻¹ - 1` for nearest neighbours in direction `i`, and zero otherwise", on every torus
with side lengths at least three. -/
theorem p2O_mayer_spec (N : Fin d → ℕ) (hN : ∀ i, 3 ≤ N i) {F : Type*} [Field F] (y : Fin d → F) :
    (∀ x, p2O_mayer N y s(x, x) = -1) ∧
      (∀ x i, p2O_mayer N y s(x, x + p2N_tu N i) = (y i)⁻¹ - 1) ∧
      ∀ x x', x ≠ x' → (∀ i, x' ≠ x + p2N_tu N i ∧ x ≠ x' + p2N_tu N i) →
        p2O_mayer N y s(x, x') = 0 := by
  obtain ⟨hinj, hopp⟩ := p2G_torus_steps N hN
  have hne : ∀ i, p2N_tu N i ≠ 0 := fun i h ↦ hopp i i (by
    change p2N_tu N i + p2N_tu N i = 0
    rw [h, add_zero])
  refine ⟨fun x ↦ ?_, fun x i ↦ ?_, fun x x' hx h ↦ ?_⟩
  · simp [p2O_mayer]
  · have h1 : x ≠ x + p2N_tu N i := fun h ↦ hne i (by simpa using h.symm)
    have h2 : (p2G_stepGraph (p2N_tu N)).Adj x (x + p2N_tu N i) := ⟨h1, i, Or.inl rfl⟩
    have h3 : p2G_stepW (p2N_tu N) (fun i ↦ (y i)⁻¹) s(x, x + p2N_tu N i) = (y i)⁻¹ :=
      p2G_stepW_step (p2N_tu N) hinj hopp _ x i
    simp only [p2O_mayer, Sym2.mk_isDiag_iff, h1, SimpleGraph.mem_edgeSet, h2, h3, ↓reduceIte]
  · have h2 : ¬(p2G_stepGraph (p2N_tu N)).Adj x x' := by
      rintro ⟨-, i, h3 | h3⟩
      · exact (h i).1 h3
      · exact (h i).2 h3
    simp only [p2O_mayer, Sym2.mk_isDiag_iff, hx, SimpleGraph.mem_edgeSet, h2, ↓reduceIte]

/-- The pair Boltzmann factor `1 + f`: `0` on the diagonal, the product of the weights `y_i⁻¹` on an
edge, `1` otherwise. -/
theorem p2O_one_add_mayer (N : Fin d → ℕ) {F : Type*} [Field F] (y : Fin d → F)
    (e : Sym2 (p2A_TorusSite N)) :
    1 + p2O_mayer N y e = open Classical in
      if e.IsDiag then 0
      else if e ∈ (p2G_stepGraph (p2N_tu N)).edgeSet then
        p2G_stepW (p2N_tu N) (fun i ↦ (y i)⁻¹) e
      else 1 := by
  rw [p2O_mayer]
  split_ifs <;> ring

/-- `e_i(S)` counts the bonds of `S` in direction `i`. -/
theorem p2O_ei_eq {H : Type*} [AddCommGroup H] [DecidableEq H] (u : Fin d → H) (S : Finset H)
    (i : Fin d) : p2N_ei u S i = ((p2G_stepBonds u S).filter fun b ↦ b.2 = i).card := by
  rw [p2N_ei]
  refine Finset.card_nbij' (fun x ↦ (x, i)) Prod.fst ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, p2G_mem_stepBonds]
    exact ⟨hx, rfl⟩
  · rintro ⟨x, j⟩ hx
    rw [Finset.mem_coe, Finset.mem_filter, p2G_mem_stepBonds] at hx
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hx
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1, h2⟩)
  · exact fun _ _ ↦ rfl
  · rintro ⟨x, j⟩ hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact Prod.ext rfl hx.2.symm

/-- The weight of a set of minus spins in the lattice-gas form: `∏_i y_i^{p_i(S)} = Y^{|S|} ∏_{pairs
of S} (1 + f)`. -/
theorem p2O_weight (N : Fin d → ℕ) (hN : ∀ i, 3 ≤ N i) {F : Type*} [Field F] (y : Fin d → F)
    (hy : ∀ i, y i ≠ 0) (S : Finset (p2A_TorusSite N)) :
    ∏ i, y i ^ p2N_pi (p2N_tu N) S i =
      (∏ i, y i) ^ S.card * ∏ e ∈ blockEq_expf_pairs S, (1 + p2O_mayer N y e) := by
  classical
  obtain ⟨hinj, hopp⟩ := p2G_torus_steps N hN
  have hne : ∀ i, p2N_tu N i ≠ 0 := fun i h ↦ hopp i i (by
    change p2N_tu N i + p2N_tu N i = 0
    rw [h, add_zero])
  have h1 := p2G_dir_term (p2N_tu N) S (1 : F) y (fun i ↦ (y i)⁻¹)
    fun i ↦ mul_inv_cancel₀ (hy i)
  rw [one_pow, one_mul] at h1
  simp only [p2N_pi, p2O_ei_eq]
  rw [h1, Finset.prod_const, one_mul, p2G_stepBonds_prod (p2N_tu N) hne (fun i ↦ (y i)⁻¹) S]
  congr 1
  have h2 : p2G_edges (p2G_stepGraph (p2N_tu N)) S =
      (blockEq_expf_pairs S).filter fun e ↦ e ∈ (p2G_stepGraph (p2N_tu N)).edgeSet := by
    ext e
    rw [p2G_edges, blockEq_expf_pairs, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    exact (p2G_stepGraph (p2N_tu N)).not_isDiag_of_mem_edgeSet h.2
  rw [h2, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [blockEq_expf_pairs, Finset.mem_filter] at he
  rw [p2O_one_add_mayer]
  simp only [he.2, ↓reduceIte]

/-- (Appendix H l.118-122) "In the lattice-gas representation the activity is `z = t Y`": the torus
polynomial `Q_V^{(d)}(t, 𝐲)` is the lattice-gas partition function with the pair Boltzmann factors
`1 + f`, evaluated at the activity `t Y_d`. -/
theorem p2O_lattice_gas (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 3 ≤ N i) {F : Type*}
    [Field F] (y : Fin d → F) (hy : ∀ i, y i ≠ 0) :
    (p2N_QT N X fun i ↦ C (y i)) =
      (p2K_Qpair (p2O_mayer N y)).comp (C (∏ i, y i) * X) := by
  rw [p2N_QT, p2N_Q, Finset.powerset_univ, p2K_Qpair, ← coe_compRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h := congrArg C (p2O_weight N hN y hy S)
  rw [map_prod, map_mul, map_pow] at h
  simp only [map_pow] at h
  rw [h, coe_compRingHom_apply, monomial_comp, mul_pow]
  ring

/-- **The sum over a leaf** (Appendix H l.122-131), in dimension `d` and for `|y_i| ≥ 1`: "the
factors `1 + f` in the tree-graph identity have modulus at most one", and "summing the absolute
value of the Mayer function over the lattice vertex assigned to a leaf gives `1 + 2 Σ_i |y_i⁻¹ -
1|`". -/
theorem p2O_leaf_sum (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 3 ≤ N i) (y : Fin d → ℂ)
    (hy : ∀ i, 1 ≤ ‖y i‖) :
    (∀ e, ‖1 + p2O_mayer N y e‖ ≤ 1) ∧
      ∀ x, ∑ x', ‖p2O_mayer N y s(x, x')‖ = 1 + 2 * ∑ i, ‖(y i)⁻¹ - 1‖ := by
  classical
  obtain ⟨hinj, hopp⟩ := p2G_torus_steps N hN
  have hne : ∀ i, p2N_tu N i ≠ 0 := fun i h ↦ hopp i i (by
    change p2N_tu N i + p2N_tu N i = 0
    rw [h, add_zero])
  obtain ⟨hs1, hs2, hs3⟩ := p2O_mayer_spec N hN y
  constructor
  · intro e
    induction e using Sym2.ind with
    | _ x x' =>
      by_cases hx : x = x'
      · subst hx
        rw [hs1]
        simp
      by_cases h : ∀ i, x' ≠ x + p2N_tu N i ∧ x ≠ x' + p2N_tu N i
      · rw [hs3 x x' hx h]
        simp
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hi' : x' = x + p2N_tu N i ∨ x = x' + p2N_tu N i := by tauto
      have h1 : p2O_mayer N y s(x, x') = (y i)⁻¹ - 1 := by
        rcases hi' with rfl | rfl
        · exact hs2 x i
        · rw [Sym2.eq_swap]
          exact hs2 x' i
      rw [h1, add_sub_cancel, norm_inv]
      exact inv_le_one_of_one_le₀ (hy i)
  · intro x
    -- the vertices other than `x ± e_i` contribute only on the diagonal
    have h1 : ∀ x', ‖p2O_mayer N y s(x, x')‖ = (if x' = x then 1 else 0) +
        ∑ i, ((if x' = x + p2N_tu N i then ‖(y i)⁻¹ - 1‖ else 0) +
          if x' = x - p2N_tu N i then ‖(y i)⁻¹ - 1‖ else 0) := by
      intro x'
      by_cases hx : x' = x
      · subst hx
        have h2 : ∀ i, ¬x' = x' + p2N_tu N i := fun i h ↦ hne i (by simpa using h.symm)
        have h3 : ∀ i, ¬x' = x' - p2N_tu N i := fun i h ↦ hne i (by simpa using h.symm)
        rw [hs1]
        simp [h2, h3]
      by_cases h : ∀ i, x' ≠ x + p2N_tu N i ∧ x ≠ x' + p2N_tu N i
      · have h3 : ∀ i, ¬x' = x - p2N_tu N i := fun i h4 ↦ (h i).2 (by rw [h4, sub_add_cancel])
        rw [hs3 x x' (Ne.symm hx) h]
        simp [hx, fun i ↦ (h i).1, h3]
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hi' : x' = x + p2N_tu N i ∨ x' = x - p2N_tu N i := by
        by_cases h4 : x' = x + p2N_tu N i
        · exact Or.inl h4
        · exact Or.inr (by rw [hi h4, add_sub_cancel_right])
      rcases hi' with rfl | rfl
      · have h5 : ∀ j, (x + p2N_tu N i = x + p2N_tu N j) ↔ i = j := fun j ↦
          ⟨fun h ↦ hinj (add_left_cancel h), fun h ↦ by rw [h]⟩
        have h6 : ∀ j, ¬x + p2N_tu N i = x - p2N_tu N j := fun j h ↦ hopp i j (by
          have h7 : x + (p2N_tu N i + p2N_tu N j) = x + 0 := by
            rw [← add_assoc, h, sub_add_cancel, add_zero]
          exact add_left_cancel h7)
        rw [hs2]
        simp [hx, h5, h6]
      · have h5 : ∀ j, (x - p2N_tu N i = x - p2N_tu N j) ↔ i = j := fun j ↦
          ⟨fun h ↦ hinj (sub_right_injective h), fun h ↦ by rw [h]⟩
        have h6 : ∀ j, ¬x - p2N_tu N i = x + p2N_tu N j := fun j h ↦ hopp i j (by
          have h7 : x + (p2N_tu N i + p2N_tu N j) = x + 0 := by
            rw [add_comm (p2N_tu N i), ← add_assoc, ← h, sub_add_cancel, add_zero]
          exact add_left_cancel h7)
        have h7 : p2O_mayer N y s(x, x - p2N_tu N i) = (y i)⁻¹ - 1 := by
          have h8 := hs2 (x - p2N_tu N i) i
          rwa [sub_add_cancel, Sym2.eq_swap] at h8
        rw [h7]
        simp [hx, h5, h6]
    rw [Finset.sum_congr rfl fun x' _ ↦ h1 x', Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- (Appendix H l.122-131), `d = 4`: for `𝐲` on the complex unit torus the factors `1 + f` have
modulus at most one, and the sum over a leaf is `1 + 2 Σ_{i=1}^4 |y_i⁻¹ - 1| ≤ 17`. -/
theorem p2O_leaf_four (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 3 ≤ N i) (y : Fin 4 → ℂ)
    (hy : ∀ i, ‖y i‖ = 1) :
    (∀ e, ‖1 + p2O_mayer N y e‖ ≤ 1) ∧
      (∀ x, ∑ x', ‖p2O_mayer N y s(x, x')‖ = 1 + 2 * ∑ i, ‖(y i)⁻¹ - 1‖) ∧
      1 + 2 * ∑ i, ‖(y i)⁻¹ - 1‖ ≤ 17 := by
  obtain ⟨h1, h2⟩ := p2O_leaf_sum N hN y fun i ↦ (hy i).ge
  refine ⟨h1, h2, ?_⟩
  have h3 : ∀ i ∈ Finset.univ, ‖(y i)⁻¹ - 1‖ ≤ 2 := fun i _ ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, hy i]
    norm_num
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h4
  norm_num at h4 ⊢
  linarith

/-! ### The tree-graph bound for `G_m^{(d)}` (H.12) -/

/-- The value of an integer polynomial at `𝐲` commutes with ring homomorphisms. -/
theorem p2O_ev_hom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (y : Fin d → A)
    (P : MvPolynomial (Fin d) ℤ) : f (p2N_ev y P) = p2N_ev (fun i ↦ f (y i)) P := by
  rw [p2N_ev, MvPolynomial.map_aeval, p2N_ev, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

/-- The value of an integer polynomial at a variable. -/
theorem p2O_ev_X {A : Type*} [CommRing A] (y : Fin d → A) (i : Fin d) :
    p2N_ev y (MvPolynomial.X i) = y i := MvPolynomial.aeval_X y i

/-- Evaluation after a substitution. -/
theorem p2O_ev_ev {d' : ℕ} {A : Type*} [CommRing A] (y : Fin d' → A)
    (Y : Fin d → MvPolynomial (Fin d') ℤ) (P : MvPolynomial (Fin d) ℤ) :
    p2N_ev y (p2N_ev Y P) = p2N_ev (fun i ↦ p2N_ev y (Y i)) P :=
  p2O_ev_hom (MvPolynomial.aeval y : MvPolynomial (Fin d') ℤ →ₐ[ℤ] A).toRingHom Y P

/-- The value at `y = z` of the specialization `y_1 = ⋯ = y_d = y`. -/
theorem p2O_aeval_diag {A : Type*} [CommRing A] (z : A) (P : MvPolynomial (Fin d) ℤ) :
    aeval z (p2N_ev (fun _ : Fin d ↦ (X : ℤ[X])) P) = p2N_ev (fun _ : Fin d ↦ z) P := by
  have h := p2O_ev_hom (aeval z : ℤ[X] →ₐ[ℤ] A).toRingHom (fun _ : Fin d ↦ (X : ℤ[X])) P
  refine h.trans ?_
  congr 2
  funext _
  exact aeval_X z

/-- The polynomial `Q^{(d)}` of a finite part of a lattice commutes with ring homomorphisms. -/
theorem p2O_Q_map {H : Type*} [AddCommGroup H] [DecidableEq H] (u : Fin d → H) (W : Finset H)
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (y : Fin d → R) :
    f (p2N_Q u W t y) = p2N_Q u W (f t) fun i ↦ f (y i) := by
  simp only [p2N_Q, map_sum, map_mul, map_pow, map_prod]

/-- The value of the torus polynomial at `𝐲 ∈ A^d`. -/
theorem p2O_QTX_map (N : Fin d → ℕ) [∀ i, NeZero (N i)] {A : Type*} [CommRing A] (y : Fin d → A) :
    (p2N_QTX N).map (MvPolynomial.aeval y : MvPolynomial (Fin d) ℤ →ₐ[ℤ] A).toRingHom =
      p2N_QT N X fun i ↦ C (y i) := by
  rw [← coe_mapRingHom, p2N_QTX, p2N_QT, p2O_Q_map, p2N_QT]
  simp

/-- `Q_V^{(d)} ∈ ℤ[𝐲][t]` has constant term one. -/
theorem p2O_QTX_coeff_zero (N : Fin d → ℕ) [∀ i, NeZero (N i)] : (p2N_QTX N).coeff 0 = 1 :=
  (p2O_glue_reciprocal N fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℤ)).2.1

/-- `H_m[Q_V](𝐲)` is `H_m` of the polynomial with the values `𝐲`. -/
theorem p2O_H_eval (N : Fin d → ℕ) [∀ i, NeZero (N i)] {A : Type*} [CommRing A] (y : Fin d → A)
    (m : ℕ) : p2N_ev y (p2B_H (p2N_QTX N) m) = p2B_H (p2N_QT N X fun i ↦ C (y i)) m := by
  rw [← p2O_QTX_map, p2B_H_map _ _ (p2O_QTX_coeff_zero N)]
  rfl

/-- **The tree-graph bound with one weight per axis** (Appendix H l.123-134, with Lemma `lem:tree`
of Appendix B): for `|y_i| ≥ 1` and `m ≥ 1`, `|G_m^{(d)}(𝐲)| ≤ |Y_d|^m (m^{m-2}/(m-1)!) (1 + 2 Σ_i
|y_i⁻¹ - 1|)^{m-1}` (`m^{m-2}` is read as `1` for `m = 1`). -/
theorem p2O_treebound (y : Fin d → ℂ) (hy : ∀ i, 1 ≤ ‖y i‖) (m : ℕ) (hm : 1 ≤ m) :
    ‖p2N_ev y (p2N_G d m)‖ ≤ (∏ i, ‖y i‖) ^ m * ((m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ)) *
      (1 + 2 * ∑ i, ‖(y i)⁻¹ - 1‖) ^ (m - 1) := by
  set N : Fin d → ℕ := fun _ ↦ 2 * m + 1 with hNdef
  have hN3 : ∀ i, 3 ≤ N i := fun i ↦ by rw [hNdef]; dsimp only; omega
  have hy0 : ∀ i, y i ≠ 0 := fun i h ↦ by
    have := hy i
    rw [h, norm_zero] at this
    linarith
  obtain ⟨hf1, hf2⟩ := p2O_leaf_sum N hN3 y hy
  set D : ℝ := 1 + 2 * ∑ i, ‖(y i)⁻¹ - 1‖ with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 := p2K_connSum_norm_le (p2O_mayer N y) hf1 D hD0 (fun i ↦ (hf2 i).le) m hm
  have h2 := p2K_H_connected (p2O_mayer N y) (p2O_mayer_spec N hN3 y).1 m hm
  have h3 := congrArg (p2N_ev y) (p2O_glue_G N m hm fun i ↦ by rw [hNdef]; dsimp only; omega)
  rw [p2O_H_eval, p2O_lattice_gas N hN3 y hy0,
    p2B_H_comp_C_mul_X _ (p2K_Qpair_coeff_zero _), h2, p2N_ev, map_neg, map_mul,
    map_natCast] at h3
  have hcard : Fintype.card (p2A_TorusSite N) = ∏ i, N i := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)
  have hV : (0 : ℝ) < ((∏ i, N i : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Finset.prod_pos fun i _ ↦ by have := hN3 i; omega)
  have h4 := congrArg norm h3
  rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_natCast, norm_smul] at h4
  have h5 : ‖((m - 1).factorial : ℚ)⁻¹‖ = ((m - 1).factorial : ℝ)⁻¹ := by
    rw [norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]
  rw [h5] at h4
  rw [hcard] at h1
  have hY : 0 ≤ (∏ i, ‖y i‖) ^ m := by positivity
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hV
  rw [← h4]
  calc (∏ i, ‖y i‖) ^ m * (((m - 1).factorial : ℝ)⁻¹ *
        ‖p2K_connSum (p2O_mayer N y) Finset.univ m‖)
      ≤ (∏ i, ‖y i‖) ^ m * (((m - 1).factorial : ℝ)⁻¹ *
        (((∏ i, N i : ℕ) : ℝ) * (m : ℝ) ^ (m - 2) * D ^ (m - 1))) := by gcongr
    _ = ((∏ i, N i : ℕ) : ℝ) * ((∏ i, ‖y i‖) ^ m * ((m : ℝ) ^ (m - 2) /
          ((m - 1).factorial : ℝ)) * D ^ (m - 1)) := by
        rw [div_eq_mul_inv]
        ring

/-- (Appendix H l.132-134) `m^{m-2}/(m-1)! ≤ 3^{m-1}`, "the tree-graph inequality gives
`|G_m^{(4)}(𝐲)| ≤ 51^{m-1}`" when all `|y_i| = 1`, `m ≥ 1`. -/
theorem p2O_G_circle (y : Fin 4 → ℂ) (hy : ∀ i, ‖y i‖ = 1) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) ≤ 3 ^ (m - 1) ∧
      ‖p2N_ev y (p2N_G 4 m)‖ ≤ 51 ^ (m - 1) := by
  have h1 : (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) ≤ 3 ^ (m - 1) :=
    (p2K_tree_constants m hm).2.2.2.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  refine ⟨h1, (p2O_treebound y (fun i ↦ (hy i).ge) m hm).trans ?_⟩
  have h2 := (p2O_leaf_four (fun _ ↦ 3) (fun _ ↦ le_rfl) y hy).2.2
  rw [Finset.prod_congr rfl fun i _ ↦ hy i, Finset.prod_const_one, one_pow, one_mul]
  calc (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * (1 + 2 * ∑ i, ‖(y i)⁻¹ - 1‖) ^ (m - 1)
      ≤ 3 ^ (m - 1) * 17 ^ (m - 1) := by gcongr
    _ = 51 ^ (m - 1) := by
        rw [← mul_pow]
        norm_num

/-! ### (eq:four-raw-height) (H.13) -/

/-- The moment transform (eq:directional-C) at a point of a field of characteristic zero. -/
theorem p2O_C_moment {A : Type*} [Field A] [CharZero A] (y : Fin d → A) (n : ℕ) (hn : 1 ≤ n) :
    p2N_ev y (p2N_C d n) = (Nat.centralBinom n : A) / 2 +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : A) * p2N_ev y (p2N_G d m) := by
  rw [p2N_C, p2D_fwd, p2N_ev, map_add, map_natCast, map_sum]
  congr 1
  · obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
    rw [hk, Nat.mul_div_cancel_left k (by norm_num), Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (two_ne_zero)]
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, map_natCast]

/-- "Completing the binomial sum" (Appendix H l.134-142): for `x > 0`, `½ binom(2n, n) + Σ_{m=1}^n
binom(2n, n+m) x^m < Σ_{m=-n}^n binom(2n, n+m) x^m = (x + 2 + x⁻¹)^n`. The bilateral sum runs over
`j = n + m`, `0 ≤ j ≤ 2n`. -/
theorem p2O_bilateral_lt (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (Nat.choose (2 * n) n : ℝ) / 2 +
          ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m <
        ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * x ^ ((j : ℤ) - n) ∧
      ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * x ^ ((j : ℤ) - n) =
        (x + 2 + x⁻¹) ^ n := by
  refine ⟨?_, (p2K_bilateral n x hx.ne').1.trans (p2K_bilateral n x hx.ne').2⟩
  -- the terms `j ≥ n` of the bilateral sum already dominate
  have h1 : ∑ m ∈ Finset.Icc 0 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m ≤
      ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * x ^ ((j : ℤ) - n) := by
    have h2 : ∑ m ∈ Finset.Icc 0 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m =
        ∑ j ∈ (Finset.Icc 0 n).image (fun m ↦ n + m),
          (Nat.choose (2 * n) j : ℝ) * x ^ ((j : ℤ) - n) := by
      rw [Finset.sum_image fun a _ b _ h ↦ by simpa using h]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.cast_add, add_sub_cancel_left, zpow_natCast]
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by positivity
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  have h3 : ∑ m ∈ Finset.Icc 0 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m =
      (Nat.choose (2 * n) n : ℝ) +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp only [add_zero, pow_zero, mul_one]
    rfl
  have h4 : (0 : ℝ) < (Nat.choose (2 * n) n : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  linarith

/-- **(eq:four-raw-height)**: for `n ≥ 1` and all `|y_i| = 1`,
`|C_n^{(4)}(𝐲)| ≤ ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) 51^m < Σ_{m=-n}^n binom(2n, n+m) 51^m =
(51 + 2 + 51⁻¹)^n < 54^n`. The middle sum runs over `j = n + m`, `0 ≤ j ≤ 2n`. -/
theorem p2O_raw_height (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : Fin 4 → ℂ, (∀ i, ‖y i‖ = 1) → ‖p2N_ev y (p2N_C 4 n)‖ ≤ (Nat.choose (2 * n) n : ℝ) / 2 +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * 51 ^ m) ∧
      (Nat.choose (2 * n) n : ℝ) / 2 +
          ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * 51 ^ m <
        ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * 51 ^ ((j : ℤ) - n) ∧
      ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * 51 ^ ((j : ℤ) - n) =
        (51 + 2 + 51⁻¹) ^ n ∧
      (51 + 2 + 51⁻¹ : ℝ) ^ n < 54 ^ n := by
  refine ⟨fun y hy ↦ ?_, ?_, ?_, ?_⟩
  · rw [p2O_C_moment y n hn]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat, Nat.centralBinom]
    · refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [norm_mul, Complex.norm_natCast]
      have h1 := (p2O_G_circle y hy m (Finset.mem_Icc.1 hm).1).2
      have h2 : (51 : ℝ) ^ (m - 1) ≤ 51 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
      exact h1.trans h2
  · exact (p2O_bilateral_lt n 51 (by norm_num)).1
  · exact (p2O_bilateral_lt n 51 (by norm_num)).2
  · exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- `|C_n^{(4)}(𝐲)| < 54^n` on the unit torus, with the constant `(51 + 2 + 51⁻¹)^n`. -/
theorem p2O_C_norm_lt (n : ℕ) (hn : 1 ≤ n) (y : Fin 4 → ℂ) (hy : ∀ i, ‖y i‖ = 1) :
    ‖p2N_ev y (p2N_C 4 n)‖ < (51 + 2 + 51⁻¹) ^ n := by
  obtain ⟨h1, h2, h3, -⟩ := p2O_raw_height n hn
  exact (h1 y hy).trans_lt (h2.trans_eq h3)

/-! ### The array `a^A_{n,𝐤}` (H.10) -/

/-- A polynomial in `y_1, …, y_d` of degree at most `n` in each variable is the sum of its monomials
with exponents in `{0, …, n}^d`. -/
theorem p2O_sum_coeff (P : MvPolynomial (Fin d) ℤ) (n : ℕ) (hP : ∀ i, P.degreeOf i ≤ n) :
    (∀ k : Fin d → ℕ, (∃ i, n < k i) → P.coeff (Finsupp.equivFunOnFinite.symm k) = 0) ∧
      P = ∑ k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1),
        MvPolynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm k)) *
          ∏ i, MvPolynomial.X i ^ k i := by
  classical
  have h0 : ∀ k : Fin d → ℕ, (∃ i, n < k i) →
      P.coeff (Finsupp.equivFunOnFinite.symm k) = 0 := by
    rintro k ⟨i, hi⟩
    refine MvPolynomial.notMem_support_iff.1 fun h ↦ ?_
    have h1 := MvPolynomial.degreeOf_le_iff.1 (hP i) _ h
    rw [Finsupp.equivFunOnFinite_symm_apply_apply] at h1
    omega
  refine ⟨h0, ?_⟩
  have h1 : ∀ k : Fin d → ℕ, (MvPolynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm k)) *
      ∏ i, MvPolynomial.X i ^ k i : MvPolynomial (Fin d) ℤ) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
          (P.coeff (Finsupp.equivFunOnFinite.symm k)) := by
    intro k
    rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rfl
  simp only [h1]
  ext s
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : ∀ i, s i ≤ n
  · rw [Finset.sum_eq_single (s : Fin d → ℕ)]
    · simp
    · intro k _ hk
      refine ite_eq_right fun h ↦ hk ?_
      rw [← h]
      rfl
    · intro h
      exact absurd (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (by have := hs i; omega)) h
  · push Not at hs
    have h2 := h0 s hs
    rw [Finsupp.equivFunOnFinite_symm_coe] at h2
    rw [h2, Finset.sum_eq_zero]
    intro k hk
    refine ite_eq_right fun h ↦ ?_
    obtain ⟨i, hi⟩ := hs
    have h3 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)
    rw [← h, Finsupp.equivFunOnFinite_symm_apply_apply] at hi
    omega

/-- **(Appendix H l.112-117)** `C_n^{(d)}(𝐲) = Σ_{0 ≤ k_1, …, k_d ≤ n} a^{A,d}_{n,𝐤} 𝐲^𝐤` in `ℤ[𝐲]`
(the paper has `d = 4`); the coefficients with an exponent larger than `n` vanish. -/
theorem p2O_C_expansion (d n : ℕ) :
    (∀ k : Fin d → ℕ, (∃ i, n < k i) → p2O_arr d n k = 0) ∧
      p2N_C d n = ∑ k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1),
        MvPolynomial.C (p2O_arr d n k) * ∏ i, MvPolynomial.X i ^ k i :=
  p2O_sum_coeff _ n fun i ↦ p2O_glue_degree i n

/-- The same expansion at a point `𝐲` of a commutative ring. -/
theorem p2O_C_expansion_eval (n : ℕ) {A : Type*} [CommRing A] (y : Fin d → A) :
    p2N_ev y (p2N_C d n) = ∑ k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1),
      (p2O_arr d n k : A) * ∏ i, y i ^ k i := by
  conv_lhs => rw [(p2O_C_expansion d n).2]
  rw [p2N_ev, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_prod, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  simp only [map_pow, MvPolynomial.aeval_X]

/-! ### The Kronecker substitution and Cauchy's estimate (H.14) -/

/-- The index `j(𝐤)` in the next dimension: `j(k_1, 𝐤') = k_1 + b j(𝐤')`. -/
theorem p2O_idx_succ (b : ℕ) (k : Fin (d + 1) → ℕ) :
    p2O_idx b k = k 0 + b * p2O_idx b fun i ↦ k i.succ := by
  rw [p2O_idx, Fin.sum_univ_succ, p2O_idx, Finset.mul_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.val_succ, pow_succ]
      ring

/-- (Appendix H l.150-152) "Since `0 ≤ k_i ≤ n ≤ N`, distinct monomials give distinct powers": the
index `j(𝐤) = Σ_i b^{i-1} k_i` is injective on the vectors with entries `k_i < b`. -/
theorem p2O_idx_injective (b : ℕ) (k k' : Fin d → ℕ) (hk : ∀ i, k i < b) (hk' : ∀ i, k' i < b)
    (h : p2O_idx b k = p2O_idx b k') : k = k' := by
  induction d with
  | zero => exact funext fun i ↦ i.elim0
  | succ d ih =>
    rw [p2O_idx_succ, p2O_idx_succ] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hk 0)
    have h0 : k 0 = k' 0 := by
      have h1 := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hk 0), Nat.mod_eq_of_lt (hk' 0)] using h1
    have h2 : p2O_idx b (fun i ↦ k i.succ) = p2O_idx b fun i ↦ k' i.succ := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have h3 := ih _ _ (fun i ↦ hk i.succ) (fun i ↦ hk' i.succ) h2
    funext i
    refine Fin.cases h0 (fun i ↦ ?_) i
    exact congrFun h3 i

/-- The Kronecker substitution of a polynomial of degree at most `n` in each variable:
`P(X, X^b, …) = Σ_𝐤 p_𝐤 X^{j(𝐤)}`. -/
theorem p2O_kron_eq (b : ℕ) (P : MvPolynomial (Fin d) ℤ) (n : ℕ) (hP : ∀ i, P.degreeOf i ≤ n) :
    p2O_kron b P = ∑ k ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1),
      C (P.coeff (Finsupp.equivFunOnFinite.symm k)) * X ^ p2O_idx b k := by
  conv_lhs => rw [(p2O_sum_coeff P n hP).2]
  rw [p2O_kron, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_prod, MvPolynomial.aeval_C]
  simp only [map_pow, MvPolynomial.aeval_X, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- The coefficients of `P(X, X^b, X^{b²}, …)`, `b > n`, are the coefficients of `P`: at the index
`j(𝐤)` the coefficient of `𝐲^𝐤`, and zero at an index which is not of this form ("treat absent
powers as having coefficient zero"). -/
theorem p2O_kron_coeff (b : ℕ) (P : MvPolynomial (Fin d) ℤ) (n : ℕ) (hP : ∀ i, P.degreeOf i ≤ n)
    (hb : n < b) :
    (∀ k : Fin d → ℕ, (∀ i, k i ≤ n) →
      (p2O_kron b P).coeff (p2O_idx b k) = P.coeff (Finsupp.equivFunOnFinite.symm k)) ∧
      ∀ j, (∀ k : Fin d → ℕ, (∀ i, k i ≤ n) → j ≠ p2O_idx b k) → (p2O_kron b P).coeff j = 0 := by
  have hmem : ∀ k : Fin d → ℕ, k ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)) ↔
      ∀ i, k i ≤ n := fun k ↦ by
    simp [Fintype.mem_piFinset]
  rw [p2O_kron_eq b P n hP]
  constructor
  · intro k hk
    rw [finsetSum_coeff, Finset.sum_eq_single k]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro k' hk' hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
      intro h
      refine hne (p2O_idx_injective b k' k (fun i ↦ ?_) (fun i ↦ ?_) h.symm)
      · exact ((hmem k').1 hk' i).trans_lt hb
      · exact (hk i).trans_lt hb
    · exact fun h ↦ absurd ((hmem k).2 hk) h
  · intro j hj
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (hj k ((hmem k).1 hk)), mul_zero]

/-- The value of the Kronecker substitution at a point `x` of a commutative ring. -/
theorem p2O_kron_aeval (b : ℕ) (P : MvPolynomial (Fin d) ℤ) {A : Type*} [CommRing A] (x : A) :
    aeval x (p2O_kron b P) = p2N_ev (fun i : Fin d ↦ x ^ b ^ (i : ℕ)) P := by
  rw [p2O_kron, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [map_pow, aeval_X]

/-- **Cauchy's estimate in several variables** on the unit torus: if `|P(𝐲)| ≤ C` whenever all
`|y_i| = 1`, then every coefficient of `P` has modulus at most `C`. -/
theorem p2O_cauchy (P : MvPolynomial (Fin d) ℤ) (C : ℝ)
    (hC : ∀ y : Fin d → ℂ, (∀ i, ‖y i‖ = 1) → ‖p2N_ev y P‖ ≤ C) (k : Fin d → ℕ) :
    |((P.coeff (Finsupp.equivFunOnFinite.symm k) : ℤ) : ℝ)| ≤ C := by
  classical
  -- a common bound for the degrees
  obtain ⟨n, hn1, hn2⟩ : ∃ n, (∀ i, P.degreeOf i ≤ n) ∧ ∀ i, k i ≤ n := by
    refine ⟨(Finset.univ.sup fun i ↦ P.degreeOf i) + Finset.univ.sup k, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := Finset.le_sup (f := fun i ↦ P.degreeOf i) (Finset.mem_univ i)
      omega
    · have h := Finset.le_sup (f := k) (Finset.mem_univ i)
      omega
  rw [← (p2O_kron_coeff (n + 1) P n hn1 (Nat.lt_succ_self n)).1 k hn2]
  have h := exAF_cauchy_int (p2O_kron (n + 1) P) 1 C one_pos (fun z hz ↦ by
    rw [p2O_kron_aeval]
    exact hC _ fun i ↦ by rw [norm_pow, hz, one_pow]) (p2O_idx (n + 1) k)
  rwa [one_pow, div_one] at h

/-- **(Appendix H l.144-145)** "Cauchy's estimate in each variable gives `|a^A_{n,𝐤}| < 54^n <
2^{8n}`", `n ≥ 1`. -/
theorem p2O_arr_height (n : ℕ) (hn : 1 ≤ n) (k : Fin 4 → ℕ) :
    |(p2O_arr 4 n k : ℝ)| < 54 ^ n ∧ (54 : ℝ) ^ n < 2 ^ (8 * n) := by
  constructor
  · exact (p2O_cauchy (p2N_C 4 n) _ (fun y hy ↦ (p2O_C_norm_lt n hn y hy).le) k).trans_lt
      (p2O_raw_height n hn).2.2.2
  · rw [pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- The bound of `p2O_arr_height` in `ℤ`. -/
theorem p2O_arr_lt (n : ℕ) (hn : 1 ≤ n) (k : Fin 4 → ℕ) : |p2O_arr 4 n k| < 2 ^ (8 * n) := by
  have h := (p2O_arr_height n hn k).1.trans (p2O_arr_height n hn k).2
  exact_mod_cast h

end Ising3D
