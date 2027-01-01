import Ising.PaperII.Arithmetic.Locality.Lattice

set_option autoImplicit false

/-!
# Paper II, stage P2G: (eq:torus-ratio), translation invariance, and Lemma `lem:stabilize`

Source: `sections/03-galois-construction.tex`, l.545-600 and l.640-647 of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

* `p2G_transitive_euler`, `p2G_transitive_ratio`: on a finite graph whose weighted automorphisms
  act transitively on the vertices, `D P_G = |Λ| · (occupied part at o)` and
  `D P_G / P_G = |Λ| 𝓡_o/(1 + 𝓡_o)`, for every vertex `o`.
* `p2G_QVo_eq`, `p2G_torus_euler`: `Q_{V,o}` does not depend on `o`, and **`D Q_V = V Q_{V,o}`**
  in `ℤ[y][t]`, in all orders and for every torus.
* `p2G_torus_ratio`: **(eq:torus-ratio)**; `p2G_torus_H`:
  **`V⁻¹ H_m[Q_V] = [t^m] 𝓡_o/(1 + 𝓡_o)`**.
* `p2G_torus_rec`: the recursion (eq:vertex-ratio) at a vertex of the torus.
* `p2G_torus_site_ratio`, `p2G_torus_site_density`: the torus and every plus-boundary region
  containing the lattice ball of radius `m - 1` have the same ratio modulo `t^{m+1}`.
* `p2G_stabilize`: **Lemma `lem:stabilize`** as a whole.
* `p2G_dir_torus_ratio`, `p2G_dir_torus_local`: the same with one weight per axis, in any
  dimension (for Appendices G and H).
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### Vertex-transitive graphs -/

section Transitive

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {A : Type*} [CommRing A]

/-- **"Translation invariance makes the contributions of all vertices equal"** (§3 l.547-548), for
a finite graph with edge weights `w e` and activities `c_i t`: if for every vertex `v` some
permutation of the vertices that preserves adjacency, edge weights and the `c_i` maps `o` to `v`,
then `t d/dt P_G = |Λ| · (contribution with o occupied)`. -/
theorem p2G_transitive_euler (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A)
    (c : Λ → A) (o : Λ)
    (htr : ∀ v, ∃ σ : Equiv.Perm Λ, σ o = v ∧ (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
      (∀ x y, G.Adj x y → w s(σ x, σ y) = w s(x, y)) ∧ ∀ x, c (σ x) = c x) :
    X * derivative (p2G_P G (fun e ↦ C (w e)) Finset.univ (fun i ↦ X * C (c i)) : A[X]) =
      (Fintype.card Λ : A[X]) *
        p2G_occ G (fun e ↦ C (w e)) Finset.univ (fun i ↦ X * C (c i)) o := by
  have hmap : ∀ p : MvPolynomial Λ A, MvPolynomial.eval₂ C (fun _ ↦ (X : A[X])) p =
      MvPolynomial.eval₂Hom C (fun _ ↦ (X : A[X])) p := fun _ ↦ rfl
  have h1 := p2G_sum_theta (p2G_P G (fun e ↦ MvPolynomial.C (w e)) Finset.univ
    (fun i ↦ MvPolynomial.X i * MvPolynomial.C (c i)) : MvPolynomial Λ A)
  rw [Finset.sum_congr rfl fun v _ ↦ p2G_theta G w c Finset.univ v, hmap, hmap, map_sum,
    p2G_P_map, Finset.sum_congr rfl fun v _ ↦ p2G_occ_map _ G _ _ _ v] at h1
  simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
    at h1
  rw [← h1]
  have h2 : ∀ v, p2G_occ G (fun e ↦ C (w e)) Finset.univ (fun i ↦ (X : A[X]) * C (c i)) v =
      p2G_occ G (fun e ↦ C (w e)) Finset.univ (fun i ↦ (X : A[X]) * C (c i)) o := by
    intro v
    obtain ⟨σ, hσ, hadj, hw, hc⟩ := htr v
    have h3 := p2G_occ_transport G (fun e ↦ C (w e)) (fun i ↦ (X : A[X]) * C (c i)) G
      (fun e ↦ C (w e)) (fun i ↦ (X : A[X]) * C (c i)) σ Finset.univ σ.injective.injOn
      (fun x _ y _ ↦ hadj x y) (fun x _ y _ hxy ↦ congrArg C (hw x y hxy))
      (fun x _ ↦ by rw [hc x]) o (Finset.mem_univ o)
    rwa [Finset.image_univ_of_surjective σ.surjective, hσ] at h3
  rw [Finset.sum_congr rfl fun v _ ↦ h2 v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- (eq:torus-ratio) for a vertex-transitive weighted graph: `D P_G/P_G = |Λ| 𝓡_o/(1 + 𝓡_o)` in
`A⟦t⟧`, for every vertex `o`; the left side is `p2B_logDer`. -/
theorem p2G_transitive_ratio (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A)
    (c : Λ → A) (o : Λ)
    (htr : ∀ v, ∃ σ : Equiv.Perm Λ, σ o = v ∧ (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
      (∀ x y, G.Adj x y → w s(σ x, σ y) = w s(x, y)) ∧ ∀ x, c (σ x) = c x) :
    p2B_logDer (p2G_P G (fun e ↦ C (w e)) Finset.univ (fun i ↦ X * C (c i)) : A[X]) =
      (Fintype.card Λ : A⟦X⟧) *
        (p2G_ratio G (fun e ↦ PowerSeries.C (w e)) Finset.univ
            (fun i ↦ PowerSeries.X * PowerSeries.C (c i)) o *
          PowerSeries.invOfUnit (1 + p2G_ratio G (fun e ↦ PowerSeries.C (w e)) Finset.univ
            (fun i ↦ PowerSeries.X * PowerSeries.C (c i)) o) 1) := by
  have hP : ((p2G_P G (fun e ↦ C (w e)) Finset.univ (fun i ↦ X * C (c i)) : A[X]) : A⟦X⟧) =
      p2G_P G (fun e ↦ PowerSeries.C (w e)) Finset.univ
        (fun i ↦ PowerSeries.X * PowerSeries.C (c i)) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, p2G_P_map]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  have hO : ((p2G_occ G (fun e ↦ C (w e)) Finset.univ (fun i ↦ X * C (c i)) o : A[X]) : A⟦X⟧) =
      p2G_occ G (fun e ↦ PowerSeries.C (w e)) Finset.univ
        (fun i ↦ PowerSeries.X * PowerSeries.C (c i)) o := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, p2G_occ_map]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  have hcard : (((Fintype.card Λ : A[X]) : A[X]) : A⟦X⟧) = (Fintype.card Λ : A⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_natCast]
  rw [← p2G_occ_quot G _ Finset.univ _ (fun x _ ↦ by
      rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]) o (Finset.mem_univ o), p2B_logDer,
    p2G_transitive_euler G w c o htr, Polynomial.coe_mul, hP, hO, hcard, mul_assoc]

/-- The edge weights of a step graph commute with ring homomorphisms. -/
theorem p2G_stepW_map {H ι B : Type*} [AddCommGroup H] [DecidableEq H] [Fintype ι] [CommRing B]
    (f : A →+* B) (u : ι → H) (c : ι → A) (e : Sym2 H) :
    f (p2G_stepW u c e) = p2G_stepW u (fun i ↦ f (c i)) e := by
  induction e using Sym2.ind with
  | _ x y =>
    change f (∏ i, ((if y = x + u i then c i else 1) * if x = y + u i then c i else 1)) =
      ∏ i, ((if y = x + u i then f (c i) else 1) * if x = y + u i then f (c i) else 1)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_mul, apply_ite f, apply_ite f, map_one]

/-- Translations are weighted automorphisms of a step graph and act transitively: the hypothesis
of `p2G_transitive_ratio` for tori with one weight per axis and the same activity everywhere. -/
theorem p2G_step_transitive {H ι : Type*} [AddCommGroup H] [DecidableEq H] [Fintype ι]
    (u : ι → H) (c : ι → A) (l : A) (o : H) (v : H) :
    ∃ σ : Equiv.Perm H, σ o = v ∧
      (∀ x y, (p2G_stepGraph u).Adj (σ x) (σ y) ↔ (p2G_stepGraph u).Adj x y) ∧
      (∀ x y, (p2G_stepGraph u).Adj x y → p2G_stepW u c s(σ x, σ y) = p2G_stepW u c s(x, y)) ∧
      ∀ x, (fun _ : H ↦ l) (σ x) = (fun _ : H ↦ l) x := by
  have h : ∀ x y : H, ∀ i, y + (v - o) = x + (v - o) + u i ↔ y = x + u i := fun x y i ↦ by
    rw [add_right_comm, add_left_inj]
  refine ⟨Equiv.addRight (v - o), add_sub_cancel o v, fun x y ↦ ?_, fun x y _ ↦ ?_,
    fun _ ↦ rfl⟩
  · change (x + (v - o) ≠ y + (v - o) ∧ ∃ i, y + (v - o) = x + (v - o) + u i ∨
      x + (v - o) = y + (v - o) + u i) ↔ (x ≠ y ∧ ∃ i, y = x + u i ∨ x = y + u i)
    simp only [h, ne_eq, add_left_inj]
  · change (∏ i, ((if y + (v - o) = x + (v - o) + u i then c i else 1) *
      if x + (v - o) = y + (v - o) + u i then c i else 1)) =
        ∏ i, ((if y = x + u i then c i else 1) * if x = y + u i then c i else 1)
    simp only [h]

end Transitive

/-! ### The cubic torus -/

/-- `Q_{V,o}` in the notation of the library: the rooted generating polynomial of the weight
`y^{3|S| - e(S)}`. -/
theorem p2G_QVo_eq_genRoot (L : ℕ) [NeZero L] (o : InfraSite L) :
    p2G_QVo L o = exAH_genRoot (exAH_cW (infraUnit L)) Finset.univ o := by
  rw [p2G_QVo, exAH_genRoot, Finset.powerset_univ]
  rfl

/-- **Translation invariance in all orders**: the rooted polynomial `Q_{V,o}` of the torus is the
same for every root `o`. Every `L ≥ 1`. -/
theorem p2G_QVo_eq (L : ℕ) [NeZero L] (o o' : InfraSite L) : p2G_QVo L o = p2G_QVo L o' := by
  have h := exAH_genRoot_image (infraUnit L) (infraUnit L) (fun x ↦ x + (o' - o))
    (fun x d ↦ add_right_comm _ _ _) Finset.univ (add_left_injective _).injOn
    (fun x _ y _ d hd ↦ by
      rw [add_right_comm] at hd
      exact add_right_cancel hd) o (Finset.mem_univ o)
  rw [Finset.image_univ_of_surjective (add_right_surjective (o' - o)), add_sub_cancel] at h
  rw [p2G_QVo_eq_genRoot, p2G_QVo_eq_genRoot, h]

/-- **"Translation invariance gives `D Q_V = V Q_{V,o}`"** (§3 l.647), `D = t ∂_t`, `V = L³`: an
identity in `ℤ[y][t]`, for every vertex `o` and every `L ≥ 1`. -/
theorem p2G_torus_euler (L : ℕ) [NeZero L] (o : InfraSite L) :
    X * derivative (exAH_Q L) = ((L ^ 3 : ℕ) : (ℤ[X])[X]) * p2G_QVo L o := by
  rw [exAH_Q_eq_cgen, exAH_X_mul_derivative_gen,
    Finset.sum_congr rfl fun v _ ↦ (p2G_QVo_eq_genRoot L v).symm.trans (p2G_QVo_eq L v o),
    Finset.sum_const, Finset.card_univ, exAH_card_torus, nsmul_eq_mul]

/-- **(eq:torus-ratio)**: on the torus `Λ_L`, `L ≥ 3`, `V = L³`, and for any fixed vertex `o`,
`V⁻¹ DQ_V(t, y)/Q_V(t, y) = θ_o Q_V(𝐭, y)/Q_V(𝐭, y)|_{t_i = t} = 𝓡_o/(1 + 𝓡_o)` in `E⟦t⟧`,
`E = ℚ(y)`. Here `DQ_V/Q_V = p2B_logDer (p2B_QV L)`, `Q_V(𝐭, y) = p2B_QD (p2G_torusGraph L) univ`
is the polynomial (eq:vertex-fugacity) in the vertex fugacities, and `MvPolynomial.eval₂ … (fun _ ↦
X)` sets `t_i = t`. -/
theorem p2G_torus_ratio (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) :
    ((L : RatFunc ℚ) ^ 3)⁻¹ • p2B_logDer (p2B_QV L) =
        MvPolynomial.eval₂ (PowerSeries.C.comp p2B_iota) (fun _ ↦ PowerSeries.X)
            (MvPolynomial.X o *
              MvPolynomial.pderiv o (p2B_QD (p2G_torusGraph L) Finset.univ)) *
          PowerSeries.invOfUnit
            (MvPolynomial.eval₂ (PowerSeries.C.comp p2B_iota) (fun _ ↦ PowerSeries.X)
              (p2B_QD (p2G_torusGraph L) Finset.univ)) 1 ∧
      ((L : RatFunc ℚ) ^ 3)⁻¹ • p2B_logDer (p2B_QV L) =
        p2G_torusR L o * PowerSeries.invOfUnit (1 + p2G_torusR L o) 1 := by
  have hL0 : (L : RatFunc ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h1 : X * derivative (p2B_QV L) =
      C ((L : RatFunc ℚ) ^ 3) * (p2G_QVo L o).map p2B_iota := by
    have h2 := congrArg (Polynomial.map p2B_iota) (p2G_torus_euler L o)
    rw [Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map, Polynomial.map_mul,
      Polynomial.map_natCast] at h2
    rw [p2B_QV, h2]
    simp
  have h3 : ((L : RatFunc ℚ) ^ 3)⁻¹ • p2B_logDer (p2B_QV L) =
      p2G_torusR L o * PowerSeries.invOfUnit (1 + p2G_torusR L o) 1 := by
    rw [p2G_torusR, ← p2G_occ_quot _ _ Finset.univ _ (fun _ _ ↦ p2G_lam_constantCoeff) o
      (Finset.mem_univ o), p2G_torus_occ L hL, p2G_torus_P L hL, p2B_logDer, h1,
      Polynomial.coe_mul, Polynomial.coe_C, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hL0, map_one, one_mul]
  refine ⟨?_, h3⟩
  rw [h3]
  exact (p2G_theta_quot_QD (p2G_torusGraph L) Finset.univ
    (fun S _ ↦ p2G_torus_edgesIn_le L hL S) (fun _ ↦ PowerSeries.X)
    (fun _ ↦ PowerSeries.constantCoeff_X) o (Finset.mem_univ o)).symm

/-- **`V⁻¹ H_m[Q_V] = [t^m] 𝓡_o/(1 + 𝓡_o)`** (§3 l.592-595), for every `m`, every vertex `o` and
every torus `Λ_L`, `L ≥ 3`. -/
theorem p2G_torus_H (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) (m : ℕ) :
    ((L : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L) m =
      PowerSeries.coeff m (p2G_torusR L o * PowerSeries.invOfUnit (1 + p2G_torusR L o) 1) := by
  rw [← (p2G_torus_ratio L hL o).2, PowerSeries.coeff_smul, smul_eq_mul, p2B_H]

/-- The recursion (eq:vertex-ratio) at a vertex `o` of the torus `Λ_L`: for any ordering
`w_1, …, w_6` of its six neighbours (for `L ≥ 3` there are six by `p2G_torus_degree`, and an
ordering exists by `p2G_exists_enum`),
`𝓡_o = t y³ ∏_{i=1}^{6} (1 + y⁻¹ 𝓡_{w_i}^{(i)})/(1 + 𝓡_{w_i}^{(i)})`, `𝓡_{w_i}^{(i)}` the
occupation ratio on `Λ_L ∖ {o}` with the activities of `w_1, …, w_{i-1}` multiplied by `y⁻¹`. -/
theorem p2G_torus_rec (L : ℕ) [NeZero L] (o : InfraSite L)
    (nb : Fin 6 → InfraSite L) (hnb : p2G_Enum (p2G_torusGraph L) Finset.univ o nb) :
    p2G_torusR L o = p2G_lam * ∏ i : Fin 6, p2G_factor p2G_q
      (p2G_ratio (p2G_torusGraph L) (fun _ ↦ p2G_q) (Finset.univ.erase o)
        (p2G_shift (fun _ ↦ p2G_q) o nb i (fun _ ↦ p2G_lam)) (nb i)) := by
  exact p2G_ratio_rec _ _ Finset.univ _ (fun _ _ ↦ p2G_lam_constantCoeff) o (Finset.mem_univ o)
    nb hnb

/-! ### Torus and lattice -/

/-- For `L ≥ 2m` the ratio `𝓡_o` of the torus `Λ_L` and the ratio `𝓡_0` of any finite `V ⊆ ℤ³` with
plus boundary conditions that contains the lattice ball of radius `m - 1` agree modulo
`t^{m+1}`. -/
theorem p2G_torus_site_ratio (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL : 2 * m ≤ L)
    (o : InfraSite L) (V : Finset Site) (hV : exAH_ball 0 (m - 1) ⊆ V) :
    ∀ k ≤ m, PowerSeries.coeff k (p2G_torusR L o) = PowerSeries.coeff k (p2G_siteR V 0) := by
  have hV' : ∀ x : Fin 3 → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) → x ∈ V := fun x hx ↦
    hV (exAH_mem_ball.2 (by simpa using hx))
  have h := p2G_torus_ballIso (fun _ : Fin 3 ↦ L) m hm (fun _ ↦ hL)
    (fun _ ↦ p2G_q) p2G_lam V hV' o
  have h2 : p2G_BallIso p2G_siteGraph V (fun _ ↦ p2G_q) (fun _ ↦ p2G_lam) 0 (p2G_torusGraph L)
      Finset.univ (fun _ ↦ p2G_q) (fun _ ↦ p2G_lam) o (m - 1)
      (fun x i ↦ ((x i : ℤ) : ZMod L) + o i) :=
    ⟨h.bijOn, h.root, h.adj, fun _ _ _ _ _ ↦ rfl, h.act⟩
  intro k hk
  exact (p2G_ratio_local m hm _ _ V _ (fun _ _ ↦ p2G_lam_constantCoeff) 0
    (hV (exAH_self_mem_ball 0 _)) _ _ Finset.univ _ (fun _ _ ↦ p2G_lam_constantCoeff) o
    (Finset.mem_univ o) _ h2 k hk).symm

/-- The coefficient per spin on the torus from a plus-boundary region: for `1 ≤ m`, `L ≥ 2m` and a
finite `V ⊆ ℤ³` containing the lattice ball of radius `m - 1`,
`V_L⁻¹ H_m[Q_{V_L}] = [t^m] 𝓡_0/(1 + 𝓡_0) = [t^m] Q_{V,0}/Q_V`. -/
theorem p2G_torus_site_density (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL3 : 3 ≤ L)
    (hL : 2 * m ≤ L) (V : Finset Site) (hV : exAH_ball 0 (m - 1) ⊆ V) :
    ((L : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L) m =
        PowerSeries.coeff m (p2G_siteR V 0 * PowerSeries.invOfUnit (1 + p2G_siteR V 0) 1) ∧
      ((L : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L) m =
        PowerSeries.coeff m ((((exAH_QVo V 0).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) *
          PowerSeries.invOfUnit
            (((exAH_QV V).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) 1) := by
  have h : ((L : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L) m = PowerSeries.coeff m
      (p2G_siteR V 0 * PowerSeries.invOfUnit (1 + p2G_siteR V 0) 1) := by
    rw [p2G_torus_H L hL3 0 m]
    exact p2G_quot_congr m (p2G_torus_site_ratio m hm L hL 0 V hV) m le_rfl
  exact ⟨h, by rw [h, p2G_site_quot V 0 (hV (exAH_self_mem_ball 0 _))]⟩

/-- The normalized Newton sum `G_m(y) = exAE_q m` of (eq:newton) from the occupation ratio:
`G_m = -[t^m] 𝓡_o/(1 + 𝓡_o)` in `E = ℚ(y)`, for `m ≥ 1`, `L ≥ 2m`, `L ≥ 3` and any `o`. -/
theorem p2G_newton_ratio (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL3 : 3 ≤ L) (hL : 2 * m ≤ L)
    (o : InfraSite L) :
    p2B_iota (exAE_q m) =
      -PowerSeries.coeff m (p2G_torusR L o * PowerSeries.invOfUnit (1 + p2G_torusR L o) 1) := by
  have hL0 : (L : RatFunc ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hQ0 : (exAH_Q L).coeff 0 = 1 := by
    rw [exAH_Q_eq_cgen, exAH_gen_coeff_zero, exAH_cW_empty]
  rw [← p2G_torus_H L hL3 o m, p2B_QV, p2B_H_map _ _ hQ0, p2B_H_torus L m hm hL, map_neg, map_mul,
    map_pow, map_natCast, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hL0, one_mul]

universe u

/-- **Lemma `lem:stabilize` (Volume independence on the torus)**, §3 l.556-561. For `m ≥ 1`:
(a) `V⁻¹ H_m[Q_V](y)` is the same on all periodic cubes with `L > 2m`;
(b) it is determined by the induced graph at distance at most `m - 1` from `o`: for any finite
graph `G` on `W` with edge weights and activities of positive order and a vertex `v` whose ball
of radius `m - 1` is isomorphic, with edge weights and activities, to the ball of radius `m - 1`
about `o` in the torus (activities `t y³`, pair weight `y⁻¹`), the coefficient of `t^m` of
`𝓡_v/(1 + 𝓡_v)` is `V⁻¹ H_m[Q_V](y)`. -/
theorem p2G_stabilize (m : ℕ) (hm : 1 ≤ m) :
    (∀ (L L' : ℕ) [NeZero L] [NeZero L'], 2 * m < L → 2 * m < L' →
      ((L : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L) m =
        ((L' : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L') m) ∧
    ∀ (L : ℕ) [NeZero L], 2 * m < L → ∀ (o : InfraSite L) (Λ : Type u) [DecidableEq Λ]
      (G : SimpleGraph Λ) [DecidableRel G.Adj] (W : Finset Λ) (w : Sym2 Λ → (RatFunc ℚ)⟦X⟧)
      (a : Λ → (RatFunc ℚ)⟦X⟧) (v : Λ) (φ : Λ → InfraSite L),
      (∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) → v ∈ W →
      p2G_BallIso G W w a v (p2G_torusGraph L) Finset.univ (fun _ ↦ p2G_q) (fun _ ↦ p2G_lam) o
        (m - 1) φ →
      PowerSeries.coeff m (p2G_ratio G w W a v *
        PowerSeries.invOfUnit (1 + p2G_ratio G w W a v) 1) =
          ((L : RatFunc ℚ) ^ 3)⁻¹ * p2B_H (p2B_QV L) m := by
  constructor
  · intro L L' _ _ hL hL'
    rw [(p2G_torus_site_density m hm L (by omega) hL.le _ subset_rfl).1,
      (p2G_torus_site_density m hm L' (by omega) hL'.le _ subset_rfl).1]
  · intro L _ hL o Λ _ G _ W w a v φ ha hv hφ
    rw [p2G_torus_H L (by omega) o m]
    exact p2G_density_local m hm G w W a ha v hv (p2G_torusGraph L) _ Finset.univ _
      (fun _ _ ↦ p2G_lam_constantCoeff) o (Finset.mem_univ o) φ hφ m le_rfl

/-! ### One weight per axis, any dimension (Appendices G and H) -/

section Directional

variable {d : ℕ} {A : Type*} [CommRing A]

/-- **(eq:torus-ratio) with one weight per axis** (Appendix G l.78-84): on the `d`-dimensional
torus with side lengths `N_i ≥ 2`, `D Q^{(d)}/Q^{(d)} = (∏ N_i) 𝓡_o/(1 + 𝓡_o)` in `A⟦t⟧`, the
activity being `t y_1 ⋯ y_d` and the weight in direction `i` being `z_i = y_i⁻¹ ∈ A`. -/
theorem p2G_dir_torus_ratio (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (y z : Fin d → A) (hyz : ∀ i, y i * z i = 1) (o : p2A_TorusSite N)
    (F : A⟦X⟧) (hF : F = p2G_ratio
      (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N))
      (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N))
        fun i ↦ PowerSeries.C (z i)) Finset.univ
      (fun _ ↦ PowerSeries.X * PowerSeries.C (∏ i, y i)) o) :
    p2B_logDer (p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (X : A[X])
        fun i ↦ C (y i)) =
      ((∏ i, N i : ℕ) : A⟦X⟧) * (F * PowerSeries.invOfUnit (1 + F) 1) := by
  set u : Fin d → p2A_TorusSite N := fun i ↦ Pi.single i 1 with hu
  have hcard : Fintype.card (p2A_TorusSite N) = ∏ i, N i := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)
  have hQ : p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (X : A[X])
      (fun i ↦ C (y i)) = p2G_P (p2G_stepGraph u) (fun e ↦ C (p2G_stepW u z e)) Finset.univ
        (fun _ ↦ X * C (∏ i, y i)) := by
    rw [p2G_dir_torus_P N hN X (fun i ↦ C (y i)) (fun i ↦ C (z i))
      fun i ↦ by rw [← map_mul, hyz i, map_one]]
    simp only [p2G_stepW_map, map_prod]
    rfl
  have h := p2G_transitive_ratio (p2G_stepGraph u) (p2G_stepW u z) (fun _ ↦ ∏ i, y i) o
    (p2G_step_transitive u z _ o)
  rw [hQ, h, hcard, hF]
  simp only [p2G_stepW_map]

/-- **"The occupation ratios at the root agree modulo `t^{m+1}`"** (Appendix G l.75-79): for side
lengths `N_i ≥ 2m` the ratio at any vertex `o` of the `d`-dimensional torus and the ratio at the
origin of any finite `V ⊆ ℤ^d` containing the lattice ball of radius `m - 1` agree modulo
`t^{m+1}`, with any weight `c_i` for each axis and any activity `l` of positive order. -/
theorem p2G_dir_torus_local (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, 2 * m ≤ N i) (c : Fin d → A⟦X⟧) (l : A⟦X⟧)
    (hl : PowerSeries.constantCoeff l = 0) (V : Finset (Fin d → ℤ))
    (hV : ∀ x : Fin d → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) → x ∈ V) (o : p2A_TorusSite N) :
    ∀ k ≤ m,
      PowerSeries.coeff k (p2G_ratio
          (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N))
          (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) c) Finset.univ
          (fun _ ↦ l) o) =
        PowerSeries.coeff k (p2G_ratio
          (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ))
          (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) c) V (fun _ ↦ l) 0) := by
  intro k hk
  exact (p2G_ratio_local m hm _ _ V _ (fun _ _ ↦ hl) 0 (hV 0 (by simp)) _ _ Finset.univ _
    (fun _ _ ↦ hl) o (Finset.mem_univ o) _ (p2G_torus_ballIso N m hm hN c l V hV o) k hk).symm

end Directional

end Ising3D
