import Ising.PaperII.Arithmetic.SpinReversal.Pressure
import Ising.PaperII.Arithmetic.Supports.Shell

set_option autoImplicit false

/-!
# Paper II, stage P2N: exact reduction from dimension `d + 1` to dimension `d`

Source: Appendix G of the paper, subsection "Exact reduction from three to two dimensions",
l.182-281 (`appendices/G-dimensional-reduction.tex`). Every statement is proved for the reduction
`d + 1 → d` at `y_{d+1} = 1` (`K_{d+1} = 0`), written `Fin.snoc y 1`, `Fin.snoc K 0`; the theorems
with the suffix `_three` are the paper's case `3 → 2`, with `(y_1, y_2, 1) = ![y₁, y₂, 1]`.

* The Kummer trace at `y_{d+1} = 1`: splitting of the vertical factors, degree of the remaining
  product (`p2N_vertical_split`, `p2N_PhiDir_split`, `p2N_inplane_degree`, G.23) and the
  elimination of the vertical factors at one vertex (`p2N_CT_elimination`, G.24).
* `Q^{(d+1)} = (Q^{(d)})^c` for boxes and tori, `H^{(d+1)}_m = c H^{(d)}_m` (`p2N_reduce_box`,
  `p2N_reduce_torus`, `p2N_reduce_H_*`, G.25, G.26); `G_m`, `C_n` (`p2N_reduce_G`, `p2N_reduce_C`,
  G.27); the shell weights (`p2N_shell_weight`, G.28); the zeros (`p2N_reduce_zeros`, G.29).
* `𝓕_{d+1}(η, 𝐲, 1) = 𝓕_d(η, 𝐲)`, `𝓑_{d+1}(η, 𝐲, 1) = 𝓑_d(η, 𝐲)` (`p2N_reduce_series`, G.33), as
  convergent series (`p2N_reduce_analytic`, G.34).
* `ψ_{3D}(K_1, K_2, 0, h) = ψ_{2D}(K_1, K_2, h)` and
  `|ψ_{3D}(K_1, K_2, K_3, h) - ψ_{2D}(K_1, K_2, h)| ≤ K_3` (`p2N_reduce_pressure`,
  `p2N_pressure_difference`, G.01, G.35, G.36).
-/

open Polynomial MeasureTheory Filter Topology
open scoped PowerSeries ENNReal

namespace Ising3D

/-! ### The Kummer trace at `y_{d+1} = 1` (G.23, G.24) -/

section Trace

/-- The number of ends at `v` of the bonds in the last direction: the number `q_v` of "vertical
neighbours" of `v`. -/
def p2N_vdeg {Λ B : Type*} [DecidableEq Λ] [Fintype B] {d : ℕ} (src dst : B → Λ)
    (dir : B → Fin (d + 1)) (v : Λ) : ℕ :=
  (Finset.univ.filter fun b ↦ dir b = Fin.last d ∧ src b = v).card +
    (Finset.univ.filter fun b ↦ dir b = Fin.last d ∧ dst b = v).card

/-- The number of ends at `v` of the other bonds: the number `d_v^∥` of in-plane neighbours. -/
def p2N_pdeg {Λ B : Type*} [DecidableEq Λ] [Fintype B] {d : ℕ} (src dst : B → Λ)
    (dir : B → Fin (d + 1)) (v : Λ) : ℕ :=
  (Finset.univ.filter fun b ↦ dir b ≠ Fin.last d ∧ src b = v).card +
    (Finset.univ.filter fun b ↦ dir b ≠ Fin.last d ∧ dst b = v).card

/-- `d_v = q_v + d_v^∥`. -/
theorem p2N_deg_split {Λ B : Type*} [DecidableEq Λ] [Fintype B] {d : ℕ} (src dst : B → Λ)
    (dir : B → Fin (d + 1)) (v : Λ) :
    p2A_deg src dst v = p2N_vdeg src dst dir v + p2N_pdeg src dst dir v := by
  have h : ∀ f : B → Λ, (Finset.univ.filter fun b ↦ f b = v).card =
      (Finset.univ.filter fun b ↦ dir b = Fin.last d ∧ f b = v).card +
        (Finset.univ.filter fun b ↦ dir b ≠ Fin.last d ∧ f b = v).card := by
    intro f
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun b ↦ f b = v)
      (fun b ↦ dir b = Fin.last d), Finset.filter_filter, Finset.filter_filter]
    congr 1
    · exact congrArg Finset.card (Finset.filter_congr fun b _ ↦ and_comm)
    · exact congrArg Finset.card (Finset.filter_congr fun b _ ↦ and_comm)
  rw [p2A_deg, p2N_vdeg, p2N_pdeg, h src, h dst]
  ring

/-- (Appendix G l.184-187) "At `K_3 = 0` we have `y_3 = 1`, so each vertical factor splits into
`(1 + z_v)(1 + z_w)`"; and `d_v^∥ = d_v - q_v`. -/
theorem p2N_vertical_split :
    (∀ {k : Type*} [Field k] (z w : k), 1 + z + w + (1 : k)⁻¹ * z * w = (1 + z) * (1 + w)) ∧
      ∀ {Λ B : Type*} [DecidableEq Λ] [Fintype B] {d : ℕ} (src dst : B → Λ)
        (dir : B → Fin (d + 1)) (v : Λ),
        p2A_deg src dst v = p2N_vdeg src dst dir v + p2N_pdeg src dst dir v := by
  exact ⟨fun z w ↦ by rw [inv_one]; ring, fun src dst dir v ↦ p2N_deg_split src dst dir v⟩

/-- `∏_b f(g b)` over the vertical bonds is `∏_v f(v)^{#{b : g b = v}}`. -/
theorem p2N_prod_ends {Λ B M : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B] [CommMonoid M]
    (p : B → Prop) [DecidablePred p] (g : B → Λ) (f : Λ → M) :
    ∏ b ∈ Finset.univ.filter p, f (g b) =
      ∏ v, f v ^ (Finset.univ.filter fun b ↦ p b ∧ g b = v).card := by
  rw [← Finset.prod_fiberwise (Finset.univ.filter p) g fun b ↦ f (g b)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finset.filter_filter, Finset.prod_congr rfl fun b hb ↦
    congrArg f (Finset.mem_filter.1 hb).2.2, Finset.prod_const]

/-- (Appendix G l.184-191) The Laurent polynomial `Φ^{(d+1)}` at `y_{d+1} = 1`: the vertical factors
split and collect to `∏_v (1 + z_v)^{q_v}`, the in-plane factors are those of dimension `d`, and
the vertex weight `t Y_{d+1}` is `t Y_d`. -/
theorem p2N_PhiDir_split {k : Type*} [Field k] {Λ B : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype B] {d : ℕ} (src dst : B → Λ) (dir : B → Fin (d + 1)) (t : k) (y : Fin d → k) :
    p2A_PhiDir src dst dir t (Fin.snoc (α := fun _ ↦ k) y 1) =
      (∏ v, (1 + algebraMap k (p2A_L k Λ) (t * ∏ i, y i) *
          (p2A_z k v ^ (p2N_vdeg src dst dir v + p2N_pdeg src dst dir v))⁻¹) *
        (1 + p2A_z k v) ^ p2N_vdeg src dst dir v) *
      ∏ b ∈ Finset.univ.filter (fun b ↦ dir b ≠ Fin.last d),
        (1 + p2A_z k (src b) + p2A_z k (dst b) +
          algebraMap k (p2A_L k Λ) (Fin.snoc (α := fun _ ↦ k) y 1 (dir b))⁻¹ *
            p2A_z k (src b) * p2A_z k (dst b)) := by
  rw [p2A_PhiDir_eq, Fin.prod_snoc, mul_one,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun b ↦ dir b = Fin.last d),
    Finset.prod_mul_distrib, mul_assoc]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ ↦ ?_) (congrArg₂ (· * ·) ?_ rfl)
  · rw [p2N_deg_split src dst dir v]
  · have h1 : ∀ b ∈ Finset.univ.filter (fun b ↦ dir b = Fin.last d),
        (1 + p2A_z k (src b) + p2A_z k (dst b) +
          algebraMap k (p2A_L k Λ) (Fin.snoc (α := fun _ ↦ k) y 1 (dir b))⁻¹ *
            p2A_z k (src b) * p2A_z k (dst b)) =
          (1 + p2A_z k (src b)) * (1 + p2A_z k (dst b)) := by
      intro b hb
      rw [(Finset.mem_filter.1 hb).2, Fin.snoc_last, inv_one, map_one]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
      p2N_prod_ends _ src fun v ↦ 1 + p2A_z k v, p2N_prod_ends _ dst fun v ↦ 1 + p2A_z k v,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← pow_add, p2N_vdeg]

/-- (Appendix G l.189-191) "The product `R(z_v)` of the remaining edge factors has degree at most
`d_v^∥`" in the variable `z_v`, for arbitrary pair weights `w_b`. -/
theorem p2N_inplane_degree {k : Type*} [CommRing k] {Λ B : Type*} [DecidableEq Λ] [Fintype B]
    {d : ℕ} (src dst : B → Λ) (dir : B → Fin (d + 1)) (w : B → k) (v : Λ) :
    (∏ b ∈ Finset.univ.filter (fun b ↦ dir b ≠ Fin.last d),
      (1 + MvPolynomial.X (src b) + MvPolynomial.X (dst b) +
        MvPolynomial.C (w b) * MvPolynomial.X (src b) * MvPolynomial.X (dst b) :
          MvPolynomial Λ k)).degreeOf v ≤ p2N_pdeg src dst dir v := by
  classical
  rcases subsingleton_or_nontrivial k with hk | hk
  · have h0 : (∏ b ∈ Finset.univ.filter (fun b ↦ dir b ≠ Fin.last d),
        (1 + MvPolynomial.X (src b) + MvPolynomial.X (dst b) +
          MvPolynomial.C (w b) * MvPolynomial.X (src b) * MvPolynomial.X (dst b) :
            MvPolynomial Λ k)) = 0 := Subsingleton.elim _ _
    rw [h0, MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  have h1 : ∀ b, (1 + MvPolynomial.X (src b) + MvPolynomial.X (dst b) +
      MvPolynomial.C (w b) * MvPolynomial.X (src b) * MvPolynomial.X (dst b) :
        MvPolynomial Λ k).degreeOf v ≤
          (if src b = v then 1 else 0) + if dst b = v then 1 else 0 := by
    intro b
    have hX : ∀ x : Λ, (MvPolynomial.X x : MvPolynomial Λ k).degreeOf v =
        if x = v then 1 else 0 := fun x ↦ by
      rw [MvPolynomial.degreeOf_X]
      simp only [eq_comm]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.degreeOf_one]
          exact Nat.zero_le _
        · rw [hX]
          exact Nat.le_add_right _ _
      · rw [hX]
        exact Nat.le_add_left _ _
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (hX _).le)
      exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hX _).le
  refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, p2N_pdeg]
  congr 1
  · rw [← Finset.card_filter, Finset.filter_filter]
  · rw [← Finset.card_filter, Finset.filter_filter]

/-- The constant term of `z^{-n} P(z)` is `[z^n] P`. -/
theorem p2N_CT_poly {k : Type*} [CommRing k] (P : k[X]) (n : ℕ) :
    (LaurentPolynomial.T (-(n : ℤ)) * toLaurent P).coeff 0 = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, coeff_add]
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, mul_left_comm, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_monomial]
    by_cases h : m = n
    · subst h
      simp
    · have h' : ¬(-(n : ℤ) + (m : ℤ) = 0) := by omega
      simp [h, h']

/-- `CT_z[(1 + a z^{-n}) P(z)] = P(0) + a [z^n] P`. -/
theorem p2N_CT_vertex {k : Type*} [CommRing k] (a : k) (P : k[X]) (n : ℕ) :
    ((1 + LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ))) * toLaurent P).coeff 0 =
      P.coeff 0 + a * P.coeff n := by
  have h0 := p2N_CT_poly P 0
  rw [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, one_mul] at h0
  have h1 : LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ)) * toLaurent P =
      LaurentPolynomial.T (-(n : ℤ)) * toLaurent (C a * P) := by
    rw [map_mul, Polynomial.toLaurent_C]
    ring
  rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, h1, p2N_CT_poly,
    coeff_C_mul]

/-- (Appendix G l.192-197) The elimination of the vertical factors at one vertex: for a polynomial
`R(z)` of degree at most `p = d_v^∥`, with `q = q_v`, `d_v = p + q` and `a = t Y_2`,
`CT_z[(1 + a z^{-d_v})(1 + z)^q R(z)] = R(0) + a [z^p] R(z) = CT_z[(1 + a z^{-p}) R(z)]`; the
constant term is taken in Laurent polynomials in `z`. -/
theorem p2N_CT_elimination {k : Type*} [CommRing k] (a : k) (p q : ℕ) (R : k[X])
    (hR : R.natDegree ≤ p) :
    ((1 + LaurentPolynomial.C a * LaurentPolynomial.T (-((p + q : ℕ) : ℤ))) *
        (1 + LaurentPolynomial.T 1) ^ q * toLaurent R).coeff 0 = R.coeff 0 + a * R.coeff p ∧
      ((1 + LaurentPolynomial.C a * LaurentPolynomial.T (-(p : ℤ))) * toLaurent R).coeff 0 =
        R.coeff 0 + a * R.coeff p := by
  refine ⟨?_, p2N_CT_vertex a R p⟩
  have h1 : (1 + LaurentPolynomial.C a * LaurentPolynomial.T (-((p + q : ℕ) : ℤ))) *
      (1 + LaurentPolynomial.T 1) ^ q * toLaurent R =
      (1 + LaurentPolynomial.C a * LaurentPolynomial.T (-((p + q : ℕ) : ℤ))) *
        toLaurent (R * (1 + X) ^ q) := by
    rw [map_mul, map_pow, map_add, map_one, Polynomial.toLaurent_X]
    ring
  have h2 : ((1 + X : k[X]) ^ q).natDegree ≤ q := by
    refine natDegree_pow_le.trans ?_
    have h3 : (1 + X : k[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_one.trans_le zero_le_one) natDegree_X_le)
    calc q * (1 + X : k[X]).natDegree ≤ q * 1 := Nat.mul_le_mul_left q h3
      _ = q := mul_one q
  rw [h1, p2N_CT_vertex, coeff_mul_add_eq_of_natDegree_le hR h2, mul_coeff_zero,
    coeff_one_add_X_pow, coeff_one_add_X_pow, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    mul_one, mul_one]

end Trace

/-! ### `Q^{(d+1)}` at `y_{d+1} = 1` is a power of `Q^{(d)}` (G.25, G.26) -/

/-- The cylinder `V × C ⊆ ℤ^{d+1}` over `V ⊆ ℤ^d` with the layers `C ⊆ ℤ`. -/
def p2N_cyl {d : ℕ} (V : Finset (Fin d → ℤ)) (C : Finset ℤ) : Finset (Fin (d + 1) → ℤ) :=
  (V ×ˢ C).image fun p ↦ Fin.snoc (α := fun _ ↦ ℤ) p.1 p.2

/-- The image of a lattice part under an injective map preserving the in-plane steps:
`Q_{φ(V)}^{(d+1)}(t, 𝐲, 1) = Q_V^{(d)}(t, 𝐲)`. -/
theorem p2N_Q_image {H H' : Type*} [AddCommGroup H] [DecidableEq H] [AddCommGroup H']
    [DecidableEq H'] {d : ℕ} (u : Fin d → H) (u' : Fin (d + 1) → H') (φ : H ↪ H')
    (hφ : ∀ x i, φ (x + u i) = φ x + u' i.castSucc) (V : Finset H) {R : Type*} [CommRing R]
    (t : R) (y : Fin d → R) :
    p2N_Q u' (V.map φ) t (Fin.snoc (α := fun _ ↦ R) y 1) = p2N_Q u V t y := by
  rw [p2N_Q, p2N_Q]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map φ) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    exact Finset.map_subset_map.2 hS
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro T hT
    rw [Finset.mem_powerset, Finset.subset_map_iff] at hT
    obtain ⟨S, hS, rfl⟩ := hT
    exact ⟨S, Finset.mem_powerset.2 hS, rfl⟩
  · intro S _
    rw [Finset.card_map, Fin.prod_univ_castSucc, Fin.snoc_last, one_pow, mul_one]
    refine congrArg (t ^ S.card * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [Fin.snoc_castSucc]
    refine congrArg (y i ^ ·) ?_
    rw [p2N_pi, p2N_pi, Finset.card_map, p2N_ei, p2N_ei, Finset.filter_map, Finset.card_map]
    refine congrArg (fun n ↦ S.card - n) (congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_))
    rw [Function.comp_apply, ← hφ, Finset.mem_map' φ]

/-- Two disjoint parts `W₁`, `W₂` with no in-plane edges between them are independent at
`y_{d+1} = 1`. -/
theorem p2N_Q_union {H' : Type*} [AddCommGroup H'] [DecidableEq H'] {d : ℕ}
    (u' : Fin (d + 1) → H') (W₁ W₂ : Finset H') (hdisj : Disjoint W₁ W₂)
    (h12 : ∀ x ∈ W₁, ∀ i : Fin d, x + u' i.castSucc ∉ W₂)
    (h21 : ∀ x ∈ W₂, ∀ i : Fin d, x + u' i.castSucc ∉ W₁) {R : Type*} [CommRing R]
    (t : R) (y : Fin d → R) :
    p2N_Q u' (W₁ ∪ W₂) t (Fin.snoc (α := fun _ ↦ R) y 1) =
      p2N_Q u' W₁ t (Fin.snoc (α := fun _ ↦ R) y 1) *
        p2N_Q u' W₂ t (Fin.snoc (α := fun _ ↦ R) y 1) := by
  rw [p2N_Q, p2N_Q, p2N_Q, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ ↦ p.1 ∪ p.2) (fun S _ ↦ (S ∩ W₁, S ∩ W₂)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset]
    exact Finset.union_subset_union hp.1 hp.2
  · intro S _
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.disjoint_left] at hdisj
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h1⟩
        · exact h
        · exact absurd (hp.2 h) (hdisj h1)
      · exact fun h ↦ ⟨Or.inl h, hp.1 h⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h1⟩
        · exact absurd h1 (hdisj (hp.1 h))
        · exact h
      · exact fun h ↦ ⟨Or.inr h, hp.2 h⟩
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.2 hS
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hd : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left hp1
      (Finset.disjoint_of_subset_right hp2 hdisj)
    have he : ∀ i : Fin d, p2N_ei u' (p.1 ∪ p.2) i.castSucc =
        p2N_ei u' p.1 i.castSucc + p2N_ei u' p.2 i.castSucc := by
      intro i
      rw [p2N_ei, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hd), p2N_ei, p2N_ei]
      congr 1
      · refine congrArg Finset.card (Finset.filter_congr fun x hx ↦ ?_)
        rw [Finset.mem_union]
        exact or_iff_left fun h ↦ h12 x (hp1 hx) i (hp2 h)
      · refine congrArg Finset.card (Finset.filter_congr fun x hx ↦ ?_)
        rw [Finset.mem_union]
        exact or_iff_right fun h ↦ h21 x (hp2 hx) i (hp1 h)
    have hpi : ∀ i : Fin d, p2N_pi u' (p.1 ∪ p.2) i.castSucc =
        p2N_pi u' p.1 i.castSucc + p2N_pi u' p.2 i.castSucc := by
      intro i
      have h1 := p2N_ei_le u' p.1 i.castSucc
      have h2 := p2N_ei_le u' p.2 i.castSucc
      rw [p2N_pi, he, Finset.card_union_of_disjoint hd, p2N_pi, p2N_pi]
      omega
    simp only [Fin.prod_univ_castSucc, Fin.snoc_last, one_pow, mul_one, Fin.snoc_castSucc, hpi,
      pow_add, Finset.prod_mul_distrib, Finset.card_union_of_disjoint hd]
    ring

/-- **Independent layers.** For injections `φ_c` of the same `V` with pairwise disjoint images that
preserve the in-plane steps, `Q^{(d+1)}(t, 𝐲, 1) = [Q_V^{(d)}(t, 𝐲)]^{|C|}` on the union of the
layers `φ_c(V)`, `c ∈ C`. -/
theorem p2N_Q_layers {H H' ι : Type*} [AddCommGroup H] [DecidableEq H] [AddCommGroup H']
    [DecidableEq H'] [DecidableEq ι] {d : ℕ} (u : Fin d → H) (u' : Fin (d + 1) → H')
    (φ : ι → H ↪ H') (hφ : ∀ c x i, φ c (x + u i) = φ c x + u' i.castSucc)
    (hinj : ∀ c c' x x', φ c x = φ c' x' → c = c') (V : Finset H) (C : Finset ι) {R : Type*}
    [CommRing R] (t : R) (y : Fin d → R) :
    p2N_Q u' (C.biUnion fun c ↦ V.map (φ c)) t (Fin.snoc (α := fun _ ↦ R) y 1) =
      p2N_Q u V t y ^ C.card := by
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.card_empty, pow_zero, p2N_Q, Finset.powerset_empty,
      Finset.sum_singleton]
    simp [p2N_pi_empty]
  | insert c C hc ih =>
    have hmem : ∀ x ∈ V.map (φ c), ∀ z ∈ C.biUnion (fun c ↦ V.map (φ c)), ∃ w w' c', c' ∈ C ∧
        φ c w = x ∧ φ c' w' = z := by
      intro x hx z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨c', hc', hz'⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨w', -, rfl⟩ := Finset.mem_map.1 hz'
      exact ⟨w, w', c', hc', rfl, rfl⟩
    rw [Finset.biUnion_insert, p2N_Q_union u' _ _ ?_ ?_ ?_ t y, ih, p2N_Q_image u u' (φ c) (hφ c),
      Finset.card_insert_of_notMem hc, pow_succ']
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨w, w', c', hc', h1, h2⟩ := hmem x hx x hx'
      exact hc (hinj c c' w w' (h1.trans h2.symm) ▸ hc')
    · intro x hx i hx'
      obtain ⟨w, w', c', hc', h1, h2⟩ := hmem x hx _ hx'
      rw [← h1, ← hφ] at h2
      exact hc (hinj c c' _ w' h2.symm ▸ hc')
    · intro x hx i hx'
      obtain ⟨c', hc', hz'⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨w', -, rfl⟩ := Finset.mem_map.1 hz'
      obtain ⟨w, -, h1⟩ := Finset.mem_map.1 hx'
      rw [← hφ] at h1
      exact hc (hinj c c' w _ h1 ▸ hc')

/-- The inclusion `x ↦ (x, c)` of `ℤ^d` as the layer at height `c` of `ℤ^{d+1}`. -/
def p2N_latLayer (d : ℕ) (c : ℤ) : (Fin d → ℤ) ↪ (Fin (d + 1) → ℤ) where
  toFun x := Fin.snoc (α := fun _ ↦ ℤ) x c
  inj' _ _ h := (Fin.snoc_injective2 h).1

/-- Adding an in-plane unit vector commutes with the inclusion of a layer. -/
theorem p2N_snoc_add_single {d : ℕ} {A : Fin (d + 1) → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, One (A i)] (x : ∀ i : Fin d, A i.castSucc) (c : A (Fin.last d)) (i : Fin d) :
    Fin.snoc (α := A) (x + Pi.single i 1) c = Fin.snoc (α := A) x c + Pi.single i.castSucc 1 := by
  funext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · rw [Fin.snoc_last, Pi.add_apply, Fin.snoc_last,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, add_zero]
  · rw [Fin.snoc_castSucc, Pi.add_apply, Pi.add_apply, Fin.snoc_castSucc]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h ↦ hj (Fin.castSucc_injective d h)]

/-- (Appendix G l.198-207) With plus boundary conditions, for a cylinder `V × C` with `c = |C|`
layers over any finite `V ⊆ ℤ^d`: `Q_{V × C}^{(d+1)}(t, 𝐲, 1) = [Q_V^{(d)}(t, 𝐲)]^c`, in any
commutative ring. -/
theorem p2N_reduce_box {d : ℕ} (V : Finset (Fin d → ℤ)) (C : Finset ℤ) {R : Type*} [CommRing R]
    (t : R) (y : Fin d → R) :
    p2N_QB (p2N_cyl V C) t (Fin.snoc (α := fun _ ↦ R) y 1) = p2N_QB V t y ^ C.card := by
  have h := p2N_Q_layers (p2N_lu d) (p2N_lu (d + 1)) (p2N_latLayer d)
    (fun c x i ↦ p2N_snoc_add_single (A := fun _ ↦ ℤ) x c i)
    (fun c c' x x' h ↦ by
      have h1 : Fin.snoc (α := fun _ ↦ ℤ) x c (Fin.last d) =
        Fin.snoc (α := fun _ ↦ ℤ) x' c' (Fin.last d) := congrFun h (Fin.last d)
      rwa [Fin.snoc_last, Fin.snoc_last] at h1) V C t y
  have h1 : p2N_cyl V C = C.biUnion fun c ↦ V.map (p2N_latLayer d c) := by
    ext z
    rw [p2N_cyl, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_product] at hp
      exact ⟨p.2, hp.2, Finset.mem_map.2 ⟨p.1, hp.1, rfl⟩⟩
    · rintro ⟨c, hc, hz⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      exact ⟨(x, c), Finset.mem_product.2 ⟨hx, hc⟩, rfl⟩
  rw [p2N_QB, h1]
  exact h

/-- Membership in a cylinder. -/
theorem p2N_mem_cyl {d : ℕ} (V : Finset (Fin d → ℤ)) (C : Finset ℤ) (z : Fin (d + 1) → ℤ) :
    z ∈ p2N_cyl V C ↔ (fun i : Fin d ↦ z i.castSucc) ∈ V ∧ z (Fin.last d) ∈ C := by
  rw [p2N_cyl, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_product] at hp
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact hp
  · intro h
    exact ⟨(fun i ↦ z i.castSucc, z (Fin.last d)), Finset.mem_product.2 h, Fin.snoc_init_self z⟩

/-- A box of `ℤ^{d+1}` is the cylinder over a box of `ℤ^d`. -/
theorem p2N_box_eq_cyl {d : ℕ} (L : Fin (d + 1) → ℕ) :
    p2N_box L = p2N_cyl (p2N_box fun i ↦ L i.castSucc) (Finset.Ico 0 (L (Fin.last d))) := by
  ext z
  rw [p2N_mem_cyl, p2N_box, p2N_box, Fintype.mem_piFinset, Fintype.mem_piFinset,
    Fin.forall_fin_succ']

/-- The inclusion `x ↦ (x, c)` of the torus with sides `N_1, …, N_d` as the layer at height `c` of
the torus with sides `N_1, …, N_{d+1}`. -/
def p2N_torusLayer {d : ℕ} (N : Fin (d + 1) → ℕ) (c : ZMod (N (Fin.last d))) :
    p2A_TorusSite (fun i : Fin d ↦ N i.castSucc) ↪ p2A_TorusSite N where
  toFun x := Fin.snoc (α := fun i ↦ ZMod (N i)) x c
  inj' _ _ h := (Fin.snoc_injective2 h).1

/-- (Appendix G l.208-212) For periodic boundary conditions, all sides `≥ 1` (the paper: `≥ 3`):
`Q_N^{(d+1)}(t, 𝐲, 1) = [Q_{N'}^{(d)}(t, 𝐲)]^c`, `c = N_{d+1}`, `N' = (N_1, …, N_d)`, in any
commutative ring. -/
theorem p2N_reduce_torus {d : ℕ} (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] {R : Type*}
    [CommRing R] (t : R) (y : Fin d → R) :
    p2N_QT N t (Fin.snoc (α := fun _ ↦ R) y 1) =
      p2N_QT (fun i ↦ N i.castSucc) t y ^ N (Fin.last d) := by
  have h := p2N_Q_layers (p2N_tu fun i : Fin d ↦ N i.castSucc) (p2N_tu N) (p2N_torusLayer N)
    (fun c x i ↦ p2N_snoc_add_single (A := fun i ↦ ZMod (N i)) x c i)
    (fun c c' x x' h ↦ by
      have h1 : Fin.snoc (α := fun i ↦ ZMod (N i)) x c (Fin.last d) =
        Fin.snoc (α := fun i ↦ ZMod (N i)) x' c' (Fin.last d) := congrFun h (Fin.last d)
      rwa [Fin.snoc_last, Fin.snoc_last] at h1) Finset.univ Finset.univ t y
  have h1 : (Finset.univ : Finset (p2A_TorusSite N)) =
      (Finset.univ : Finset (ZMod (N (Fin.last d)))).biUnion
        fun c ↦ Finset.univ.map (p2N_torusLayer N c) := by
    symm
    refine Finset.eq_univ_of_forall fun z ↦ ?_
    rw [Finset.mem_biUnion]
    exact ⟨z (Fin.last d), Finset.mem_univ _, Finset.mem_map.2 ⟨fun i ↦ z i.castSucc,
      Finset.mem_univ _, Fin.snoc_init_self (α := fun i ↦ ZMod (N i)) z⟩⟩
  rw [p2N_QT, h1, h, Finset.card_univ, ZMod.card]
  rfl

/-- The specialization `y_{d+1} = 1` on `ℤ[y_1, …, y_{d+1}]`. -/
noncomputable def p2N_sp (d : ℕ) :
    MvPolynomial (Fin (d + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
  MvPolynomial.aeval (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℤ) MvPolynomial.X 1)

/-- `H_m[Q^c] = c H_m[Q]` for `Q(0) = 1`. -/
theorem p2N_H_pow {R : Type*} [CommRing R] (Q : R[X]) (hQ : Q.coeff 0 = 1) (c m : ℕ) :
    p2B_H (Q ^ c) m = c * p2B_H Q m := by
  have h := p2B_logDer_prod (Finset.range c) (fun _ ↦ Q) fun _ _ ↦ hQ
  rw [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_range] at h
  rw [p2B_H, h, map_nsmul, nsmul_eq_mul, p2B_H]

/-- The images of the variables under `y_{d+1} = 1`, as constants of a polynomial ring. -/
theorem p2N_C_snoc {d : ℕ} {R : Type*} [CommRing R] (y : Fin d → R) :
    (fun i ↦ C (Fin.snoc (α := fun _ ↦ R) y 1 i)) =
      Fin.snoc (α := fun _ ↦ R[X]) (fun i ↦ C (y i)) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, Fin.snoc_last, C_1]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- The specialization of the variables. -/
theorem p2N_sp_X {d : ℕ} (i : Fin (d + 1)) : p2N_sp d (MvPolynomial.X i) =
    Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℤ) MvPolynomial.X 1 i :=
  MvPolynomial.aeval_X _ i

/-- `Q_V ∈ ℤ[𝐲][t]` for a finite `V ⊆ ℤ^d` with coefficients mapped by a ring homomorphism. -/
theorem p2N_QBX_map {d : ℕ} (V : Finset (Fin d → ℤ)) {S : Type*} [CommRing S]
    (f : MvPolynomial (Fin d) ℤ →+* S) :
    (p2N_QBX V).map f = p2N_QB V (X : S[X]) fun i ↦ C (f (MvPolynomial.X i)) := by
  rw [← coe_mapRingHom, p2N_QBX, p2N_QB, p2N_Q_map]
  simp [p2N_QB]

/-- (Appendix G l.200-207), second equation, plus boundary conditions: with
`H_m = [t^m] t∂_t Q/Q` of (eq:Hdef), `H_{V × C, m}^{(d+1)}(𝐲, 1) = c H_{V, m}^{(d)}(𝐲)`. -/
theorem p2N_reduce_H_box {d : ℕ} (V : Finset (Fin d → ℤ)) (C : Finset ℤ) (m : ℕ) :
    p2N_sp d (p2B_H (p2N_QBX (p2N_cyl V C)) m) = C.card * p2B_H (p2N_QBX V) m := by
  have h0 : ∀ {n : ℕ} (V : Finset (Fin n → ℤ)), (p2N_QBX V).coeff 0 = 1 := fun V ↦
    p2N_Q_coeff_zero _ _ _
  have h1 := p2B_H_map (p2N_sp d).toRingHom (p2N_QBX (p2N_cyl V C)) (h0 _) m
  refine h1.symm.trans ?_
  rw [p2N_QBX_map]
  have h2 : (fun i ↦ Polynomial.C ((p2N_sp d).toRingHom (MvPolynomial.X i))) =
      Fin.snoc (α := fun _ ↦ (MvPolynomial (Fin d) ℤ)[X])
        (fun i ↦ Polynomial.C (MvPolynomial.X i)) 1 := by
    rw [← p2N_C_snoc]
    exact funext fun i ↦ congrArg Polynomial.C (p2N_sp_X i)
  rw [h2, p2N_reduce_box]
  exact p2N_H_pow _ (h0 V) _ _

/-- The same for the torus: `H_{N, m}^{(d+1)}(𝐲, 1) = c H_{N', m}^{(d)}(𝐲)`. "The factor `c` cancels
on dividing the logarithmic derivative by `V_3`." -/
theorem p2N_reduce_H_torus {d : ℕ} (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] (m : ℕ) :
    p2N_sp d (p2B_H (p2N_QTX N) m) =
      N (Fin.last d) * p2B_H (p2N_QTX fun i ↦ N i.castSucc) m := by
  have h1 := p2B_H_map (p2N_sp d).toRingHom (p2N_QTX N) (p2N_QTX_coeff_zero N) m
  refine h1.symm.trans ?_
  rw [p2N_QTX_map]
  have h2 : (fun i ↦ Polynomial.C ((p2N_sp d).toRingHom (MvPolynomial.X i))) =
      Fin.snoc (α := fun _ ↦ (MvPolynomial (Fin d) ℤ)[X])
        (fun i ↦ Polynomial.C (MvPolynomial.X i)) 1 := by
    rw [← p2N_C_snoc]
    exact funext fun i ↦ congrArg Polynomial.C (p2N_sp_X i)
  rw [h2, p2N_reduce_torus]
  exact p2N_H_pow _ (p2N_QTX_coeff_zero _) _ _

/-- `(a, b, c)` as `Fin.snoc (a, b) c`. -/
theorem p2N_snoc_two {A : Type*} (a b c : A) :
    Fin.snoc (α := fun _ ↦ A) ![a, b] c = ![a, b, c] := by
  funext i
  fin_cases i <;> rfl

/-- The specialization `(y_1, y_2, 1)` of `ℤ[y_1, y_2, y_3]`. -/
theorem p2N_sp_two (P : MvPolynomial (Fin 3) ℤ) :
    p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1] P =
      p2N_sp 2 P := by
  have h : (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) =
      ![MvPolynomial.X 0, MvPolynomial.X 1] := by
    funext i
    fin_cases i <;> rfl
  rw [← p2N_snoc_two, p2N_sp]
  conv_rhs => rw [h]
  rfl

/-- The `a × b × c` box is the cylinder over the `a × b` box with `c` layers. -/
theorem p2N_box_three (a b c : ℕ) :
    p2N_box ![a, b, c] = p2N_cyl (p2N_box ![a, b]) (Finset.Ico 0 (c : ℤ)) := by
  have h : (fun i : Fin 2 ↦ ![a, b, c] i.castSucc) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [p2N_box_eq_cyl, h]
  rfl

/-- (Appendix G l.198-207), the paper's equation for an `a × b × c` box with plus boundary
conditions: `Q_{abc}^{(3)}(t, y_1, y_2, 1) = [Q_{ab}^{(2)}(t, y_1, y_2)]^c` and
`H_{abc,m}^{(3)}(y_1, y_2, 1) = c H_{ab,m}^{(2)}(y_1, y_2)`. -/
theorem p2N_reduce_box_three (a b c : ℕ) :
    (∀ {R : Type*} [CommRing R] (t y₁ y₂ : R),
      p2N_QB (p2N_box ![a, b, c]) t ![y₁, y₂, 1] = p2N_QB (p2N_box ![a, b]) t ![y₁, y₂] ^ c) ∧
      ∀ m : ℕ, p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1]
          (p2B_H (p2N_QBX (p2N_box ![a, b, c])) m) =
        c * p2B_H (p2N_QBX (p2N_box ![a, b])) m := by
  have hc : (Finset.Ico 0 (c : ℤ)).card = c := by simp
  refine ⟨fun t y₁ y₂ ↦ ?_, fun m ↦ ?_⟩
  · rw [p2N_box_three, ← p2N_snoc_two, p2N_reduce_box, hc]
  · rw [p2N_sp_two, p2N_box_three, p2N_reduce_H_box, hc]

/-- The torus polynomial depends only on the side lengths. -/
theorem p2N_QT_congr {d : ℕ} {N N' : Fin d → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (N' i)]
    (h : N = N') {R : Type*} [CommRing R] (t : R) (y : Fin d → R) :
    p2N_QT N t y = p2N_QT N' t y := by
  subst h
  rfl

/-- (Appendix G l.208-212), the paper's equation for an `a × b × c` torus: with `V_2 = ab`,
`V_3 = abc`, `Q_{V_3}^{(3)}(t, y_1, y_2, 1) = [Q_{V_2}^{(2)}(t, y_1, y_2)]^c`. -/
theorem p2N_reduce_torus_three (a b c : ℕ) [∀ i, NeZero (![a, b, c] i)]
    [∀ i, NeZero (![a, b] i)] {R : Type*} [CommRing R] (t y₁ y₂ : R) :
    p2N_QT ![a, b, c] t ![y₁, y₂, 1] = p2N_QT ![a, b] t ![y₁, y₂] ^ c := by
  have h : (fun i : Fin 2 ↦ ![a, b, c] i.castSucc) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  have h1 := p2N_reduce_torus ![a, b, c] t ![y₁, y₂]
  rw [p2N_snoc_two] at h1
  rw [h1]
  exact congrArg (· ^ c) (p2N_QT_congr h t _)

/-! ### The coefficients (G.27) and the shell weights (G.28) -/

/-- (Appendix G l.213-215) `G_m^{(d+1)}(𝐲, 1) = G_m^{(d)}(𝐲)`, `m ≥ 1`. -/
theorem p2N_reduce_G (d m : ℕ) (hm : 1 ≤ m) : p2N_sp d (p2N_G (d + 1) m) = p2N_G d m := by
  have h1 := (p2N_G_spec (fun _ : Fin (d + 1) ↦ 2 * m + 1) m hm (fun _ ↦ by omega) 0).2.2.2
  have h2 := (p2N_G_spec (fun _ : Fin d ↦ 2 * m + 1) m hm (fun _ ↦ by omega) 0).2.2.2
  have h3 := congrArg (p2N_sp d) h1
  rw [p2N_reduce_H_torus, map_neg, map_mul, map_natCast] at h3
  rw [h2, Fin.prod_univ_castSucc, Nat.cast_mul, mul_neg, neg_inj, ← mul_assoc, mul_comm
    ((2 * m + 1 : ℕ) : MvPolynomial (Fin d) ℤ)] at h3
  have h4 : ((∏ _i : Fin d, (2 * m + 1) : ℕ) : MvPolynomial (Fin d) ℤ) *
      ((2 * m + 1 : ℕ) : MvPolynomial (Fin d) ℤ) ≠ 0 := by
    rw [← Nat.cast_mul, Nat.cast_ne_zero]
    exact Nat.mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ ↦ by omega) (by omega)
  exact (mul_left_cancel₀ h4 h3).symm

/-- (Appendix G l.215-216) `C_n^{(d+1)}(𝐲, 1) = C_n^{(d)}(𝐲)`. -/
theorem p2N_reduce_C (d n : ℕ) : p2N_sp d (p2N_C (d + 1) n) = p2N_C d n := by
  rw [p2N_C, p2N_C, p2D_fwd, p2D_fwd, map_add, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, map_natCast, p2N_reduce_G d m (Finset.mem_Icc.1 hm).1]

/-- (Appendix G l.213-216), the paper's case: `G_m^{(3)}(y_1, y_2, 1) = G_m^{(2)}(y_1, y_2)` and
`C_n^{(3)}(y_1, y_2, 1) = C_n^{(2)}(y_1, y_2)`, in `ℤ[y_1, y_2]`. -/
theorem p2N_reduce_GC_three :
    (∀ m : ℕ, 1 ≤ m →
      p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1] (p2N_G 3 m) =
        p2N_G 2 m) ∧
      ∀ n : ℕ, p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1]
        (p2N_C 3 n) = p2N_C 2 n := by
  exact ⟨fun m hm ↦ by rw [p2N_sp_two, p2N_reduce_G 2 m hm],
    fun n ↦ by rw [p2N_sp_two, p2N_reduce_C]⟩

/-- `(1 - z)² Σ_c c z^c = z`. -/
theorem p2N_sq_mul_series :
    (1 - PowerSeries.X : ℤ⟦X⟧) ^ 2 * (PowerSeries.mk fun c ↦ (c : ℤ)) = PowerSeries.X := by
  have h : (1 - PowerSeries.X : ℤ⟦X⟧) ^ 2 * (PowerSeries.mk fun c ↦ (c : ℤ)) =
      (PowerSeries.mk fun c ↦ (c : ℤ)) - 2 * (PowerSeries.X * PowerSeries.mk fun c ↦ (c : ℤ)) +
        PowerSeries.X * (PowerSeries.X * PowerSeries.mk fun c ↦ (c : ℤ)) := by ring
  rw [h]
  ext n
  have h2 : ∀ F : ℤ⟦X⟧, PowerSeries.coeff n (2 * F) = 2 * PowerSeries.coeff n F := fun F ↦ by
    rw [two_mul, map_add, two_mul]
  rw [map_add, map_sub, h2, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hn : ¬(n + 1 + 1 = 1) := by omega
    simp only [hn, ↓reduceIte]
    push_cast
    ring

/-- (Appendix G l.218-226) The weight of the finite-lattice formula after summation over `c`:
`[z^R] (1 - z)^5 Σ_{c ≥ 1} c z^c = [z^{R-1}] (1 - z)^3` for `R ≥ 1` (and `0` for `R = 0`); in
dimension `d + 1 → d`: `(1 - z)^{2d+1} Σ_c c z^c = z (1 - z)^{2d-1}`. -/
theorem p2N_weight_series :
    (∀ R : ℕ, PowerSeries.coeff (R + 1)
        ((1 - PowerSeries.X) ^ 5 * PowerSeries.mk fun c ↦ (c : ℤ)) =
      PowerSeries.coeff R ((1 - PowerSeries.X : ℤ⟦X⟧) ^ 3)) ∧
    PowerSeries.coeff 0 ((1 - PowerSeries.X) ^ 5 * PowerSeries.mk fun c ↦ (c : ℤ)) = 0 ∧
    ∀ d : ℕ, 1 ≤ d → (1 - PowerSeries.X) ^ (2 * d + 1) * (PowerSeries.mk fun c ↦ (c : ℤ)) =
      PowerSeries.X * (1 - PowerSeries.X : ℤ⟦X⟧) ^ (2 * d - 1) := by
  have key : ∀ d : ℕ, 1 ≤ d →
      (1 - PowerSeries.X) ^ (2 * d + 1) * (PowerSeries.mk fun c ↦ (c : ℤ)) =
        PowerSeries.X * (1 - PowerSeries.X : ℤ⟦X⟧) ^ (2 * d - 1) := by
    intro d hd
    rw [show 2 * d + 1 = (2 * d - 1) + 2 by omega, pow_add, mul_assoc, p2N_sq_mul_series, mul_comm]
  refine ⟨fun R ↦ ?_, ?_, key⟩
  · rw [key 2 (by norm_num), PowerSeries.coeff_succ_X_mul]
  · rw [key 2 (by norm_num), PowerSeries.coeff_zero_X_mul]

/-- `[z^k] (1 - z)^m = (-1)^k binom(m, k)`. -/
theorem p2N_coeff_one_sub_pow (m k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : ℤ⟦X⟧) ^ m) = (-1) ^ k * (Nat.choose m k : ℤ) := by
  have h : (1 - PowerSeries.X : ℤ⟦X⟧) ^ m =
      PowerSeries.rescale (-1 : ℤ) (((1 + Polynomial.X : ℤ[X]) ^ m : ℤ[X]) : ℤ⟦X⟧) := by
    rw [Polynomial.coe_pow, map_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      map_add, map_one, PowerSeries.rescale_X, map_neg, map_one]
    ring
  rw [h, PowerSeries.coeff_rescale, Polynomial.coeff_coe, coeff_one_add_X_pow]

/-- (Appendix G l.222-226) In terms of the shell weights of Appendix A (`p2J_shellWt`, the weight
`(-1)^r binom(2d-1, r)` of the box with sides `a`, `r = K - Σ a_i ≥ 0`): summing the weights in
dimension `d + 1` with cutoff `K + 1`, multiplied by the last side `c`, over all `c ≥ 1` with
`Σ a_i + c ≤ K + 1`, gives the weight in dimension `d` with cutoff `K`. For `d = 2`, `K = N + 1`:
"this is the planar weight with cutoff `a + b ≤ N + 1`". -/
theorem p2N_shell_weight {d : ℕ} (hd : 1 ≤ d) (K : ℤ) (a : Fin d → ℤ) :
    ∑ c ∈ Finset.Icc 1 (K + 1 - ∑ i, a i),
        c * p2J_shellWt (d + 1) (K + 1) (Fin.snoc (α := fun _ ↦ ℤ) a c) =
      if ∑ i, a i ≤ K then p2J_shellWt d K a else 0 := by
  set s : ℤ := ∑ i, a i with hs
  have hsum : ∀ c : ℤ, ∑ i, Fin.snoc (α := fun _ ↦ ℤ) a c i = s + c := fun c ↦ Fin.sum_snoc c a
  split_ifs with hsK
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, K - s = n := ⟨(K - s).toNat, by omega⟩
    have h1 := congrArg (PowerSeries.coeff (n + 1)) (p2N_weight_series.2.2 d hd)
    rw [PowerSeries.coeff_succ_X_mul, p2N_coeff_one_sub_pow, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    have h2 : p2J_shellWt d K a = (-1) ^ n * (Nat.choose (2 * d - 1) n : ℤ) := by
      rw [p2J_shellWt, ← hs, hn, Int.toNat_natCast]
    rw [h2, ← h1]
    symm
    rw [Finset.sum_range_succ]
    have h3 : PowerSeries.coeff (n + 1 - (n + 1)) (PowerSeries.mk fun c ↦ (c : ℤ)) = 0 := by
      rw [PowerSeries.coeff_mk, Nat.sub_self, Nat.cast_zero]
    rw [h3, mul_zero, add_zero]
    refine Finset.sum_nbij' (fun k ↦ ((n + 1 : ℕ) : ℤ) - k)
      (fun c ↦ (((n + 1 : ℕ) : ℤ) - c).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro c hc
      rw [Finset.mem_Icc] at hc
      rw [Finset.mem_range]
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      omega
    · intro c hc
      rw [Finset.mem_Icc] at hc
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [p2J_shellWt, hsum, p2N_coeff_one_sub_pow, PowerSeries.coeff_mk,
        show K + 1 - (s + (((n + 1 : ℕ) : ℤ) - k)) = k by push_cast; omega, Int.toNat_natCast,
        show 2 * (d + 1) - 1 = 2 * d + 1 by omega, Nat.cast_sub (by omega)]
      ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The box with sides `(a, c)` is the cylinder over the box with sides `a`. -/
theorem p2N_p2J_box {d : ℕ} (a : Fin d → ℤ) (c : ℤ) :
    p2J_box (Fin.snoc (α := fun _ ↦ ℤ) a c) = p2N_cyl (p2J_box a) (Finset.Ico 0 c) := by
  ext z
  rw [p2N_mem_cyl, p2J_box, p2J_box, Fintype.mem_piFinset, Fintype.mem_piFinset,
    Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The ordered boxes of dimension `d + 1` with `Σ ≤ K + 1` are the pairs of a box `a` of
dimension `d` with `Σ ≤ K` and a last side `1 ≤ c ≤ K + 1 - Σ a_i`. -/
theorem p2N_sum_posBox {d : ℕ} (K : ℤ) {M : Type*} [AddCommMonoid M]
    (f : (Fin (d + 1) → ℤ) → M) :
    ∑ a ∈ p2J_posBox (d + 1) (K + 1), f a = ∑ a ∈ p2J_posBox d K,
      ∑ c ∈ Finset.Icc 1 (K + 1 - ∑ i, a i), f (Fin.snoc (α := fun _ ↦ ℤ) a c) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ ↦ ⟨fun i ↦ a i.castSucc, a (Fin.last d)⟩)
    (fun p _ ↦ Fin.snoc (α := fun _ ↦ ℤ) p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [p2J_mem_posBox, Fin.sum_univ_castSucc] at ha
    obtain ⟨h1, h2⟩ := ha
    have h3 := h1 (Fin.last d)
    rw [Finset.mem_sigma, p2J_mem_posBox, Finset.mem_Icc]
    dsimp only
    exact ⟨⟨fun i ↦ h1 _, by omega⟩, h3, by omega⟩
  · rintro ⟨a, c⟩ hp
    rw [Finset.mem_sigma, p2J_mem_posBox, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    dsimp only at h1 h2 h3 h4 ⊢
    rw [p2J_mem_posBox, Fin.sum_snoc, Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨⟨h1, h3⟩, by omega⟩
  · intro a _
    exact Fin.snoc_init_self a
  · rintro ⟨a, c⟩ _
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · intro a _
    exact congrArg f (Fin.snoc_init_self a).symm

/-- (Appendix G l.218-226) "The finite-lattice formula gives the same result for boxes with plus
boundary conditions": at `y_{d+1} = 1` the shell sum of the numbers `H_{a,m}^{(d+1)}` over ordered
boxes `a` with `Σ a_i ≤ K + 1` is the shell sum of the `H_{a,m}^{(d)}` with `Σ a_i ≤ K`. For
`d = 2`, `K = N + 1` the cutoffs are `a + b + c ≤ N + 2` and `a + b ≤ N + 1`. -/
theorem p2N_shell_reduce {d : ℕ} (hd : 1 ≤ d) (K : ℤ) (m : ℕ) :
    p2N_sp d (∑ a ∈ p2J_posBox (d + 1) (K + 1),
        p2J_shellWt (d + 1) (K + 1) a • p2B_H (p2N_QBX (p2J_box a)) m) =
      ∑ a ∈ p2J_posBox d K, p2J_shellWt d K a • p2B_H (p2N_QBX (p2J_box a)) m := by
  rw [p2N_sum_posBox, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [p2J_mem_posBox] at ha
  have h1 := p2N_shell_weight hd K a
  simp only [ha.2, ↓reduceIte] at h1
  rw [← h1, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc0 : ((Finset.Ico 0 c).card : ℤ) = c := by
    rw [Finset.mem_Icc] at hc
    rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg (by omega)]
  rw [p2N_p2J_box, map_zsmul, p2N_reduce_H_box, mul_comm c, mul_smul]
  refine congrArg (p2J_shellWt (d + 1) (K + 1) _ • ·) ?_
  rw [zsmul_eq_mul, ← hc0, Int.cast_natCast, hc0]

/-! ### The zeros (G.29) -/

/-- (Appendix G l.228-231) "At `K_3 = 0` the multiplicity of every zero of the two-dimensional
normalized partition function is multiplied by the number of layers", over any field, for the
torus in dimension `d + 1 → d`. -/
theorem p2N_reduce_zeros {d : ℕ} (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    [DecidableEq F] (y : Fin d → F) :
    (p2N_QT N (X : F[X]) fun i ↦ C (Fin.snoc (α := fun _ ↦ F) y 1 i)).roots =
        N (Fin.last d) • (p2N_QT (fun i ↦ N i.castSucc) (X : F[X]) fun i ↦ C (y i)).roots ∧
      ∀ r : F, rootMultiplicity r
          (p2N_QT N (X : F[X]) fun i ↦ C (Fin.snoc (α := fun _ ↦ F) y 1 i)) =
        N (Fin.last d) * rootMultiplicity r
          (p2N_QT (fun i ↦ N i.castSucc) (X : F[X]) fun i ↦ C (y i)) := by
  have h1 : (p2N_QT N (X : F[X]) fun i ↦ C (Fin.snoc (α := fun _ ↦ F) y 1 i)) =
      (p2N_QT (fun i ↦ N i.castSucc) (X : F[X]) fun i ↦ C (y i)) ^ N (Fin.last d) := by
    rw [p2N_C_snoc, p2N_reduce_torus]
  have h2 : (p2N_QT N (X : F[X]) fun i ↦ C (Fin.snoc (α := fun _ ↦ F) y 1 i)).roots =
      N (Fin.last d) • (p2N_QT (fun i ↦ N i.castSucc) (X : F[X]) fun i ↦ C (y i)).roots := by
    rw [h1, roots_pow]
  refine ⟨h2, fun r ↦ ?_⟩
  rw [← count_roots, ← count_roots, h2, Multiset.count_nsmul]

/-! ### The generating functions (G.33, G.34) -/

/-- The specialization `y_{d+1} = 1` over `ℚ`. -/
theorem p2N_sp_toQ {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℤ) :
    MvPolynomial.aeval (R := ℚ)
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℚ) MvPolynomial.X 1) (p2N_toQ (d + 1) P) =
      p2N_toQ d (p2N_sp d P) := by
  rw [p2N_aeval_toQ]
  have h : (MvPolynomial.aeval (R := ℤ)
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℚ) MvPolynomial.X 1)).toRingHom =
      (p2N_toQ d).comp (p2N_sp d).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp) fun i ↦ ?_
    refine (MvPolynomial.aeval_X _ i).trans ?_
    refine Eq.trans ?_ (congrArg (p2N_toQ d) (p2N_sp_X i)).symm
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last, map_one]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, p2N_toQ, MvPolynomial.map_X]
  exact congrFun (congrArg DFunLike.coe h) P

/-- (Appendix G l.263-269) "Dimensional reduction holds separately for both generating functions":
`𝓕_{d+1}(η, 𝐲, 1) = 𝓕_d(η, 𝐲)` and `𝓑_{d+1}(η, 𝐲, 1) = 𝓑_d(η, 𝐲)`, formal series in `η` over
`ℚ[𝐲]`. -/
theorem p2N_reduce_series (d : ℕ) :
    PowerSeries.map (MvPolynomial.aeval (R := ℚ)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℚ) MvPolynomial.X 1)).toRingHom
          (p2N_F (d + 1)) = p2N_F d ∧
      PowerSeries.map (MvPolynomial.aeval (R := ℚ)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℚ) MvPolynomial.X 1)).toRingHom
          (p2N_B (d + 1)) = p2N_B d := by
  constructor
  · ext1 n
    rw [PowerSeries.coeff_map, p2N_F, p2N_F, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with hn
    · exact map_zero _
    · refine (map_smul (MvPolynomial.aeval (R := ℚ)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin d) ℚ) MvPolynomial.X 1)) _ _).trans ?_
      rw [p2N_sp_toQ, p2N_reduce_C]
  · ext1 n
    rw [PowerSeries.coeff_map, (p2N_F_coeff.{0} (d + 1) n).2.1, (p2N_F_coeff.{0} d n).2.1]
    refine (p2N_sp_toQ _).trans ?_
    rw [p2N_reduce_C]

/-- (Appendix G l.263-269), the paper's case `𝓕_3(η, y_1, y_2, 1) = 𝓕_2(η, y_1, y_2)` and
`𝓑_3(η, y_1, y_2, 1) = 𝓑_2(η, y_1, y_2)`. -/
theorem p2N_reduce_series_three :
    PowerSeries.map (MvPolynomial.aeval (R := ℚ)
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1, 1]).toRingHom
          (p2N_F 3) = p2N_F 2 ∧
      PowerSeries.map (MvPolynomial.aeval (R := ℚ)
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1, 1]).toRingHom
          (p2N_B 3) = p2N_B 2 := by
  have h : (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ) =
      ![MvPolynomial.X 0, MvPolynomial.X 1] := by
    funext i
    fin_cases i <;> rfl
  have h1 := p2N_reduce_series 2
  rw [h, p2N_snoc_two] at h1
  exact h1

/-- Values at `y_{d+1} = 1`: `C_n^{(d+1)}(𝐲, 1) = C_n^{(d)}(𝐲)` at points of any commutative ring.
-/
theorem p2N_ev_snoc {d : ℕ} {A : Type*} [CommRing A] (y : Fin d → A) (n : ℕ) :
    p2N_ev (Fin.snoc (α := fun _ ↦ A) y 1) (p2N_C (d + 1) n) = p2N_ev y (p2N_C d n) := by
  rw [← p2N_reduce_C d n]
  have h : (MvPolynomial.aeval (R := ℤ) (Fin.snoc (α := fun _ ↦ A) y 1)).toRingHom =
      (MvPolynomial.aeval (R := ℤ) y).toRingHom.comp (p2N_sp d).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp) fun i ↦ ?_
    refine (MvPolynomial.aeval_X _ i).trans ?_
    refine Eq.trans ?_ (congrArg (MvPolynomial.aeval (R := ℤ) y) (p2N_sp_X i)).symm
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last, map_one]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, MvPolynomial.aeval_X]
  exact congrFun (congrArg DFunLike.coe h) (p2N_C (d + 1) n)

/-- `(𝐲, 1) ∈ (0, 1]^{d+1}`. -/
theorem p2N_snoc_mem {d : ℕ} (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1)
    (i : Fin (d + 1)) : Fin.snoc (α := fun _ ↦ ℝ) y 1 i ∈ Set.Ioc (0 : ℝ) 1 := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    exact ⟨one_pos, le_rfl⟩
  · rw [Fin.snoc_castSucc]
    exact hy j

/-- (Appendix G l.270-274) "For `0 < y_1, y_2 ≤ 1` the formal identities hold analytically for
`|η| < 1/4`": the convergent series satisfy `𝓕_{d+1}(η, 𝐲, 1) = 𝓕_d(η, 𝐲)` and
`𝓑_{d+1}(η, 𝐲, 1) = 𝓑_d(η, 𝐲)` there; "at `η = 1/4`" the series for `𝓕` are still summable and the
first identity holds. (Convergence and analyticity are `p2N_series_analytic`.) -/
theorem p2N_reduce_analytic {d : ℕ} (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ η : ℂ, ‖η‖ < 1 / 4 →
      (Summable fun n : ℕ ↦
        ‖((p2N_ev (Fin.snoc (α := fun _ ↦ ℝ) y 1) (p2N_C (d + 1) n) : ℝ) : ℂ) / n * η ^ n‖) ∧
      (Summable fun n : ℕ ↦
        ‖((p2N_ev (Fin.snoc (α := fun _ ↦ ℝ) y 1) (p2N_C (d + 1) n) : ℝ) : ℂ) * η ^ n‖) ∧
      p2N_Fan (Fin.snoc (α := fun _ ↦ ℝ) y 1) η = p2N_Fan y η ∧
      p2N_Ban (Fin.snoc (α := fun _ ↦ ℝ) y 1) η = p2N_Ban y η) ∧
    (Summable fun n : ℕ ↦
      |p2N_ev (Fin.snoc (α := fun _ ↦ ℝ) y 1) (p2N_C (d + 1) n) / n * (1 / 4) ^ n|) ∧
    p2N_Fan (Fin.snoc (α := fun _ ↦ ℝ) y 1) (1 / 4) = p2N_Fan y (1 / 4) := by
  have h1 := p2N_series_analytic (Fin.snoc (α := fun _ ↦ ℝ) y 1) (p2N_snoc_mem y hy)
  have hF : ∀ η : ℂ, p2N_Fan (Fin.snoc (α := fun _ ↦ ℝ) y 1) η = p2N_Fan y η := fun η ↦
    tsum_congr fun n ↦ by rw [p2N_ev_snoc]
  have hB : ∀ η : ℂ, p2N_Ban (Fin.snoc (α := fun _ ↦ ℝ) y 1) η = p2N_Ban y η := fun η ↦
    tsum_congr fun n ↦ by rw [p2N_ev_snoc]
  exact ⟨fun η hη ↦ ⟨(h1.1 η hη).1, (h1.1 η hη).2.1, hF η, hB η⟩, h1.2.2.2, hF _⟩

/-! ### The pressure (G.01, G.35, G.36) -/

/-- `y` at the couplings `(𝐊, 0)` is `(𝐲, 1)`. -/
theorem p2N_y_snoc {d : ℕ} (K : Fin d → ℝ) (k : ℝ) :
    p2N_y (Fin.snoc (α := fun _ ↦ ℝ) K k) =
      Fin.snoc (α := fun _ ↦ ℝ) (p2N_y K) (Real.exp (-4 * k)) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [p2N_y, Fin.snoc_last, Fin.snoc_last]
  · rw [p2N_y, Fin.snoc_castSucc, Fin.snoc_castSucc, p2N_y]

/-- (Appendix G l.11-13) "The anisotropic Ising ferromagnet reduces to independent square lattices
when the interlayer coupling vanishes at fixed in-plane couplings": on every torus the partition
function at `K_{d+1} = 0` is the product of the partition functions of the `c = N_{d+1}` layers. -/
theorem p2N_layers {d : ℕ} (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) :
    p2N_ZT N (Fin.snoc (α := fun _ ↦ ℝ) K 0) h =
        p2N_ZT (fun i ↦ N i.castSucc) K h ^ N (Fin.last d) ∧
      p2N_psiT N (Fin.snoc (α := fun _ ↦ ℝ) K 0) h = p2N_psiT (fun i ↦ N i.castSucc) K h := by
  have h1 : p2N_ZT N (Fin.snoc (α := fun _ ↦ ℝ) K 0) h =
      p2N_ZT (fun i ↦ N i.castSucc) K h ^ N (Fin.last d) := by
    rw [p2N_ZT_eq, p2N_ZT_eq, p2N_y_snoc, mul_zero, Real.exp_zero, p2N_reduce_torus, mul_pow,
      ← Real.exp_natCast_mul, Fin.sum_snoc, Fin.prod_univ_castSucc]
    congr 2
    push_cast
    ring
  refine ⟨h1, ?_⟩
  have h2 : ((N (Fin.last d) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have h3 := (p2N_vol_real fun i : Fin d ↦ N i.castSucc).ne'
  rw [p2N_psiT, p2N_psiT, h1, Real.log_pow, Fin.prod_univ_castSucc, Nat.cast_mul]
  field_simp

/-- `(𝐊, k) ≥ 0`. -/
theorem p2N_snoc_nonneg {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (k : ℝ) (hk : 0 ≤ k)
    (i : Fin (d + 1)) : 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) K k i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rwa [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    exact hK j

/-- (Appendix G l.273-276) "Thus for every real field
`ψ_{3D}(K_1, K_2, 0, h) = ψ_{2D}(K_1, K_2, h)`", in dimension `d + 1 → d`, `K_i ≥ 0`. -/
theorem p2N_reduce_pressure {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    p2N_psi (Fin.snoc (α := fun _ ↦ ℝ) K 0) h = p2N_psi K h := by
  rw [(p2N_directional_pressure _ (p2N_snoc_nonneg K hK 0 le_rfl) h).2.1,
    (p2N_directional_pressure K hK h).2.1, p2N_y_snoc, mul_zero, Real.exp_zero, Fin.prod_snoc,
    mul_one]
  simp only [p2N_ev_snoc]

/-- (Appendix G l.277-279) "Restoring the interactions on the `V` interlayer edges changes `log Z_V`
by at most `V K_3`", on every torus with `V = ∏ N_i` vertices. -/
theorem p2N_finite_difference {d : ℕ} (N : Fin (d + 1) → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (k h : ℝ) (hk : 0 ≤ k) :
    |Real.log (p2N_ZT N (Fin.snoc (α := fun _ ↦ ℝ) K k) h) -
        Real.log (p2N_ZT N (Fin.snoc (α := fun _ ↦ ℝ) K 0) h)| ≤ ((∏ i, N i : ℕ) : ℝ) * k := by
  rw [p2N_ZT, p2N_ZT]
  refine abs_log_sum_exp_sub_log_sum_exp_le ⟨∅, Finset.mem_univ _⟩ fun S _ ↦ ?_
  rw [add_sub_add_right_eq_sub, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, Finset.sum_const_zero, add_zero]
  rw [add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs : ∀ x : p2A_TorusSite N, |spin S x| = 1 := fun x ↦ by
    unfold spin
    split_ifs <;> simp
  have h2 : ∀ x : p2A_TorusSite N,
      |k * (spin S x * spin S (x + p2N_tu N (Fin.last d)))| = k := fun x ↦ by
    rw [abs_mul, abs_mul, hs, hs, mul_one, mul_one, abs_of_nonneg hk]
  rw [Finset.sum_congr rfl fun x _ ↦ h2 x, Finset.sum_const, Finset.card_univ, p2N_card_torus,
    nsmul_eq_mul]

/-- (Appendix G l.279-281) `|ψ_{3D}(K_1, K_2, K_3, h) - ψ_{2D}(K_1, K_2, h)| ≤ K_3`, "including at
`h = 0`", in dimension `d + 1 → d`. -/
theorem p2N_pressure_difference {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (k : ℝ) (hk : 0 ≤ k)
    (h : ℝ) : |p2N_psi (Fin.snoc (α := fun _ ↦ ℝ) K k) h - p2N_psi K h| ≤ k := by
  rw [← p2N_reduce_pressure K hK h]
  have h1 := (p2N_psiT_tendsto _ (p2N_snoc_nonneg K hK k hk) h).sub
    (p2N_psiT_tendsto _ (p2N_snoc_nonneg K hK 0 le_rfl) h)
  refine le_of_tendsto h1.abs (Eventually.of_forall fun L ↦ ?_)
  have hV := p2N_vol_real fun i : Fin (d + 1) ↦ L i + 1
  have h2 := p2N_finite_difference (fun i : Fin (d + 1) ↦ L i + 1) K k h hk
  rw [p2N_psiT, p2N_psiT, ← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV, mul_comm k]
  exact h2

/-- (Appendix G l.273-281), the paper's case, with the library's three-dimensional `pressure` and
the square-lattice pressure `p2N_psi ![K₁, K₂]`: for `K_1, K_2, K_3 ≥ 0` and every real `h`,
`ψ_{3D}(K_1, K_2, 0, h) = ψ_{2D}(K_1, K_2, h)` and
`|ψ_{3D}(K_1, K_2, K_3, h) - ψ_{2D}(K_1, K_2, h)| ≤ K_3`. -/
theorem p2N_pressure_three (K₁ K₂ K₃ h : ℝ) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (h₃ : 0 ≤ K₃) :
    pressure ![K₁, K₂, 0] h = p2N_psi ![K₁, K₂] h ∧
      |pressure ![K₁, K₂, K₃] h - p2N_psi ![K₁, K₂] h| ≤ K₃ := by
  have hK : ∀ i, 0 ≤ ![K₁, K₂] i := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  rw [← p2N_psi_three, ← p2N_psi_three, ← p2N_snoc_two, ← p2N_snoc_two K₁ K₂ K₃]
  exact ⟨p2N_reduce_pressure _ hK h, p2N_pressure_difference _ hK K₃ h₃ h⟩

end Ising3D
