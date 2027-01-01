import Ising.PaperII.Pressure.TreeExpansion.Occ
import Ising.Shared.HighField.Virial.ExpFormula

/-!
# Paper II, stage P2K: the Mayer expansion of the lattice gas

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`, l.172-197, audit B.20, B.21): (eq:occ) and
(eq:connectedexp).

Everything is proved for an arbitrary pair function: `g : Sym2 V → R` assigns to the unordered pair
`{i, j}` of positions (including `i = j`) an element of a commutative ring `R`; the paper's Mayer
function is `p2K_Fq E q`, with the values `-1` on the diagonal, `q - 1` on the edges and `0`
otherwise. Directional couplings are covered by edge-dependent values.

* `p2K_Qpair g = Σ_S z^{|S|} ∏_{{i,j} ⊆ S} (1 + g(i,j)) ∈ R[z]`, the partition function of the gas
  with at most one particle per vertex; `p2K_Qpair_Fq`: for `g = F_q` it is `Q^occ(z, q)`;
* `p2K_gasSum g T m = Σ_{x ∈ T^m} ∏_{a<b} (1 + g(x_a, x_b))`;
* `p2K_connSum g T m = Σ_{x ∈ T^m} Σ_{A ∈ 𝒢_m^c} ∏_{{a,b} ∈ E(A)} g(x_a, x_b)`, the sum over the
  connected graphs `A` on the labels `Fin m`;
* `p2K_gasSum_succ`: the recursion behind the exponential formula over every commutative ring,
  transferred from the library's theorem over `ℝ` (both sides are integer polynomials in the values
  of `g`);
* `p2K_occ`, `p2K_connectedexp`: (eq:occ), (eq:connectedexp) for a general pair function;
  `p2K_occ_exp`: `Q = exp(Σ_j c_j z^j/j!)`, the display between them; `p2K_occ_graph`,
  `p2K_connectedexp_graph` for `Q^occ` on a finite graph, and `p2K_connectedexp_torus` for the
  periodic cube.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Classical in
/-- The edge set `E(A)` of a graph on the labels `Fin m`, as a finite set of unordered pairs. -/
abbrev p2K_edges {m : ℕ} (A : SimpleGraph (Fin m)) : Finset (Sym2 (Fin m)) := blockEq_expf_edges A

section pair

variable {V : Type*} {R : Type*} [CommRing R]

/-- `Σ_{x ∈ T^m} ∏_{a<b} (1 + g(x_a, x_b))`: the labelled gas sum over positions in `T`; the product
is over the unordered pairs `{a, b}` of distinct labels. -/
def p2K_gasSum (g : Sym2 V → R) (T : Finset V) (m : ℕ) : R :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ T),
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin m)), (1 + g (e.map x))

/-- `Σ_{x ∈ T^m} Σ_{A ∈ 𝒢_m^c} ∏_{{a,b} ∈ E(A)} g(x_a, x_b)`: the connected sum over positions in
`T`; `blockRed_connGraphs m` is the set `𝒢_m^c` of the connected graphs on `m` labels. -/
def p2K_connSum (g : Sym2 V → R) (T : Finset V) (m : ℕ) : R :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ T),
    ∑ A ∈ blockRed_connGraphs m, ∏ e ∈ p2K_edges A, g (e.map x)

/-- The product over the unordered pairs of labels is the product over `a < b`. -/
theorem p2K_pairs_prod {m : ℕ} (F : Sym2 (Fin m) → R) :
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin m)), F e =
      ∏ p : Fin m × Fin m with p.1 < p.2, F s(p.1, p.2) := by
  symm
  refine Finset.prod_nbij (fun p ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact blockEq_expf_mk_mem_pairs.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp hp).2.ne⟩
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hp'
      exact absurd hp' (lt_asymm hq')
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := (blockEq_expf_mk_mem_pairs.mp (Finset.mem_coe.mp he)).2.2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩), rfl⟩
      · exact ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩),
          Sym2.eq_swap⟩
  · intro p _
    rfl

/-! ### Transfer from the reals to every commutative ring -/

/-- The gas sum commutes with ring homomorphisms. -/
theorem p2K_gasSum_map {R' : Type*} [CommRing R'] (φ : R →+* R') (g : Sym2 V → R) (T : Finset V)
    (m : ℕ) : φ (p2K_gasSum g T m) = p2K_gasSum (fun e ↦ φ (g e)) T m := by
  simp only [p2K_gasSum, map_sum, map_prod, map_add, map_one]

/-- The connected sum commutes with ring homomorphisms. -/
theorem p2K_connSum_map {R' : Type*} [CommRing R'] (φ : R →+* R') (g : Sym2 V → R) (T : Finset V)
    (m : ℕ) : φ (p2K_connSum g T m) = p2K_connSum (fun e ↦ φ (g e)) T m := by
  simp only [p2K_connSum, map_sum, map_prod]

/-- Over the reals the gas sum is the library's `blockEq_gasSum`. -/
theorem p2K_gasSum_real (g : Sym2 V → ℝ) (T : Finset V) (m : ℕ) :
    p2K_gasSum g T m = blockEq_gasSum (fun x y ↦ g s(x, y)) T m := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← blockEq_expf_pairs_prod_fin (fun x y ↦ g s(x, y)) (fun x y ↦ by rw [Sym2.eq_swap]) x]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => rfl

/-- Over the reals the connected sum is the library's `blockEq_ursellSum`. -/
theorem p2K_connSum_real (g : Sym2 V → ℝ) (T : Finset V) (m : ℕ) :
    p2K_connSum g T m = blockEq_ursellSum (fun x y ↦ g s(x, y)) T m := by
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← blockEq_expf_prod_edges_fin (blockEq_expf_edges A) (blockEq_expf_edges_subset A)]
  unfold blockEq_gweight
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have h : s(i, j) ∈ blockEq_expf_edges A ↔ A.Adj i j := blockEq_expf_mk_mem_edges
  by_cases hij : i < j <;> by_cases hA : A.Adj i j <;> simp [hij, hA, h]

/-- Two integer polynomials with the same value at every real point are equal. -/
theorem p2K_mvPolynomial_ext {σ : Type*} (p q : MvPolynomial σ ℤ)
    (h : ∀ c : σ → ℝ, MvPolynomial.aeval c p = MvPolynomial.aeval c q) : p = q := by
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  refine MvPolynomial.funext fun c ↦ ?_
  have h1 := h c
  rwa [MvPolynomial.aeval_def, MvPolynomial.aeval_def, algebraMap_int_eq,
    ← MvPolynomial.eval_map, ← MvPolynomial.eval_map] at h1

/-- **The recursion behind the exponential formula, over every commutative ring**: with
`W_m = p2K_gasSum g T m` and `c_m = p2K_connSum g T m`,
`W_{n+1} = Σ_{k ≤ n} binom(n, k) c_{k+1} W_{n-k}` (the sum over lattice vertices factors over the
connected components; here the component of one fixed label is singled out; the sum over all set
partitions is `p2X_set_partitions`). -/
theorem p2K_gasSum_succ (g : Sym2 V → R) (T : Finset V) (n : ℕ) :
    p2K_gasSum g T (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (p2K_connSum g T (k + 1) * p2K_gasSum g T (n - k)) := by
  -- the universal identity in `ℤ[X_e : e ∈ Sym2 V]`
  have huniv : p2K_gasSum (fun e : Sym2 V ↦ (MvPolynomial.X e : MvPolynomial (Sym2 V) ℤ)) T
      (n + 1) = ∑ k ∈ Finset.range (n + 1), (n.choose k : MvPolynomial (Sym2 V) ℤ) *
        (p2K_connSum (fun e ↦ MvPolynomial.X e) T (k + 1) *
          p2K_gasSum (fun e ↦ MvPolynomial.X e) T (n - k)) := by
    refine p2K_mvPolynomial_ext _ _ fun c ↦ ?_
    have h1 := p2K_gasSum_map (MvPolynomial.aeval (R := ℤ) c).toRingHom
      (fun e : Sym2 V ↦ (MvPolynomial.X e : MvPolynomial (Sym2 V) ℤ)) T
    have h2 := p2K_connSum_map (MvPolynomial.aeval (R := ℤ) c).toRingHom
      (fun e : Sym2 V ↦ (MvPolynomial.X e : MvPolynomial (Sym2 V) ℤ)) T
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h1 h2
    simp only [map_sum, map_mul, map_natCast, h1, h2]
    simp only [p2K_gasSum_real, p2K_connSum_real]
    exact blockEq_expf_gasSum_succ _ (fun x y ↦ by rw [Sym2.eq_swap]) T n
  have h := congrArg (MvPolynomial.aeval (R := ℤ) g) huniv
  have h1 := p2K_gasSum_map (MvPolynomial.aeval (R := ℤ) g).toRingHom
    (fun e : Sym2 V ↦ (MvPolynomial.X e : MvPolynomial (Sym2 V) ℤ)) T
  have h2 := p2K_connSum_map (MvPolynomial.aeval (R := ℤ) g).toRingHom
    (fun e : Sym2 V ↦ (MvPolynomial.X e : MvPolynomial (Sym2 V) ℤ)) T
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h1 h2
  simpa only [map_sum, map_mul, map_natCast, h1, h2] using h

/-- The gas sum over no labels is `1`. -/
theorem p2K_gasSum_zero (g : Sym2 V → R) (T : Finset V) : p2K_gasSum g T 0 = 1 := by
  have h : blockEq_expf_pairs (∅ : Finset (Fin 0)) = ∅ := rfl
  simp [p2K_gasSum, h]

/-! ### The partition function of the gas -/

variable [Fintype V] [DecidableEq V]

/-- The grand canonical partition function `Σ_{S ⊆ V} z^{|S|} ∏_{{i,j} ⊆ S} (1 + g(i, j))` of the
lattice gas with at most one particle per vertex and the pair Boltzmann factors `1 + g(i, j)`, a
polynomial in `z`. -/
def p2K_Qpair (g : Sym2 V → R) : R[X] :=
  ∑ S : Finset V, monomial S.card (∏ e ∈ blockEq_expf_pairs S, (1 + g e))

/-- The constant term of the partition function is `1`. -/
theorem p2K_Qpair_coeff_zero (g : Sym2 V → R) : (p2K_Qpair g).coeff 0 = 1 := by
  rw [p2K_Qpair, finsetSum_coeff, Finset.sum_eq_single ∅]
  · have h : blockEq_expf_pairs (∅ : Finset V) = ∅ := rfl
    rw [h, Finset.prod_empty, Finset.card_empty, coeff_monomial_same]
  · intro S _ hS
    exact coeff_monomial_of_ne _ fun h ↦ hS (Finset.card_eq_zero.mp h.symm)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

omit [Fintype V] in
/-- For distinct positions the product over the pairs of labels is the product over the pairs of
occupied vertices. -/
theorem p2K_gasProd_of_injective (g : Sym2 V → R) {m : ℕ} (x : Fin m → V)
    (hx : Function.Injective x) :
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin m)), (1 + g (e.map x)) =
      ∏ e ∈ blockEq_expf_pairs (Finset.univ.image x), (1 + g e) := by
  have h : blockEq_expf_pairs (Finset.univ.image x) =
      (blockEq_expf_pairs (Finset.univ : Finset (Fin m))).image (Sym2.map x) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [blockEq_expf_mk_mem_pairs, Finset.mem_image, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, -, rfl⟩, ⟨b, -, rfl⟩, hab⟩
        exact ⟨s(a, b), blockEq_expf_mk_mem_pairs.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hab (by rw [h])⟩, rfl⟩
      · rintro ⟨e, he, heq⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab := (blockEq_expf_mk_mem_pairs.mp he).2.2
          rw [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨a, Finset.mem_univ _, rfl⟩, ⟨b, Finset.mem_univ _, rfl⟩, hx.ne hab⟩
          · exact ⟨⟨b, Finset.mem_univ _, rfl⟩, ⟨a, Finset.mem_univ _, rfl⟩, hx.ne hab.symm⟩
  rw [h, Finset.prod_image fun a _ b _ hab ↦ Sym2.map.injective hx hab]

omit [Fintype V] [DecidableEq V] in
/-- "The diagonal value excludes repeated vertices": if `g(i, i) = -1`, the product vanishes when
two labels have the same position. -/
theorem p2K_gasProd_of_not_injective (g : Sym2 V → R) (hg : ∀ i, g s(i, i) = -1) {m : ℕ}
    (x : Fin m → V) (hx : ¬ Function.Injective x) :
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin m)), (1 + g (e.map x)) = 0 := by
  rw [Function.Injective] at hx
  push Not at hx
  obtain ⟨a, b, hab, hne⟩ := hx
  refine Finset.prod_eq_zero (i := s(a, b)) (blockEq_expf_mk_mem_pairs.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩) ?_
  rw [Sym2.map_mk, hab, hg, add_neg_cancel]

/-- A set `S` of `m` vertices is the image of exactly `m!` position vectors (the orderings of
`S`). -/
theorem p2K_card_orderings {m : ℕ} (S : Finset V) (hS : S.card = m) :
    ((Finset.univ : Finset (Fin m → V)).filter fun x ↦
      Finset.univ.image x = S ∧ Function.Injective x).card = m.factorial := by
  have hcard : Fintype.card (Fin m ↪ S) = m.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hS, Nat.descFactorial_self]
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun e _ ↦ fun k ↦ (e k : V)) ?_ ?_ ?_
  · intro e _
    rw [Finset.mem_filter]
    have hinj : Function.Injective fun k ↦ (e k : V) :=
      fun a b hab ↦ e.injective (Subtype.ext hab)
    refine ⟨Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_ ?_, hinj⟩
    · intro p hp
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      exact (e k).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hS]
  · intro e₁ _ e₂ _ h
    exact DFunLike.ext _ _ fun k ↦ Subtype.ext (congrFun h k)
  · intro x hx
    obtain ⟨-, himg, hinj⟩ := Finset.mem_filter.mp hx
    have hmem : ∀ k, x k ∈ S := fun k ↦ himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ k)
    exact ⟨⟨fun k ↦ ⟨x k, hmem k⟩, fun a b hab ↦ hinj (congrArg Subtype.val hab)⟩,
      Finset.mem_univ _, rfl⟩

/-- **(eq:occ), coefficientwise and without division** (App. B l.172-180, audit B.20): if
`g(i, i) = -1`, then `m! [z^m] Q = Σ_{i_1,…,i_m ∈ V} ∏_{a<b} (1 + g(i_a, i_b))`: "each ordering of
`m` distinct vertices gives the weight" of the set. -/
theorem p2K_occ_coeff (g : Sym2 V → R) (hg : ∀ i, g s(i, i) = -1) (m : ℕ) :
    (m.factorial : R) * (p2K_Qpair g).coeff m = p2K_gasSum g Finset.univ m := by
  rw [p2K_gasSum, Fintype.piFinset_univ,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : Fin m → V ↦ Finset.univ.image x) fun _ _ ↦ Finset.mem_univ _,
    p2K_Qpair, finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hterm : ∀ x ∈ (Finset.univ : Finset (Fin m → V)).filter fun x ↦ Finset.univ.image x = S,
      ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin m)), (1 + g (e.map x)) =
        if Function.Injective x then ∏ e ∈ blockEq_expf_pairs S, (1 + g e) else 0 := by
    intro x hx
    split_ifs with hinj
    · rw [p2K_gasProd_of_injective g x hinj, (Finset.mem_filter.1 hx).2]
    · exact p2K_gasProd_of_not_injective g hg x hinj
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, Finset.filter_filter,
    nsmul_eq_mul]
  rcases eq_or_ne S.card m with hS | hS
  · rw [p2K_card_orderings S hS, hS, coeff_monomial_same]
  · rw [coeff_monomial_of_ne _ hS.symm, mul_zero]
    have hempty : (Finset.univ : Finset (Fin m → V)).filter
        (fun x ↦ Finset.univ.image x = S ∧ Function.Injective x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x - ⟨himg, hinj⟩
      apply hS
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **(eq:occ)** for a general pair function with `g(i, i) = -1` over a `ℚ`-algebra, as an identity
of power series in `z`:
`Q(z) = Σ_{m ≥ 0} (z^m/m!) Σ_{i_1,…,i_m} ∏_{a<b} (1 + g(i_a, i_b))`. -/
theorem p2K_occ [Algebra ℚ R] (g : Sym2 V → R) (hg : ∀ i, g s(i, i) = -1) :
    ((p2K_Qpair g : R[X]) : PowerSeries R) =
      PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • p2K_gasSum g Finset.univ m := by
  ext m
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, ← p2K_occ_coeff g hg m, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero), one_smul]

/-- The logarithmic coefficients of the partition function: for a pair function with
`g(i, i) = -1` over a `ℚ`-algebra and `m ≥ 1`,
`H_m[Q] = (1/(m-1)!) Σ_{i_1,…,i_m} Σ_{A ∈ 𝒢_m^c} ∏_{{a,b} ∈ E(A)} g(i_a, i_b)`. -/
theorem p2K_H_connected [Algebra ℚ R] (g : Sym2 V → R) (hg : ∀ i, g s(i, i) = -1) (m : ℕ)
    (hm : 1 ≤ m) :
    p2B_H (p2K_Qpair g) m =
      ((m - 1).factorial : ℚ)⁻¹ • p2K_connSum g Finset.univ m := by
  set S : PowerSeries R := PowerSeries.mk fun m ↦
    if m = 0 then 0 else ((m - 1).factorial : ℚ)⁻¹ • p2K_connSum g Finset.univ m with hS
  have key : S = p2B_logDer (p2K_Qpair g) := by
    refine p2B_logDer_unique _ (p2K_Qpair_coeff_zero g) S ?_
    ext n
    rcases n with _ | n
    · rw [Polynomial.coeff_coe, coeff_X_mul_zero, PowerSeries.coeff_mul]
      simp [hS]
    · rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_X_mul,
        coeff_derivative]
      have h0 : PowerSeries.coeff 0 S = 0 := by simp [hS]
      rw [h0, zero_mul, add_zero]
      have hrec := p2K_gasSum_succ g (Finset.univ : Finset V) n
      rw [← p2K_occ_coeff g hg (n + 1)] at hrec
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h2 : (n.factorial : ℚ) • ((p2K_Qpair g).coeff (n + 1) * ((n : R) + 1)) =
          ((n + 1).factorial : R) * (p2K_Qpair g).coeff (n + 1) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.factorial_succ]
        push_cast
        ring
      have h3 : (n.factorial : ℚ) • ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (k + 1) S *
            PowerSeries.coeff (n + 1 - (k + 1)) (p2K_Qpair g : PowerSeries R) =
          ((n + 1).factorial : R) * (p2K_Qpair g).coeff (n + 1) := by
        rw [hrec, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hS, PowerSeries.coeff_mk, Polynomial.coeff_coe]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right]
        rw [show k + 1 - 1 = k from rfl]
        rw [← p2K_occ_coeff g hg (n - k), smul_mul_assoc, smul_smul]
        have h4 : (n.factorial : ℚ) * (k.factorial : ℚ)⁻¹ =
            ((n.choose k * (n - k).factorial : ℕ) : ℚ) := by
          rw [mul_inv_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
          have h5 := Nat.choose_mul_factorial_mul_factorial hk'
          rw [← h5]
          push_cast
          ring
        rw [h4, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
        push_cast
        ring
      have h6 := h3.trans h2.symm
      have h7 := congrArg (fun r ↦ (n.factorial : ℚ)⁻¹ • r) h6
      simpa only [smul_smul, inv_mul_cancel₀ hnf, one_smul] using h7
  rw [p2B_H, ← key, hS, PowerSeries.coeff_mk]
  simp only [show m ≠ 0 by omega, ↓reduceIte]

/-- **(eq:connectedexp)** (App. B l.181-197, audit B.21) for a general pair function with
`g(i, i) = -1` over a `ℚ`-algebra: for every `m`,
`[z^m] log Q(z) = (1/m!) Σ_{i_1,…,i_m} Σ_{A ∈ 𝒢_m^c} ∏_{{a,b} ∈ E(A)} g(i_a, i_b)`, with the formal
logarithm. (For `m = 0` both sides vanish: there is no connected graph on no label.) -/
theorem p2K_connectedexp [Algebra ℚ R] (g : Sym2 V → R) (hg : ∀ i, g s(i, i) = -1) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.logOf (p2K_Qpair g : PowerSeries R)) =
      (m.factorial : ℚ)⁻¹ • p2K_connSum g Finset.univ m := by
  rw [p2B_log_eq _ (p2K_Qpair_coeff_zero g), PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : blockRed_connGraphs 0 = ∅ := by
      classical
      exact Finset.filter_eq_empty_iff.mpr fun H _ hc ↦ hc.nonempty.elim Fin.elim0
    simp [p2K_connSum, h0]
  · rw [p2K_H_connected g hg m hm, smul_smul]
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    rw [mul_inv]

/-- **The exponential formula** (App. B l.181-193): for a general pair function with `g(i, i) = -1`
over a `ℚ`-algebra, the partition function is the exponential of the series of the total connected
weights `c_j = Σ_{i_1,…,i_j} Σ_{A ∈ 𝒢_j^c} ∏_{{a,b} ∈ E(A)} g(i_a, i_b)`:
`Q(z) = exp(Σ_{j ≥ 1} (c_j/j!) z^j)` (the term `j = 0` vanishes). -/
theorem p2K_occ_exp [Algebra ℚ R] (g : Sym2 V → R) (hg : ∀ i, g s(i, i) = -1) :
    (p2K_Qpair g : PowerSeries R) = (PowerSeries.exp R).subst
      (PowerSeries.mk fun j ↦ (j.factorial : ℚ)⁻¹ • p2K_connSum g Finset.univ j) := by
  set Cs : PowerSeries R :=
    PowerSeries.mk fun j ↦ (j.factorial : ℚ)⁻¹ • p2K_connSum g Finset.univ j with hCs
  have hc0 : p2K_connSum g Finset.univ 0 = 0 := by
    classical
    have h0 : blockRed_connGraphs 0 = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun H _ hc ↦ hc.nonempty.elim Fin.elim0
    simp [p2K_connSum, h0]
  have hCs0 : PowerSeries.constantCoeff Cs = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCs, PowerSeries.coeff_mk, hc0, smul_zero]
  have hsub : PowerSeries.HasSubst Cs := PowerSeries.HasSubst.of_constantCoeff_zero' hCs0
  set E : PowerSeries R := (PowerSeries.exp R).subst Cs with hE
  have hE1 : PowerSeries.derivative E = PowerSeries.derivative Cs * E := by
    rw [hE, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, mul_comm]
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := R) (S := R)
      (a := Cs) hCs0 (PowerSeries.exp R)
    simp only [PowerSeries.constantCoeff_exp, map_one] at this
    exact this
  have hQ1 : PowerSeries.derivative (p2K_Qpair g : PowerSeries R) =
      PowerSeries.derivative Cs * (p2K_Qpair g : PowerSeries R) := by
    have h1 : p2B_logDer (p2K_Qpair g) = PowerSeries.X * PowerSeries.derivative Cs := by
      ext m
      rcases m with _ | m
      · rw [show PowerSeries.coeff 0 (p2B_logDer (p2K_Qpair g)) = 0 from p2B_H_zero _]
        simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        refine (p2K_H_connected g hg (m + 1) (by omega)).trans ?_
        rw [hCs, PowerSeries.coeff_mk, show m + 1 - 1 = m from rfl, mul_comm,
          show ((m : R) + 1) = ((m + 1 : ℕ) : R) by push_cast; rfl, ← nsmul_eq_mul,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        congr 1
        rw [Nat.factorial_succ]
        have h2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
        push_cast at h2 ⊢
        field_simp
    have h2 := p2B_logDer_spec (p2K_Qpair g) (p2K_Qpair_coeff_zero g)
    rw [h1, Polynomial.coe_mul, Polynomial.coe_X, ← PowerSeries.derivative_coe] at h2
    ext m
    have h3 := congrArg (PowerSeries.coeff (m + 1)) h2
    rw [mul_left_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, mul_comm] at h3
    exact h3.symm
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Polynomial.coeff_coe, p2K_Qpair_coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hE0]
    · have e1 := congrArg (PowerSeries.coeff n) hQ1
      have e2 := congrArg (PowerSeries.coeff n) hE1
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e1 e2
      have hsum : ∑ k ∈ Finset.range n.succ, PowerSeries.coeff k (PowerSeries.derivative Cs) *
          PowerSeries.coeff (n - k) (p2K_Qpair g : PowerSeries R) =
          ∑ k ∈ Finset.range n.succ, PowerSeries.coeff k (PowerSeries.derivative Cs) *
            PowerSeries.coeff (n - k) E :=
        Finset.sum_congr rfl fun k _ ↦ by rw [ih (n - k) (by omega)]
      have h3 := e1.trans (hsum.trans e2.symm)
      have h4 : ∀ a : R, (((n + 1 : ℕ) : ℚ)⁻¹) • (a * ((n : R) + 1)) = a := by
        intro a
        rw [mul_comm, show ((n : R) + 1) = ((n + 1 : ℕ) : R) by push_cast; rfl, ← nsmul_eq_mul,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [← h4 (PowerSeries.coeff (n + 1) (p2K_Qpair g : PowerSeries R)), h3, h4]
end pair

/-! ### The Mayer function of the lattice gas -/

section graph

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R]

/-- The Mayer function `F_q` of the lattice gas on the graph with edge set `E` (App. B l.172-174):
`F_q(i, i) = -1`, `F_q(i, j) = q - 1` for `i ∼ j`, and `F_q(i, j) = 0` otherwise. -/
def p2K_Fq (E : Finset (Sym2 V)) (q : R) (e : Sym2 V) : R :=
  if e.IsDiag then -1 else if e ∈ E then q - 1 else 0

/-- The diagonal value of the Mayer function. -/
theorem p2K_Fq_diag (E : Finset (Sym2 V)) (q : R) (i : V) : p2K_Fq E q s(i, i) = -1 := by
  simp [p2K_Fq]

/-- The factors `1 + F_q` are `0` on the diagonal, `q` on the edges and `1` otherwise
(App. B l.230-231). -/
theorem p2K_one_add_Fq (E : Finset (Sym2 V)) (q : R) (e : Sym2 V) :
    1 + p2K_Fq E q e = if e.IsDiag then 0 else if e ∈ E then q else 1 := by
  unfold p2K_Fq
  split_ifs <;> ring

variable [Fintype V]

/-- For the Mayer function `F_q` of a simple graph the partition function of the gas is
`Q^occ(z, q) = Σ_S z^{|S|} q^{e(S)}`. -/
theorem p2K_Qpair_Fq (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (q : R) :
    p2K_Qpair (p2K_Fq E q) = p2K_QoccF E q := by
  rw [p2K_QoccF_eq, p2K_Qpair]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have h1 : ∀ e ∈ blockEq_expf_pairs S, 1 + p2K_Fq E q e = if e ∈ E then q else 1 := by
    intro e he
    have hd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    rw [p2K_one_add_Fq]
    simp only [hd, ↓reduceIte]
  rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, exAF_edgesIn]
  congr 2
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_filter, Finset.mem_filter, blockEq_expf_mk_mem_pairs, Sym2.ball]
    constructor
    · rintro ⟨⟨ha, hb, -⟩, he⟩
      exact ⟨he, ha, hb⟩
    · rintro ⟨he, ha, hb⟩
      exact ⟨⟨ha, hb, fun h ↦ hE _ he (Sym2.mk_isDiag_iff.mpr h)⟩, he⟩

/-- **(eq:occ)** (App. B l.172-180, audit B.20) on a finite simple graph and over a `ℚ`-algebra (for
instance `q` complex, or an indeterminate over `ℚ`):
`Q^occ(z, q) = Σ_{m ≥ 0} (z^m/m!) Σ_{i_1,…,i_m} ∏_{a<b} (1 + F_q(i_a, i_b))`, as power series in
`z`. -/
theorem p2K_occ_graph [Algebra ℚ R] (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (q : R) :
    ((p2K_QoccF E q : R[X]) : PowerSeries R) = PowerSeries.mk fun m ↦
      (m.factorial : ℚ)⁻¹ • ∑ x : Fin m → V,
        ∏ p : Fin m × Fin m with p.1 < p.2, (1 + p2K_Fq E q s(x p.1, x p.2)) := by
  rw [← p2K_Qpair_Fq E hE, p2K_occ _ (p2K_Fq_diag E q)]
  congr 1
  funext m
  congr 1
  rw [p2K_gasSum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun x _ ↦ p2K_pairs_prod fun e ↦ 1 + p2K_Fq E q (e.map x)

/-- **(eq:connectedexp)** (App. B l.181-197, audit B.21) on a finite simple graph:
`[z^m] log Q^occ(z, q) = (1/m!) Σ_{i_1,…,i_m} Σ_{A ∈ 𝒢_m^c} ∏_{{a,b} ∈ E(A)} F_q(i_a, i_b)`. -/
theorem p2K_connectedexp_graph [Algebra ℚ R] (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (q : R) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.logOf (p2K_QoccF E q : PowerSeries R)) =
      (m.factorial : ℚ)⁻¹ • ∑ x : Fin m → V,
        ∑ A ∈ blockRed_connGraphs m, ∏ e ∈ p2K_edges A, p2K_Fq E q (e.map x) := by
  rw [← p2K_Qpair_Fq E hE, p2K_connectedexp _ (p2K_Fq_diag E q), p2K_connSum,
    Fintype.piFinset_univ]

end graph

/-- **(eq:occ) and (eq:connectedexp) on the periodic cube** (App. B l.172-197, audit B.20, B.21):
for `L ≥ 3`, over a `ℚ`-algebra `R` and `q ∈ R`, with the Mayer function of the nearest-neighbour
graph of the torus. -/
theorem p2K_connectedexp_torus (L : ℕ) [NeZero L] (hL : 3 ≤ L) {R : Type*} [CommRing R]
    [Algebra ℚ R] (q : R) :
    (((p2K_QoccF (infraEdges L) q : R[X]) : PowerSeries R) = PowerSeries.mk fun m ↦
      (m.factorial : ℚ)⁻¹ • ∑ x : Fin m → InfraSite L,
        ∏ p : Fin m × Fin m with p.1 < p.2,
          (1 + p2K_Fq (infraEdges L) q s(x p.1, x p.2))) ∧
    ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.logOf (p2K_QoccF (infraEdges L) q : PowerSeries R)) =
      (m.factorial : ℚ)⁻¹ • ∑ x : Fin m → InfraSite L,
        ∑ A ∈ blockRed_connGraphs m, ∏ e ∈ p2K_edges A, p2K_Fq (infraEdges L) q (e.map x) :=
  ⟨p2K_occ_graph _ (p2K_torus_loopless L hL) q,
    p2K_connectedexp_graph _ (p2K_torus_loopless L hL) q⟩

end

end Ising3D
