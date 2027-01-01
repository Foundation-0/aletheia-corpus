import Ising.PaperII.MagneticField.Transforms.PhiDefs
import Ising.Shared.Lattice.Graphs.FiniteGraphIdentities
import Ising.Shared.Lattice.Series.TorusHtMain
import Ising.Shared.Theta.Products.BulkModTwoTorus
import Ising.PaperII.Cubic.FiniteGraphs.Graph

/-!
# Stage ExAI (first part): the normalisation of the torus partition function in a field

`cubic_ising_onsager.tex`, equations `field:source-poly` and `field:normalization`
(tex l.765-772, inventory J63). For the cubic torus `T_L = (ℤ/L)³` of volume `N = L³`:

* `exAI_nm_even_card_odd`: the handshaking identity, `|∂A|` is even, so that
  `P_L(v, q) = ∑_A v^{|A|} q^{|∂A|/2}` is a polynomial with exact exponents;
* `exAI_nm_partition`: `Z_{T_L}(K, h) = 2^N (cosh K)^{3N} (cosh h)^N P_L(tanh K, tanh² h)` for
  `L ≥ 3`, where `Z_{T_L}(K, h)` is the library's partition function `quickSb_Z` of the torus
  graph with coupling `K` on every edge and field `h` at every site;
* `exAI_nm_q0`: `P_L(v, 0)` is the even-subgraph polynomial `torusHtPoly L` of the torus.

Auxiliary statements: `exAI_nm_inc_eq` (the number of ends of a non-diagonal edge at a site is
the indicator of incidence), `exAI_nm_bdry_eq` (the boundary `quickSb_bdry` of a set of torus
edges is the odd boundary `exAI_odd`), `exAI_nm_half_eq_zero_iff` (`|∂A|/2 = 0` iff every site
has even degree in `A`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The number of ends of an edge `e` that is not a loop at the vertex `i` is `1` if `i` lies on
`e` and `0` otherwise. -/
theorem exAI_nm_inc_eq {V : Type*} [DecidableEq V] (i : V) {e : Sym2 V} (he : ¬ e.IsDiag) :
    quickSb_inc i e = if i ∈ e then 1 else 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ he (Sym2.mk_isDiag_iff.2 h)
    simp only [quickSb_inc, Sym2.lift_mk, Sym2.mem_iff]
    by_cases h1 : a = i
    · have h2 : ¬ b = i := fun h ↦ hab (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : b = i
      · simp [h1, h2]
      · have h3 : ¬ i = a := fun h ↦ h1 h.symm
        have h4 : ¬ i = b := fun h ↦ h2 h.symm
        simp [h1, h2, h3, h4]

/-- For a set `F` of edges of the torus `T_L`, `L ≥ 2`, the boundary `quickSb_bdry` (the sites
of odd `F`-degree, the degree counting ends) is the odd boundary `exAI_odd L F`. -/
theorem exAI_nm_bdry_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {F : Finset (Sym2 (InfraSite L))} (hF : F ⊆ infraEdges L) :
    quickSb_bdry (Finset.univ : Finset (InfraSite L)) id F = exAI_odd L F := by
  rw [quickSb_bdry, exAI_odd]
  refine Finset.filter_congr fun i _ ↦ ?_
  have hsum : ∑ e ∈ F, quickSb_inc i (id e) = (F.filter fun e ↦ i ∈ e).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun e he ↦
      exAI_nm_inc_eq i (bulkModTwo_edges_not_isDiag L hL e (hF he))
  rw [hsum]

/-- The handshaking identity on the torus `T_L`, `L ≥ 2`: the odd boundary of a set of edges has
an even number of sites. -/
theorem exAI_nm_even_card_odd {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {A : Finset (Sym2 (InfraSite L))} (hA : A ⊆ infraEdges L) : Even (exAI_odd L A).card := by
  rw [exAI_odd_eq_bdry]
  exact cubAA_even_card_bdry A fun e he ↦ bulkModTwo_edges_not_isDiag L hL e (hA he)

/-- For a set `A` of edges of the torus `T_L`, `L ≥ 2`, the exponent `|∂A|/2` vanishes if and
only if every site has even degree in `A`. -/
theorem exAI_nm_half_eq_zero_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {A : Finset (Sym2 (InfraSite L))} (hA : A ⊆ infraEdges L) :
    (exAI_odd L A).card / 2 = 0 ↔
      ∀ v : InfraSite L, Even (A.filter (fun e ↦ v ∈ e)).card := by
  obtain ⟨k, hk⟩ := exAI_nm_even_card_odd hL hA
  have h1 : (exAI_odd L A).card / 2 = 0 ↔ exAI_odd L A = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  rw [h1, exAI_odd, Finset.filter_eq_empty_iff]
  exact ⟨fun h v ↦ Nat.not_odd_iff_even.1 (h (Finset.mem_univ v)),
    fun h v _ ↦ Nat.not_odd_iff_even.2 (h v)⟩

/-- Equation `field:normalization` (tex l.769-772): for `L ≥ 3` and all real `K`, `h`,
`Z_{T_L}(K, h) = 2^N (cosh K)^{3N} (cosh h)^N P_L(tanh K, tanh² h)`, `N = L³`. -/
theorem exAI_nm_partition {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    quickSb_Z (Finset.univ : Finset (InfraSite L)) (infraEdges L) id (fun _ ↦ K) (fun _ ↦ h) =
      2 ^ (L ^ 3) * Real.cosh K ^ (3 * L ^ 3) * Real.cosh h ^ (L ^ 3) *
        MvPolynomial.aeval ![Real.tanh K, Real.tanh h ^ 2] (exAI_P L) := by
  have h2 : 2 ≤ L := le_trans (by norm_num) hL
  rw [(quickSb_identities Finset.univ (infraEdges L) id (fun _ ↦ K) (fun _ ↦ h)).2,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, bulkModTwo_card_site,
    bulkModTwo_card_edges L hL]
  congr 1
  rw [quickSb_R, exAI_P, map_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hF2 : F ⊆ infraEdges L := Finset.mem_powerset.1 hF
  obtain ⟨k, hk⟩ := exAI_nm_even_card_odd h2 hF2
  have hk2 : (exAI_odd L F).card / 2 = k := by omega
  rw [Finset.prod_const, Finset.prod_const, exAI_nm_bdry_eq h2 hF2, map_mul, map_pow, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, hk2, hk, ← two_mul, pow_mul]
  rfl

/-- The specialisation `q = 0` of `P_L(v, q)` is the even-subgraph polynomial of the torus
(tex l.768-769), for `L ≥ 2`. -/
theorem exAI_nm_q0 {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 0] (exAI_P L) = torusHtPoly L := by
  rw [exAI_P, torusHtPoly, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hA2 : A ⊆ infraEdges L := Finset.mem_powerset.1 hA
  have hiff := exAI_nm_half_eq_zero_iff hL hA2
  rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have h0 : (![(Polynomial.X : Polynomial ℤ), 0] : Fin 2 → Polynomial ℤ) 0 = Polynomial.X := rfl
  have h1 : (![(Polynomial.X : Polynomial ℤ), 0] : Fin 2 → Polynomial ℤ) 1 = 0 := rfl
  rw [h0, h1]
  split_ifs with hev
  · rw [hiff.2 hev, pow_zero, mul_one]
  · have hne : (exAI_odd L A).card / 2 ≠ 0 := fun h ↦ hev (hiff.1 h)
    rw [zero_pow hne, mul_zero]

end

end Ising3D
