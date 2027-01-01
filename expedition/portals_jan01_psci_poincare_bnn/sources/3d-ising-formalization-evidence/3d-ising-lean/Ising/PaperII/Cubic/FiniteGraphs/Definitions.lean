import Ising.Shared.Lattice.Currents.CurrentExpansion

/-!
# Per-edge even-subgraph and source polynomials of a finite graph (stage AA, definitions)

Definitions of Section 1 and Section 2 of `manuscript/cubic_ising_ams.tex` (tex 59-194) for a
general finite graph. A finite graph is an edge set `E : Finset (Sym2 V)` on an ambient vertex
type `V` (the library's convention, as for `evenDetEnum`, `torusHtGraphSeries` and
`graphGibbs`); the variable of the edge `e` is `X e` with `e : Sym2 V`. Where a vertex set is
needed (spin sums, partition function) it is a finite set `Vs : Finset V` containing the
endpoints of the edges, and a spin configuration `σ : Vs → {±1}` is encoded, as in the library,
by its set `T ⊆ Vs` of minus spins (`spin T v`, `pairSpin T e`).

* `cubAA_deg A v`, `cubAA_verts A`, `cubAA_bdry A`: degree, vertex set and boundary `∂A` of an
  edge set;
* `cubAA_P E` and `cubAA_N E S`: the even-subgraph polynomial `P_G(x)` and the source
  polynomial `N_G(S; x)` in `ℤ[x_e]` (Definition 1.1, tex 117-140);
* `cubAA_C E S = N_G(S) / P_G` in `ℤ[[x_e]]`, the source correlation;
* `cubAA_logP E = log P_G(x)` in `ℚ[[x_e]]` and `cubAA_lam ν = λ(ν)` (tex 173-194);
* `cubAA_multDeg`, `cubAA_IsEvenMult`, `cubAA_IsConn`: incident multiplicity, evenness and
  connectedness of the support of an edge multiplicity;
* `cubAA_Z Vs E K`: the zero-field Ising partition function `Z_G(K)` (tex 149-168);
* `cubAA_dir`: the coordinate direction of a nearest-neighbour pair of `ℤ³`;
* `cubAA_ordVar i f`: the order `ord_{x_i} f` in one variable (tex 96-101);
* `cubAA_trunc F`: the ring endomorphism of `R[[x]]` setting the variables outside `F` to zero.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Degrees, vertices and boundary of an edge set -/

/-- The degree `deg_A(v)` of the vertex `v` in the edge set `A`: the number of edges of `A`
containing `v`. -/
def cubAA_deg (A : Finset (Sym2 V)) (v : V) : ℕ :=
  (A.filter fun e ↦ v ∈ e).card

/-- The vertices incident with the edge set `A`. -/
def cubAA_verts (A : Finset (Sym2 V)) : Finset V :=
  A.biUnion fun e ↦ e.toFinset

/-- The boundary `∂A = {v : deg_A(v) is odd}` of the edge set `A` (Definition 1.1, tex 120-124);
a vertex of odd degree is incident with `A`, so `∂A` is a finite set of vertices. -/
def cubAA_bdry (A : Finset (Sym2 V)) : Finset V :=
  (cubAA_verts A).filter fun v ↦ Odd (cubAA_deg A v)

/-! ### The graph polynomials -/

/-- The even-subgraph polynomial `P_G(x) = Σ_{A ⊆ E, ∂A = ∅} x^A`, `x^A = ∏_{e ∈ A} x_e`, with an
independent variable `x_e = X e` for every edge (Definition 1.1, tex 125-133). -/
def cubAA_P (E : Finset (Sym2 V)) : MvPolynomial (Sym2 V) ℤ :=
  ∑ A ∈ E.powerset.filter (fun A ↦ cubAA_bdry A = ∅), ∏ e ∈ A, MvPolynomial.X e

/-- The source polynomial `N_G(S; x) = Σ_{A ⊆ E, ∂A = S} x^A` (Definition 1.1, tex 125-133). -/
def cubAA_N (E : Finset (Sym2 V)) (S : Finset V) : MvPolynomial (Sym2 V) ℤ :=
  ∑ A ∈ E.powerset.filter (fun A ↦ cubAA_bdry A = S), ∏ e ∈ A, MvPolynomial.X e

/-- The source correlation `C_G(S; x) = N_G(S; x) / P_G(x) ∈ ℤ[[x]]` (Definition 1.1,
tex 134-137): the product of `N_G(S)` with the inverse of the unit `P_G` (constant term `1`). -/
def cubAA_C (E : Finset (Sym2 V)) (S : Finset V) : MvPowerSeries (Sym2 V) ℤ :=
  (cubAA_N E S : MvPowerSeries (Sym2 V) ℤ) *
    MvPowerSeries.invOfUnit (cubAA_P E : MvPowerSeries (Sym2 V) ℤ) 1

/-- The formal logarithm `log P_G(x) = Σ_{r ≥ 1} (-1)^{r+1} (P_G - 1)^r / r` in `ℚ[[x]]`
(tex 182-186), as the substitution of `P_G - 1` into `log (1 + X)`. -/
def cubAA_logP (E : Finset (Sym2 V)) : MvPowerSeries (Sym2 V) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E) : MvPowerSeries (Sym2 V) ℚ) - 1)

/-- The connected coefficient `λ(ν) = [x^ν] log P_G(x)` of an edge multiplicity `ν`
(tex 182-191), computed in the support graph `G = supp ν`. The theorem
`cubAA_coeff_logP_eq_lam` shows that every finite graph containing the support gives the same
value. -/
def cubAA_lam (ν : Sym2 V →₀ ℕ) : ℚ :=
  MvPowerSeries.coeff ν (cubAA_logP ν.support)

/-! ### Edge multiplicities -/

/-- The incident multiplicity `Σ_{e ∋ v} ν_e` of the edge multiplicity `ν` at the vertex `v`. -/
def cubAA_multDeg (ν : Sym2 V →₀ ℕ) (v : V) : ℕ :=
  ∑ e ∈ ν.support.filter (fun e ↦ v ∈ e), ν e

/-- The edge multiplicity `ν` is even: the incident multiplicity `Σ_{e ∋ v} ν_e` is even at every
vertex (tex 180-181). -/
def cubAA_IsEvenMult (ν : Sym2 V →₀ ℕ) : Prop :=
  ∀ v : V, Even (cubAA_multDeg ν v)

/-- The graph with edge set `F` (and the vertices incident with it) is connected: any two of
its vertices are joined by a path of edges of `F`. -/
def cubAA_IsConn (F : Finset (Sym2 V)) : Prop :=
  ∀ u ∈ cubAA_verts F, ∀ v ∈ cubAA_verts F,
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v

/-! ### The Ising partition function of a finite graph -/

/-- The zero-field Ising partition function
`Z_G(K) = Σ_{σ : Vs → {±1}} exp(Σ_{{u,v} ∈ E} K_{uv} σ_u σ_v)` of the graph with vertex set `Vs`
and edge set `E` (tex 149-155); a configuration is given by its set `T ⊆ Vs` of minus spins. -/
def cubAA_Z (Vs : Finset V) (E : Finset (Sym2 V)) (K : Sym2 V → ℝ) : ℝ :=
  ∑ T ∈ Vs.powerset, Real.exp (∑ e ∈ E, K e * pairSpin T e)

/-! ### Directions of lattice edges -/

/-- The coordinate direction of a pair of sites of `ℤ³`: the first coordinate in which the two
sites differ (`2` if they agree in the first two). On the lattice edge `{v, v + e_i}` it is `i`
(`cubAA_dir_bond`). -/
def cubAA_dir : Sym2 Site → Fin 3 :=
  Sym2.lift ⟨fun a b ↦ if a 0 ≠ b 0 then 0 else if a 1 ≠ b 1 then 1 else 2, fun a b ↦ by
    simp only [ne_comm]⟩

/-! ### Order in one variable -/

/-- The order `ord_{x_i} f` of a multivariate series in the variable `x_i`, the other variables
being treated as coefficients: the least exponent `m i` of a monomial `x^m` with nonzero
coefficient; its value on the zero series is `⊤ = ∞` (tex 96-101). -/
def cubAA_ordVar {σ R : Type*} [Semiring R] (i : σ) (f : MvPowerSeries σ R) : ℕ∞ :=
  sInf ((fun m : σ →₀ ℕ ↦ (m i : ℕ∞)) '' {m | MvPowerSeries.coeff m f ≠ 0})

/-! ### Setting the variables outside a set of edges to zero -/

/-- The coefficientwise truncation `f ↦ Σ_{supp m ⊆ F} f_m x^m`, which sets every variable outside
`F` equal to zero. -/
def cubAA_truncFun {σ R : Type*} [DecidableEq σ] [Semiring R] (F : Finset σ)
    (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun m ↦ if m.support ⊆ F then MvPowerSeries.coeff m f else 0

/-! ### Basic facts -/

/-- A vertex lies in `cubAA_verts A` iff it lies on an edge of `A`. -/
theorem cubAA_mem_verts {A : Finset (Sym2 V)} {v : V} :
    v ∈ cubAA_verts A ↔ ∃ e ∈ A, v ∈ e := by
  simp [cubAA_verts, Sym2.mem_toFinset]

/-- The degree is positive exactly at the incident vertices. -/
theorem cubAA_deg_pos_iff {A : Finset (Sym2 V)} {v : V} :
    0 < cubAA_deg A v ↔ v ∈ cubAA_verts A := by
  rw [cubAA_deg, Finset.card_pos, cubAA_mem_verts]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, Finset.mem_filter.2 ⟨he, hv⟩⟩

/-- Membership in the boundary: `v ∈ ∂A` iff `deg_A(v)` is odd. -/
theorem cubAA_mem_bdry {A : Finset (Sym2 V)} {v : V} :
    v ∈ cubAA_bdry A ↔ Odd (cubAA_deg A v) := by
  rw [cubAA_bdry, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨cubAA_deg_pos_iff.1 h.pos, h⟩⟩

/-- The source polynomial without sources is the even-subgraph polynomial. -/
theorem cubAA_N_empty (E : Finset (Sym2 V)) : cubAA_N E ∅ = cubAA_P E := rfl

/-- The empty edge set has empty boundary. -/
theorem cubAA_bdry_empty : cubAA_bdry (∅ : Finset (Sym2 V)) = ∅ := by
  simp [cubAA_bdry, cubAA_verts]

/-- `P_G(0) = 1`: only the empty edge set contributes to the constant term. -/
theorem cubAA_constantCoeff_P (E : Finset (Sym2 V)) :
    MvPolynomial.constantCoeff (cubAA_P E) = 1 := by
  rw [cubAA_P, map_sum, Finset.sum_eq_single_of_mem ∅ ?_ ?_]
  · simp
  · exact Finset.mem_filter.2 ⟨Finset.empty_mem_powerset E, cubAA_bdry_empty⟩
  · intro A _ hA
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.1 hA
    rw [map_prod]
    exact Finset.prod_eq_zero he (by simp)

/-- The constant coefficient of `P_G`, viewed as a power series, is `1`. -/
theorem cubAA_constantCoeff_coe_P (E : Finset (Sym2 V)) :
    MvPowerSeries.constantCoeff (cubAA_P E : MvPowerSeries (Sym2 V) ℤ) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, cubAA_constantCoeff_P]

/-- The constant coefficient of `P_G` over `ℚ`, viewed as a power series, is `1`. -/
theorem cubAA_constantCoeff_coe_map_P (E : Finset (Sym2 V)) :
    MvPowerSeries.constantCoeff
      ((MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E) : MvPowerSeries (Sym2 V) ℚ)) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map, cubAA_constantCoeff_P,
    map_one]

/-- The defining property of the quotient: `C_G(S) · P_G = N_G(S)` in `ℤ[[x]]`. -/
theorem cubAA_C_mul_P (E : Finset (Sym2 V)) (S : Finset V) :
    cubAA_C E S * (cubAA_P E : MvPowerSeries (Sym2 V) ℤ) = cubAA_N E S := by
  rw [cubAA_C, mul_assoc, mul_comm (MvPowerSeries.invOfUnit _ 1),
    MvPowerSeries.mul_invOfUnit _ _ (by rw [cubAA_constantCoeff_coe_P]; rfl), mul_one]

/-- The quotient is unique: a series `f` with `f · P_G = N_G(S)` is `C_G(S)`. -/
theorem cubAA_eq_C_of_mul_P {E : Finset (Sym2 V)} {S : Finset V}
    {f : MvPowerSeries (Sym2 V) ℤ} (hf : f * (cubAA_P E : MvPowerSeries (Sym2 V) ℤ) =
      cubAA_N E S) : f = cubAA_C E S := by
  have hu : (cubAA_P E : MvPowerSeries (Sym2 V) ℤ) *
      MvPowerSeries.invOfUnit (cubAA_P E : MvPowerSeries (Sym2 V) ℤ) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ _ (by rw [cubAA_constantCoeff_coe_P]; rfl)
  rw [cubAA_C, ← hf, mul_assoc, hu, mul_one]

/-- The direction of the lattice edge `{v, v + e_i}` is `i`. -/
theorem cubAA_dir_bond (v : Site) (i : Fin 3) : cubAA_dir s(v, v + unitVec i) = i := by
  fin_cases i <;> simp [cubAA_dir, unitVec]

end

end Ising3D
