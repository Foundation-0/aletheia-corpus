import Ising.PaperII.Cubic.FiniteGraphs.Spin
import Ising.PaperII.Cubic.FiniteGraphs.Graph
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge
import Ising.Shared.Criticality.InfraredBounds.Torus
import Ising.Shared.Pressure.Convergence.PressureExists
import Ising.Shared.Lattice.Series.HTIdentity
import Ising.Shared.Foundations.BondsDensity

/-!
# Boundary-source recursion and the real thermodynamic limit: definitions (stage AD)

Definitions of Sections 3 and 4 of `manuscript/cubic_ising_ams.tex` (tex 509-841). Throughout,
`C_L = {0, …, L-1}³` is the open cube, viewed as a finite set of sites of `ℤ³` (`Site`), and its
edges are the library's `latticeEdges`; graph polynomials are the per-edge polynomials of stage
AA (`cubAA_P`, `cubAA_N`) followed by the directional specialisation `x_e = t_{dir e}`
(`MvPolynomial.rename cubAA_dir`).

* `cubAD_cube L` (`C_L`), `cubAD_bdryCube L` (`B_L`), `cubAD_shift`, `cubAD_subcube`
  (`C_{L,ε} = Lε + C_L`), `cubAD_cut L` (`J_L`), `cubAD_childSource` (`S_ε(F, S)`),
  `cubAD_tPow F` (`t^F`), `cubAD_P L` (`P^□_L`), `cubAD_N L S` (`N_L(S)`) (tex 509-551);
* the algebra `cubAD_Alg B = ℤ[t][x_v : v ∈ B]/(x_v² - 1)`, its monomials `cubAD_mon`,
  `cubAD_var`, `cubAD_monS`, the edge monomials `cubAD_edgeMon`, the boundary generating
  element `cubAD_H L` (`H_L`) and the vertex set `cubAD_U L` (tex 595-628);
* the real objects `cubAD_f L t` (`f_L`), `cubAD_A t` (`A(t)`), `cubAD_Q L t` (`Q_L`),
  `cubAD_phi3 t` (`φ₃`), the directional torus polynomial `cubAD_torusP N` (`P_{T_N}`), the cube
  partition function `cubAD_Zcube N K` (`Z_{C_N}(K)`) and the cube pressure `cubAD_p3 K`
  (`p₃(K)`) (tex 637-790);
* the exterior boundary `cubAD_extBdry N`, the boundary pairs `cubAD_extPairs N`, the energies
  `cubAD_UN`, `cubAD_VN` and the partition function `cubAD_Ztau` with fixed exterior spins
  (tex 792-812).

Spin configurations are encoded, as in the library, by their sets of minus spins (`spin`,
`pairSpin`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-! ### Cubes, boundaries, subcubes and the cut -/

/-- The open cube `C_L = {0, …, L-1}³ ⊂ ℤ³` (tex 110-113), the box with all sides `L`. -/
def cubAD_cube (L : ℕ) : Finset Site := box fun _ ↦ L

/-- The vertex boundary `B_L = {v ∈ C_L : v_i ∈ {0, L-1} for at least one i}` of the open cube
(tex 509-515). -/
def cubAD_bdryCube (L : ℕ) : Finset Site :=
  (cubAD_cube L).filter fun v ↦ ∃ i : Fin 3, v i = 0 ∨ v i = (L : ℤ) - 1

/-- The translation vector `L k = (L k₁, L k₂, L k₃)` of `k ∈ {0, …, q-1}³`; for `q = 2` this is
the vector `Lε`, `ε ∈ {0,1}³`, of tex 530-533. -/
def cubAD_shift (L : ℕ) {q : ℕ} (k : Fin 3 → Fin q) : Site :=
  fun i ↦ (L : ℤ) * ((k i : ℕ) : ℤ)

/-- The translated cube `C_{L,k} = L k + C_L`, `k ∈ {0, …, q-1}³`; for `q = 2` these are the
eight subcubes `C_{L,ε} = Lε + C_L` of `C_{2L}` (tex 530-533). -/
def cubAD_subcube (L : ℕ) {q : ℕ} (k : Fin 3 → Fin q) : Finset Site :=
  (cubAD_cube L).image (· + cubAD_shift L k)

/-- The cut `J_L`: the edges of `C_{2L}` whose endpoints lie in two different subcubes
`C_{L,ε}`, i.e. such that no subcube contains both endpoints (tex 535-537). -/
def cubAD_cut (L : ℕ) : Finset (Sym2 Site) :=
  (latticeEdges (cubAD_cube (2 * L))).filter fun e ↦
    ¬ ∃ ε : Fin 3 → Fin 2, e.toFinset ⊆ cubAD_subcube L ε

/-- The child source `S_ε(F, S) = ((S ∩ C_{L,ε}) △ (∂F ∩ C_{L,ε})) - Lε` (tex 538-547), the
translate by `-Lε` of the symmetric difference. -/
def cubAD_childSource (L : ℕ) (ε : Fin 3 → Fin 2) (F : Finset (Sym2 Site))
    (S : Finset Site) : Finset Site :=
  (symmDiff (S ∩ cubAD_subcube L ε) (cubAA_bdry F ∩ cubAD_subcube L ε)).image
    (· - cubAD_shift L ε)

/-! ### Directional cube polynomials -/

/-- The directional monomial `t^F = ∏_{e ∈ F} t_e` with `t_e = t_{dir e}` (tex 526-528). -/
def cubAD_tPow (F : Finset (Sym2 Site)) : MvPolynomial (Fin 3) ℤ :=
  ∏ e ∈ F, MvPolynomial.X (cubAA_dir e)

/-- The cube polynomial `P^□_L(t) = P_{C_L}(t)`: the even-subgraph polynomial of `C_L` with the
directional edge weights `t_e = t_{dir e}` (tex 519-528). -/
def cubAD_P (L : ℕ) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.rename cubAA_dir (cubAA_P (latticeEdges (cubAD_cube L)))

/-- The boundary-source polynomial `N_L(S) = N_{C_L}(S; t)` with directional edge weights
(tex 519-528); the paper uses it for `S ⊆ B_L`. -/
def cubAD_N (L : ℕ) (S : Finset Site) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.rename cubAA_dir (cubAA_N (latticeEdges (cubAD_cube L)) S)

/-! ### The algebra `A_B = ℤ[t][x_v : v ∈ B]/(x_v² - 1)` -/

/-- The coefficient ring `ℤ[t₁, t₂, t₃]`. -/
abbrev cubAD_R : Type := MvPolynomial (Fin 3) ℤ

/-- The ideal `(x_v² - 1 : v ∈ B)` of `ℤ[t][x_v : v ∈ B]`. -/
def cubAD_sqIdeal (B : Type*) : Ideal (MvPolynomial B cubAD_R) :=
  Ideal.span (Set.range fun v : B ↦ (MvPolynomial.X v ^ 2 - 1 : MvPolynomial B cubAD_R))

/-- The algebra `A_B = ℤ[t₁, t₂, t₃][x_v : v ∈ B]/(x_v² - 1 : v ∈ B)` (tex 596-601). For a finite
vertex set `B : Finset Site` it is `cubAD_Alg ↥B`. -/
abbrev cubAD_Alg (B : Type*) : Type _ := MvPolynomial B cubAD_R ⧸ cubAD_sqIdeal B

/-- The monomial `x^S = ∏_{v ∈ S} x_v` of `A_B`, `S ⊆ B` (tex 602-604). -/
def cubAD_mon {B : Type*} (S : Finset B) : cubAD_Alg B :=
  Ideal.Quotient.mk (cubAD_sqIdeal B) (∏ v ∈ S, MvPolynomial.X v)

/-- The generator `x_v` of `A_U` for a site `v ∈ U` (and `1` for `v ∉ U`, a value never used). -/
def cubAD_var (U : Finset Site) (v : Site) : cubAD_Alg U :=
  if h : v ∈ U then Ideal.Quotient.mk (cubAD_sqIdeal U) (MvPolynomial.X ⟨v, h⟩) else 1

/-- The monomial `x^S = ∏_{v ∈ S} x_v` of `A_U` for a set of sites `S ⊆ U`. -/
def cubAD_monS (U S : Finset Site) : cubAD_Alg U :=
  ∏ v ∈ S, cubAD_var U v

/-- The edge monomial `x_u x_v ∈ A_U` of an edge `e = {u, v}` (tex 626). -/
def cubAD_edgeMon (U : Finset Site) (e : Sym2 Site) : cubAD_Alg U :=
  Sym2.lift ⟨fun u v ↦ cubAD_var U u * cubAD_var U v, fun u _ ↦ mul_comm (cubAD_var U u) _⟩ e

/-- The boundary generating element `H_L = Σ_{S ⊆ B_L} N_L(S) x^S ∈ A_{B_L}` (tex 605-606). -/
def cubAD_H (L : ℕ) : cubAD_Alg (cubAD_bdryCube L) :=
  ∑ S ∈ (cubAD_bdryCube L).powerset, cubAD_N L S • cubAD_monS (cubAD_bdryCube L) S

/-- The vertex set `U = ⋃_{ε ∈ {0,1}³} (Lε + B_L)` of tex 617. -/
def cubAD_U (L : ℕ) : Finset Site :=
  Finset.univ.biUnion fun ε : Fin 3 → Fin 2 ↦ (cubAD_bdryCube L).image (· + cubAD_shift L ε)

/-! ### Real objects on `[0, 1]³` -/

/-- `f_L(t) = L⁻³ log P^□_L(t)` (tex 639-646). -/
def cubAD_f (L : ℕ) (t : Fin 3 → ℝ) : ℝ :=
  Real.log (MvPolynomial.aeval t (cubAD_P L)) / (L : ℝ) ^ 3

/-- `A(t) = Σ_{i=1}^{3} log(1 + t_i)` (tex 639-646). -/
def cubAD_A (t : Fin 3 → ℝ) : ℝ :=
  ∑ i, Real.log (1 + t i)

/-- `Q_L(t) = P^□_{2L}(t) / P^□_L(t)⁸` (tex 639-646). -/
def cubAD_Q (L : ℕ) (t : Fin 3 → ℝ) : ℝ :=
  MvPolynomial.aeval t (cubAD_P (2 * L)) / MvPolynomial.aeval t (cubAD_P L) ^ 8

/-- The reduced pressure `φ₃(t) = lim_{N → ∞} N⁻³ log P^□_N(t)` (tex 679-684), as the
`limUnder` of the cube sequence; its existence on `[0, 1]³` is `cubAD_I24_thermodynamic`. -/
def cubAD_phi3 (t : Fin 3 → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ cubAD_f N t

/-- The coordinate direction of an edge of the torus `(ℤ/N)³`: the first coordinate in which the
endpoints differ (`2` if they agree in the first two). -/
def cubAD_torusDir (N : ℕ) : Sym2 (InfraSite N) → Fin 3 :=
  Sym2.lift ⟨fun a b ↦ if a 0 ≠ b 0 then 0 else if a 1 ≠ b 1 then 1 else 2, fun a b ↦ by
    simp only [ne_comm]⟩

/-- The periodic polynomial `P_{T_N}(t)`: the even-subgraph polynomial of the torus
`T_N = (ℤ/N)³` (edges `{x, x ± e_i}`) with directional edge weights (tex 113-115, 699-700). -/
def cubAD_torusP (N : ℕ) [NeZero N] : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.rename (cubAD_torusDir N) (cubAA_P (infraEdges N))

/-- The zero-field partition function `Z_{C_N}(K)` of the open cube with directional couplings
`K_e = K_{dir e}` (tex 149-155, 775-779). -/
def cubAD_Zcube (N : ℕ) (K : Fin 3 → ℝ) : ℝ :=
  cubAA_Z (cubAD_cube N) (latticeEdges (cubAD_cube N)) fun e ↦ K (cubAA_dir e)

/-- The thermodynamic pressure `p₃(K) = lim_{N → ∞} N⁻³ log Z_{C_N}(K)` (tex 775-779), as the
`limUnder` of the cube sequence. -/
def cubAD_p3 (K : Fin 3 → ℝ) : ℝ :=
  limUnder atTop fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3

/-! ### Fixed exterior spins -/

/-- The six lattice neighbours `v ± e_i` of a site `v` of `ℤ³`. -/
def cubAD_nbrs (v : Site) : Finset Site :=
  Finset.univ.image (fun i ↦ v + unitVec i) ∪ Finset.univ.image (fun i ↦ v - unitVec i)

/-- The exterior boundary `∂_ext C_N`: the sites of `ℤ³` outside `C_N` adjacent to a site of `C_N`
(tex 794-795). -/
def cubAD_extBdry (N : ℕ) : Finset Site :=
  ((cubAD_cube N).biUnion cubAD_nbrs).filter fun v ↦ v ∉ cubAD_cube N

/-- The boundary pairs `(u, v)` with `u ∈ C_N`, `v ∉ C_N` and `u ∼ v` (tex 803-804). -/
def cubAD_extPairs (N : ℕ) : Finset (Site × Site) :=
  ((cubAD_cube N) ×ˢ (cubAD_extBdry N)).filter fun p ↦ p.2 ∈ cubAD_nbrs p.1

/-- The internal energy `U_N(σ; K) = Σ_{{u,v} ∈ E(C_N)} K_{dir} σ_u σ_v` of the configuration with
minus set `T` (tex 799-801). -/
def cubAD_UN (N : ℕ) (K : Fin 3 → ℝ) (T : Finset Site) : ℝ :=
  ∑ e ∈ latticeEdges (cubAD_cube N), K (cubAA_dir e) * pairSpin T e

/-- The boundary energy `V_N(σ, τ; K) = Σ_{u ∈ C_N, v ∉ C_N, u ∼ v} K_{dir} σ_u τ_v`; `σ` has minus
set `T` and the exterior assignment `τ` has minus set `Tτ` (tex 802-804). -/
def cubAD_VN (N : ℕ) (K : Fin 3 → ℝ) (T Tτ : Finset Site) : ℝ :=
  ∑ p ∈ cubAD_extPairs N, K (cubAA_dir s(p.1, p.2)) * spin T p.1 * spin Tτ p.2

/-- The partition function `Z^τ_{C_N}(K) = Σ_σ exp(U_N(σ; K) + V_N(σ, τ; K))` with the exterior
spins `τ` (minus set `Tτ`) held fixed (tex 806-812). -/
def cubAD_Ztau (N : ℕ) (K : Fin 3 → ℝ) (Tτ : Finset Site) : ℝ :=
  ∑ T ∈ (cubAD_cube N).powerset, Real.exp (cubAD_UN N K T + cubAD_VN N K T Tτ)

end

end Ising3D
