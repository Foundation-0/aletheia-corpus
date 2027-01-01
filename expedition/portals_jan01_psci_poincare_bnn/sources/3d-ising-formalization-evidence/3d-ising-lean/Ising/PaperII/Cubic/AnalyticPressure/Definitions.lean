import Ising.PaperII.Cubic.BoundaryRecursion.Definitions
import Ising.PaperII.Cubic.Lattices.Phi

/-!
# A uniform holomorphic neighbourhood: definitions (stage AF)

Definitions of Section 6 of `manuscript/cubic_ising_ams.tex` (tex 1083-1330). A finite graph is,
as in stage AA, an edge set `E : Finset (Sym2 V)` on an ambient vertex type `V`; its per-edge
even-subgraph polynomial is `cubAA_P E` with variable `x_e = X e`.

* `cubAF_IsPolymer E γ`, `cubAF_polymers E`, `cubAF_polymersAt E v`: polymers of `G` (nonempty
  connected even edge sets `γ ⊆ E`), and those whose vertex set contains `v` (tex 1090-1099);
* `cubAF_w γ = ∏_{e ∈ γ} x_e` (the activity), `cubAF_Compat` (disjoint vertex sets) and
  `cubAF_families E` (finite families of pairwise compatible polymers) (tex 1095-1111);
* `cubAF_del E U`: the edges of `G - U` (the graph with the vertices of `U` deleted);
* `cubAF_walkEdges v l`: the edges traversed by the walk `v, l₁, l₂, …` (Euler circuits of the
  proof of Lemma 6.2, tex 1125-1148);
* `cubAF_polydisc E r`, `cubAF_ext E x`, `cubAF_evalP E x`: the edge-activity polydisc
  `{x ∈ ℂ^E : |x_e| < r}` and the value `P_G(x)` (tex 1153-1165);
* `cubAF_logChain`, `cubAF_logP E`: the telescoped logarithm `𝓛_G = Σ_j ℓ_j` of the proof of
  Lemma 6.3 (tex 1219-1241), deleting the vertices of `G` one at a time;
* `cubAF_cubeEdges L`, `cubAF_spec L t`, `cubAF_fa L t`: the edges of the cube `C_L`, the
  directional specialisation `x_e = t_{dir e}` and `f_L^a(t) = L⁻³ 𝓛_{C_L}(t)` (tex 1268-1275);
* `cubAF_D` (the polydisc `max_i |t_i| < 1/24`) and `cubAF_Phi3a` (the sum `Φ₃^a` of the series
  `Φ₃` at a complex point) (tex 1243-1265).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

section Graph

variable {V : Type*} [DecidableEq V]

/-! ### Polymers -/

/-- A polymer of the graph with edge set `E` (tex 1090-1099): a nonempty connected edge set
`γ ⊆ E` in which every vertex has even degree. -/
def cubAF_IsPolymer (E γ : Finset (Sym2 V)) : Prop :=
  γ.Nonempty ∧ γ ⊆ E ∧ cubAA_IsConn γ ∧ ∀ v : V, Even (cubAA_deg γ v)

open Classical in
/-- The finite set of polymers of the graph with edge set `E`. -/
def cubAF_polymers (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter (cubAF_IsPolymer E)

/-- The polymers `γ` of `E` with `v ∈ V(γ)`. -/
def cubAF_polymersAt (E : Finset (Sym2 V)) (v : V) : Finset (Finset (Sym2 V)) :=
  (cubAF_polymers E).filter fun γ ↦ v ∈ cubAA_verts γ

/-- The activity `w(γ) = ∏_{e ∈ γ} x_e` of an edge set (tex 1096-1098). -/
def cubAF_w (γ : Finset (Sym2 V)) : MvPolynomial (Sym2 V) ℤ :=
  ∏ e ∈ γ, MvPolynomial.X e

/-- Two polymers are compatible if their vertex sets are disjoint (tex 1099). -/
def cubAF_Compat (γ γ' : Finset (Sym2 V)) : Prop :=
  Disjoint (cubAA_verts γ) (cubAA_verts γ')

open Classical in
/-- The finite families of pairwise compatible polymers of `E` (the index set of the polymer
decomposition, tex 1104-1111); the empty family is one of them. -/
def cubAF_families (E : Finset (Sym2 V)) : Finset (Finset (Finset (Sym2 V))) :=
  (cubAF_polymers E).powerset.filter fun F ↦
    (F : Set (Finset (Sym2 V))).Pairwise cubAF_Compat

/-- The edge set of `G - U`: the edges of `E` that meet no vertex of `U`. In particular
`G - v` is `cubAF_del E {v}` and `G - V(γ)` is `cubAF_del E (cubAA_verts γ)`. -/
def cubAF_del (E : Finset (Sym2 V)) (U : Finset V) : Finset (Sym2 V) :=
  E.filter fun e ↦ ∀ u ∈ U, u ∉ e

/-- The edges traversed by the walk starting at `v` and visiting the vertices of `l` in turn:
`[s(v, l₁), s(l₁, l₂), …]`. -/
def cubAF_walkEdges : V → List V → List (Sym2 V)
  | _, [] => []
  | v, w :: l => s(v, w) :: cubAF_walkEdges w l

/-! ### The edge-activity polydisc and the telescoped logarithm -/

/-- The open edge-activity polydisc `{x ∈ ℂ^E : |x_e| < r for every edge e}`. -/
def cubAF_polydisc (E : Finset (Sym2 V)) (r : ℝ) : Set (E → ℂ) :=
  {x | ∀ e, ‖x e‖ < r}

/-- The extension by zero of an edge activity `x ∈ ℂ^E` to all of `Sym2 V`. -/
def cubAF_ext (E : Finset (Sym2 V)) (x : E → ℂ) : Sym2 V → ℂ :=
  fun e ↦ if h : e ∈ E then x ⟨e, h⟩ else 0

/-- The value `P_G(x)` of the even-subgraph polynomial at the edge activity `x ∈ ℂ^E`. -/
def cubAF_evalP (E : Finset (Sym2 V)) (x : E → ℂ) : ℂ :=
  MvPolynomial.aeval (cubAF_ext E x) (cubAA_P E)

/-- The telescoped logarithm along a list of vertices (proof of Lemma 6.3, tex 1219-1236):
for the list `v :: l` it is `log (P_G(x) / P_{G-v}(x))` (principal branch) plus the telescoped
logarithm of `G - v` along `l`; for the empty list it is `0`. -/
def cubAF_logChain (x : Sym2 V → ℂ) : List V → Finset (Sym2 V) → ℂ
  | [], _ => 0
  | v :: l, E =>
      Complex.log (MvPolynomial.aeval x (cubAA_P E) /
          MvPolynomial.aeval x (cubAA_P (cubAF_del E {v}))) +
        cubAF_logChain x l (cubAF_del E {v})

/-- The holomorphic logarithm `𝓛_G` of `P_G` on the edge-activity polydisc (Lemma 6.3,
tex 1150-1241): the telescoped logarithm along the list of the vertices of `G`. After all
vertices are deleted the graph has no edge, so its exponential telescopes to `P_G`. -/
def cubAF_logP (E : Finset (Sym2 V)) (x : E → ℂ) : ℂ :=
  cubAF_logChain (cubAF_ext E x) (cubAA_verts E).toList E

end Graph

/-! ### The cube graphs and the formal pressure at complex points -/

/-- The edge set of the cube graph `C_L` (nearest-neighbour pairs of `{0, …, L-1}³`). -/
def cubAF_cubeEdges (L : ℕ) : Finset (Sym2 Site) :=
  latticeEdges (cubAD_cube L)

/-- The directional specialisation `x_e = t_{dir e}` of the edge activities of `C_L`. -/
def cubAF_spec (L : ℕ) (t : Fin 3 → ℂ) : cubAF_cubeEdges L → ℂ :=
  fun e ↦ t (cubAA_dir e)

/-- The normalised holomorphic logarithm `f_L^a(t) = L⁻³ 𝓛_{C_L}(t)` (tex 1268-1275). -/
def cubAF_fa (L : ℕ) (t : Fin 3 → ℂ) : ℂ :=
  cubAF_logP (cubAF_cubeEdges L) (cubAF_spec L t) / (L : ℂ) ^ 3

/-- The polydisc `𝒟 = {t ∈ ℂ³ : max_i |t_i| < 1/24}` (tex 1246-1250). -/
def cubAF_D : Set (Fin 3 → ℂ) :=
  {t | ∀ i, ‖t i‖ < 1 / 24}

/-- The sum `Φ₃^a(t) = Σ_α [t^α]Φ₃ · t^α` of the formal reduced pressure at a complex point
(tex 1250-1251). -/
def cubAF_Phi3a (t : Fin 3 → ℂ) : ℂ :=
  ∑' α : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff α cubAB_Phi3 : ℚ) : ℂ) * ∏ i, t i ^ α i

end

end Ising3D
