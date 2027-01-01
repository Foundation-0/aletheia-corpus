import Ising.PaperII.Cubic.AnalyticPressure.Definitions
import Ising.PaperII.MagneticField.Transforms.PhiDefs

/-!
# The analytic domain of `Φ(v, q)`: definitions (stage ExAK)

Definitions for tex l.791-793 (Theorem `field:local-auto`, clauses on the domain and on the size
of `h_{m-1,k}`) and l.4007-4012 (the zero-free argument of appendix `field:app-locality`) of
`cubic_ising_onsager.tex`. A finite graph is, as in stage AA of the cubic campaign, an edge set
`E : Finset (Sym2 V)` on an ambient vertex type `V`; `G - U` is `cubAF_del E U`.

* `exAK_gP E`: the two-variable field polynomial `P_G(v, q) = Σ_{A ⊆ E} v^{|A|} q^{|∂A|/2}` of a
  finite graph (eq. `field:source-poly` for an arbitrary graph; variable `0 = v`, `1 = q`);
* `exAK_w γ = v^{|γ|} q^{|∂γ|/2}`: the weight of an edge set;
* `exAK_IsPolymer E γ`, `exAK_polymers E`, `exAK_polymersAt E u`: polymers (nonempty connected
  edge sets `γ ⊆ E`, with NO parity condition) and the polymers through a vertex;
* `exAK_ev E v q`: the value `P_G(v, q)` at a complex point;
* `exAK_logChain`, `exAK_glog E`: the telescoped logarithm, the sum of the principal logarithms
  of the deletion ratios `P_G / P_{G-u}` along the list of the vertices of `G`;
* `exAK_D`: the polydisc `|v| < 1/512`, `|q| < 2`;
* `exAK_logPa L`: the holomorphic logarithm of `P_L` on the zero-free polydisc, normalised by
  the value `0` at `v = 0` (the telescoped logarithm of the torus graph `T_L`);
* `exAK_Phia`: the sum `Σ_{m,k} [v^m q^k]Φ · v^m q^k` of the series `Φ` at a complex point.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

section Graph

variable {V : Type*} [DecidableEq V]

/-- The field polynomial `P_G(v, q) = Σ_{A ⊆ E} v^{|A|} q^{|∂A|/2}` of the finite graph with edge
set `E` (eq. `field:source-poly`, tex l.766, for an arbitrary graph): the sum over ALL edge
subsets, `∂A = cubAA_bdry A` being the set of vertices of odd degree in `A`. Variable `0` is the
thermal activity `v`, variable `1` is `q`. For a loop-free graph `|∂A|` is even. -/
def exAK_gP (E : Finset (Sym2 V)) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ E.powerset, MvPolynomial.X 0 ^ A.card * MvPolynomial.X 1 ^ ((cubAA_bdry A).card / 2)

/-- The weight `w(γ) = v^{|γ|} q^{|∂γ|/2}` of an edge set (tex l.4007). -/
def exAK_w (γ : Finset (Sym2 V)) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ γ.card * MvPolynomial.X 1 ^ ((cubAA_bdry γ).card / 2)

/-- A polymer of the graph with edge set `E` in a field (tex l.4007): a nonempty connected edge
set `γ ⊆ E`; no even-incidence condition is imposed. -/
def exAK_IsPolymer (E γ : Finset (Sym2 V)) : Prop :=
  γ.Nonempty ∧ γ ⊆ E ∧ cubAA_IsConn γ

open Classical in
/-- The finite set of polymers (nonempty connected edge subsets) of the graph `E`. -/
def exAK_polymers (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter (exAK_IsPolymer E)

/-- The polymers `γ` of `E` whose vertex set contains `u` (the rooted connected edge sets). -/
def exAK_polymersAt (E : Finset (Sym2 V)) (u : V) : Finset (Finset (Sym2 V)) :=
  (exAK_polymers E).filter fun γ ↦ u ∈ cubAA_verts γ

/-- The value `P_G(v, q)` of the field polynomial of the graph `E` at a complex point. -/
def exAK_ev (E : Finset (Sym2 V)) (v q : ℂ) : ℂ :=
  MvPolynomial.aeval ![v, q] (exAK_gP E)

/-- The telescoped logarithm along a list of vertices (tex l.4012): for the list `u :: l` it is
the principal logarithm of the deletion ratio `P_G(v, q) / P_{G-u}(v, q)` plus the telescoped
logarithm of `G - u` along `l`; for the empty list it is `0`. -/
def exAK_logChain (v q : ℂ) : List V → Finset (Sym2 V) → ℂ
  | [], _ => 0
  | u :: l, E =>
      Complex.log (exAK_ev E v q / exAK_ev (cubAF_del E {u}) v q) +
        exAK_logChain v q l (cubAF_del E {u})

/-- The logarithm of `P_G` obtained by summing the logarithms of the deletion ratios along the
list of the vertices of `G` (tex l.4012). On the zero-free polydisc it is the holomorphic
logarithm of `P_G` that vanishes at `v = 0`. -/
def exAK_glog (E : Finset (Sym2 V)) (p : ℂ × ℂ) : ℂ :=
  exAK_logChain p.1 p.2 (cubAA_verts E).toList E

end Graph

/-- The polydisc `{(v, q) ∈ ℂ² : |v| < 1/512, |q| < 2}` of Theorem `field:local-auto`
(tex l.791-793). -/
def exAK_D : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < 1 / 512 ∧ ‖p.2‖ < 2}

/-- The holomorphic logarithm of `P_L(v, q)` on the zero-free polydisc, normalised by the value
`0` at `v = 0` (tex l.4012): the telescoped logarithm of the torus graph `T_L`. -/
def exAK_logPa (L : ℕ) [NeZero L] (p : ℂ × ℂ) : ℂ :=
  exAK_glog (infraEdges L) p

/-- The sum `Φ(v, q) = Σ_{m,k} [v^m q^k]Φ · v^m q^k` of the formal series `Φ = exAI_Phi` at a
complex point `(v, q)`; the series converges absolutely on `exAK_D`. -/
def exAK_Phia (p : ℂ × ℂ) : ℂ :=
  ∑' e : ℕ × ℕ, ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
    exAI_Phi : ℚ) : ℂ) * p.1 ^ e.1 * p.2 ^ e.2

end

end Ising3D
