import Ising.PaperII.MagneticField.Matchings.GadgetMain
import Ising.PaperII.Moments.Transforms.Newton
import Ising.PaperII.Automata.MarkedSupports.Main

/-!
# Stage ExAL (2-adic correction): definitions

Subsection "Finite-precision correction of the magnetic multiplicity" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex l.4033-4060,
inventory J121, J122), after the seven-port gadget of `ExALGadget*` (J119) and the Newton lemma
of stage ExAA (J120).

* `exAL_P L`: the torus polynomial `P_L(v, q) = ∑_{A ⊆ E(T_L)} v^{|A|} q^{|∂A|/2}` of equation
  `field:source-poly` (tex l.768), in `ℤ[v, q] = MvPolynomial (Fin 2) ℤ` (variable `0` is `v`,
  variable `1` is `q`); this is the formula of convention E7 of the stage plan for the planned
  `exAI_P L` (stage ExAI), with the odd-vertex set `exAL_odd`. `exAL_PL R L v q` is its value at
  two elements of a commutative ring.
* `exAL_red p`: the reduction `ℤ[v, q] → R_p⟦v, q⟧`, `R_p = ZMod (2 ^ p)`;
  `exAL_Pp p L`, `exAL_Ap p L`: the images of `P_L` and of the skew matrix `A_L` in
  `R_p⟦v, q⟧ = MvPowerSeries (Fin 2) (ZMod (2 ^ p))`.
* `exAL_alpha p j`: the Newton coefficient `α_j = (Δ^j f)(0)`, `f(k) = d_k⁻¹`, reduced modulo
  `2^p` (`exAA_newtonAlpha2` of stage ExAA).
* `exAL_marks L`: the sign marks `𝓜` of the decorated torus (Definition `mod:def-marks` for the
  edge set `exAL_edges L` and the orientation signs `exAL_eps L`).
* `exAL_J A F`: the constrained Pfaffian term `J_A(F)` of a set `F` of required edges: `0` if `F`
  is not a matching, otherwise `(-1)^r (∏ A_{uv}) Pf(G_I)`, `G = A⁻¹`; for `F = E(D)` it is the
  library's `cubAJ_J A D`.
* Corrections: a pair `x = (U, D)` (`exAL_Corr L`) of a set `U` of field edges and a set `D` of
  sign marks; its required edges `exAL_req L x = U ∪ E(D)`; its weight
  `exAL_wt x = ⌈|U|/2⌉ + |D|`; its coefficient `exAL_coef p x = α_{|U|} (-2)^{|D|}`; all
  corrections `exAL_corrAll L`, those of weight `< p` (`exAL_corr p L`), and the nonempty ones
  of weight `< p` (`exAL_corrPos p L`).
* `exAL_cterm p L F₀ x = α_{|U|} (-2)^{|D|} J_A(F₀ ∪ U ∪ E(D))`: the term of a correction with
  the additional required edges `F₀` (`F₀ = ∅` in the corrected sum, `F₀ = {e₀}` for the
  distinguished edge of a logarithmic derivative).
* `exAL_E p L = P_L / Pf A_L - 1` in `R_p⟦v, q⟧` (tex l.4055).
* `exAL_euler i`: the Euler derivative `x_i ∂_{x_i}` (`i = 0`: `v ∂_v`, `i = 1`: `q ∂_q`);
  `exAL_dslot L i`: the edges that can be distinguished by it (physical edges for `v ∂_v`,
  field edges for `q ∂_q`).
* `exAL_logderTerm p L ℓ e₀ x₀ xs`: one term of the expanded right-hand side of equation
  `field:logder-correction`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The torus polynomial -/

/-- The torus polynomial `P_L(v, q) = ∑_{A ⊆ E(T_L)} v^{|A|} q^{|∂A|/2}` of equation
`field:source-poly` (tex l.766-769), the sum running over all sets `A` of torus edges; variable
`0` is `v` and variable `1` is `q`. -/
noncomputable def exAL_P (L : ℕ) [NeZero L] : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ (infraEdges L).powerset,
    MvPolynomial.X 0 ^ A.card * MvPolynomial.X 1 ^ ((exAL_odd L A).card / 2)

/-- The value `P_L(v, q) = ∑_A v^{|A|} q^{|∂A|/2}` of the torus polynomial at two elements
`v, q` of a commutative ring. -/
def exAL_PL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (v q : R) : R :=
  ∑ A ∈ (infraEdges L).powerset, v ^ A.card * q ^ ((exAL_odd L A).card / 2)

/-- A ring homomorphism from `ℤ[v, q]` sends `P_L` to its value at the images of `v, q`. -/
theorem exAL_P_map {S : Type*} [CommRing S] (f : MvPolynomial (Fin 2) ℤ →+* S) (L : ℕ)
    [NeZero L] : f (exAL_P L) = exAL_PL S L (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) := by
  unfold exAL_P exAL_PL
  rw [map_sum]
  exact sum_congr rfl fun A _ ↦ by rw [map_mul, map_pow, map_pow]

/-- Ring homomorphisms commute with the values of the torus polynomial. -/
theorem exAL_PL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (L : ℕ) [NeZero L]
    (v q : R) : f (exAL_PL R L v q) = exAL_PL S L (f v) (f q) := by
  unfold exAL_PL
  rw [map_sum]
  exact sum_congr rfl fun A _ ↦ by rw [map_mul, map_pow, map_pow]

/-! ### Reduction modulo `2^p` -/

/-- The reduction `ℤ[v, q] → R_p⟦v, q⟧`, `R_p = ZMod (2 ^ p)`: coefficients are reduced modulo
`2^p` and a polynomial is read as a formal power series. -/
noncomputable def exAL_red (p : ℕ) :
    MvPolynomial (Fin 2) ℤ →+* MvPowerSeries (Fin 2) (ZMod (2 ^ p)) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom).comp
    (MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))))

/-- The torus polynomial `P_L` in `R_p⟦v, q⟧`, `R_p = ZMod (2 ^ p)`: its coefficients are
reduced modulo `2^p` and the polynomial is read as a formal power series. -/
noncomputable def exAL_Pp (p L : ℕ) [NeZero L] : MvPowerSeries (Fin 2) (ZMod (2 ^ p)) :=
  ((MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (exAL_P L) :
    MvPolynomial (Fin 2) (ZMod (2 ^ p))) : MvPowerSeries (Fin 2) (ZMod (2 ^ p)))

/-- The full skew matrix `A_L` over `R_p⟦v, q⟧`, `R_p = ZMod (2 ^ p)` (weights
`v = MvPowerSeries.X 0`, `q = MvPowerSeries.X 1`). -/
noncomputable def exAL_Ap (p L : ℕ) [NeZero L] :
    Matrix (exAL_Vtx L) (exAL_Vtx L) (MvPowerSeries (Fin 2) (ZMod (2 ^ p))) :=
  exAL_AL (MvPowerSeries (Fin 2) (ZMod (2 ^ p))) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)

/-- `exAL_Pp p L` is the image of `P_L` under the reduction `exAL_red p`. -/
theorem exAL_Pp_eq_red (p L : ℕ) [NeZero L] : exAL_Pp p L = exAL_red p (exAL_P L) := rfl

/-- The reduction sends the variable `v` to `v`. -/
theorem exAL_red_X (p : ℕ) (i : Fin 2) :
    exAL_red p (MvPolynomial.X i) = MvPowerSeries.X i := by
  unfold exAL_red
  rw [RingHom.comp_apply, MvPolynomial.map_X]
  exact MvPolynomial.coe_X i

/-- In `R_p⟦v, q⟧` the torus polynomial is `∑_A v^{|A|} q^{|∂A|/2}`. -/
theorem exAL_Pp_eq (p L : ℕ) [NeZero L] :
    exAL_Pp p L = exAL_PL (MvPowerSeries (Fin 2) (ZMod (2 ^ p))) L (MvPowerSeries.X 0)
      (MvPowerSeries.X 1) := by
  rw [exAL_Pp_eq_red, exAL_P_map, exAL_red_X, exAL_red_X]

/-- `exAL_Ap p L` is the image of the matrix `A_L` over `ℤ[v, q]` under the reduction. -/
theorem exAL_Ap_eq_map (p L : ℕ) [NeZero L] : exAL_Ap p L = (exAL_A L).map (exAL_red p) := by
  rw [exAL_A_map, exAL_red_X, exAL_red_X]
  rfl

/-- The Newton coefficient `α_j = (Δ^j f)(0)`, `f(k) = d_k⁻¹` in the `2`-adic integers
(tex l.4034-4038), reduced modulo `2^p`. -/
noncomputable def exAL_alpha (p j : ℕ) : ZMod (2 ^ p) :=
  PadicInt.toZModPow p (exAA_newtonAlpha2 j)

/-! ### Marks, constrained Pfaffian terms and corrections -/

/-- The sign marks `𝓜` of the decorated torus (Definition `mod:def-marks` for the edge set
`exAL_edges L` and the orientation signs `exAL_eps L`): the singleton marks `{e}` of the edges
`e = {x < y}` with `ε_{xy} = -1` and the pair marks `{e, f}` of crossing edges. A mark is
recorded as the set of its required edges. -/
def exAL_marks (L : ℕ) [NeZero L] : Finset (Finset (Sym2 (exAL_Vtx L))) :=
  cubAJ_marks (exAL_edges L) (exAL_eps L)

/-- The constrained Pfaffian term `J_A(F)` of a set `F` of required edges: `0` if `F` is not a
matching; otherwise `(-1)^r (∏_{(u,v)} A_{uv}) Pf(G_I)`, `G = A⁻¹`, where the `r` edges of `F`
are oriented `u < v` and listed in increasing lexicographic order and `I` is their paired
endpoint list (any other orientation and order gives the same value, `exAL_J_eq_of_enum`).
`J_A(∅) = 1`. -/
noncomputable def exAL_J {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (F : Finset (Sym2 V)) : R :=
  if cubAJ_IsMatching F then cubAJ_Jlist A F.card (cubAJ_lexEnum F) else 0

/-- For the required edges `E(D)` of a set `D` of marks, `J_A(E(D))` is the term `J_A(D)` of
Definition `mod:def-marks`. -/
theorem exAL_J_reqEdges {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (D : Finset (Finset (Sym2 V))) :
    exAL_J A (cubAJ_reqEdges D) = cubAJ_J A D := rfl

/-- A correction `(U, D)`: a set `U` of selected edges (field edges in the corrected sum) and a
set `D` of marks (tex l.4053). -/
abbrev exAL_Corr (L : ℕ) : Type :=
  Finset (Sym2 (exAL_Vtx L)) × Finset (Finset (Sym2 (exAL_Vtx L)))

/-- The weight `⌈|U|/2⌉ + |D|` of a correction `(U, D)`: a lower bound for the `2`-adic
valuation of its coefficient `α_{|U|} (-2)^{|D|}` (tex l.4053). -/
def exAL_wt {L : ℕ} (x : exAL_Corr L) : ℕ :=
  (x.1.card + 1) / 2 + x.2.card

/-- The required edges `U ∪ E(D)` of a correction `(U, D)`: the matching event of the term is
the containment of this set (tex l.4053). -/
def exAL_req (L : ℕ) [NeZero L] (x : exAL_Corr L) : Finset (Sym2 (exAL_Vtx L)) :=
  x.1 ∪ cubAJ_reqEdges x.2

/-- All corrections of the decorated torus: the pairs `(U, D)` of a set `U` of field edges and
a set `D` of sign marks. Different pairs are different terms (tex l.4053). -/
def exAL_corrAll (L : ℕ) [NeZero L] : Finset (exAL_Corr L) :=
  (exAL_fieldSet L).powerset ×ˢ (exAL_marks L).powerset

/-- The corrections `(U, D)` with `⌈|U|/2⌉ + |D| ≤ p - 1` (written `< p`): the terms that can
be nonzero modulo `2^p` (tex l.4053). -/
def exAL_corr (p L : ℕ) [NeZero L] : Finset (exAL_Corr L) :=
  (exAL_corrAll L).filter fun x ↦ exAL_wt x < p

/-- The corrections `(U, D) ≠ (∅, ∅)` with `⌈|U|/2⌉ + |D| ≤ p - 1`: the terms of
`𝓔_{p,L} = P_L / Pf A_L - 1` (tex l.4055). The weight vanishes exactly for the empty
correction. -/
def exAL_corrPos (p L : ℕ) [NeZero L] : Finset (exAL_Corr L) :=
  (exAL_corrAll L).filter fun x ↦ 1 ≤ exAL_wt x ∧ exAL_wt x < p

/-- The coefficient `α_{|U|} (-2)^{|D|}` of a correction `(U, D)` in `R_p⟦v, q⟧` (tex l.4053).
-/
noncomputable def exAL_coef (p : ℕ) {L : ℕ} (x : exAL_Corr L) :
    MvPowerSeries (Fin 2) (ZMod (2 ^ p)) :=
  MvPowerSeries.C (exAL_alpha p x.1.card) * (-2) ^ x.2.card

/-- The term `α_{|U|} (-2)^{|D|} J_A(F₀ ∪ U ∪ E(D))` of a correction `x = (U, D)` in
`R_p⟦v, q⟧`, `A = A_L`, with the additional required edges `F₀`: `F₀ = ∅` in the corrected
matching sum, and `F₀ = {e₀}` for the distinguished edge `e₀` of a logarithmic derivative
(tex l.4053, l.4060). Overlapping requirements are counted once. -/
noncomputable def exAL_cterm (p L : ℕ) [NeZero L] (F₀ : Finset (Sym2 (exAL_Vtx L)))
    (x : exAL_Corr L) : MvPowerSeries (Fin 2) (ZMod (2 ^ p)) :=
  exAL_coef p x * exAL_J (exAL_Ap p L) (F₀ ∪ exAL_req L x)

/-! ### The logarithmic derivative -/

/-- `𝓔_{p,L} = P_L / Pf A_L - 1` in `R_p⟦v, q⟧` (tex l.4055); `Pf A_L` is a unit of
`R_p⟦v, q⟧` (`exAL_AL_isUnit`), and the quotient is the product with its inverse. -/
noncomputable def exAL_E (p L : ℕ) [NeZero L] : MvPowerSeries (Fin 2) (ZMod (2 ^ p)) :=
  exAL_Pp p L * Ring.inverse (cubAI_Pf (exAL_Ap p L)) - 1

/-- The Euler derivative `x_i ∂_{x_i}` on formal power series in two variables: `v ∂_v` for
`i = 0` and `q ∂_q` for `i = 1` (tex l.4055). -/
noncomputable def exAL_euler {R : Type*} [CommRing R] (i : Fin 2)
    (f : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.X i * MvPowerSeries.pderiv i f

/-- The edges that can be distinguished by the Euler derivative `x_i ∂_{x_i}`: the physical
edges for `v ∂_v` (`i = 0`) and the field edges for `q ∂_q` (`i = 1`) (tex l.4060). -/
def exAL_dslot (L : ℕ) [NeZero L] (i : Fin 2) : Finset (Sym2 (exAL_Vtx L)) :=
  if i = 0 then exAL_physSet L else exAL_fieldSet L

/-- One term of the expanded right-hand side of equation `field:logder-correction`
(tex l.4056-4060): for `ℓ ≥ 0`, a distinguished edge `e₀`, a correction `x₀` of the numerator
and corrections `xs 0, …, xs (ℓ-1)` of the `ℓ` factors `-𝓔_{p,L}`, the product
`(-1)^ℓ · (α (-2)^{·} J_A({e₀} ∪ U₀ ∪ E(D₀))) · ∏_i (α (-2)^{·} J_A(U_i ∪ E(D_i)))`. The factors
have independent matching choices. -/
noncomputable def exAL_logderTerm (p L : ℕ) [NeZero L] (ℓ : ℕ) (e₀ : Sym2 (exAL_Vtx L))
    (x₀ : exAL_Corr L) (xs : Fin ℓ → exAL_Corr L) : MvPowerSeries (Fin 2) (ZMod (2 ^ p)) :=
  (-1) ^ ℓ * exAL_cterm p L {e₀} x₀ * ∏ i, exAL_cterm p L ∅ (xs i)

end Ising3D
