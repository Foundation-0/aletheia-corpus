import Ising.PaperII.Cubic.FiniteGraphs.Definitions
import Ising.Shared.Criticality.InfraredBounds.Definitions

/-!
# Stage ExAI (first part): the torus polynomial in a field, `Φ`, and the arrays (definitions)

`cubic_ising_onsager.tex`, subsection "Thermal and magnetic coefficients" (tex l.765-786). The
thermal activity is `v = tanh K` and the field variable is `q = tanh² h`; in every two-variable
object below the variable `0` is `v` and the variable `1` is `q`.

* `exAI_odd L A`: the odd boundary `∂A` of a set `A` of edges of the cubic torus `T_L = (ℤ/L)³`
  (`InfraSite L`, `infraEdges L`): the sites lying on an odd number of edges of `A`.
* `exAI_P L`: the polynomial `P_L(v, q) = ∑_{A ⊆ E(T_L)} v^{|A|} q^{|∂A|/2}` (equation
  `field:source-poly`).
* `exAI_logP L`: the formal logarithm `log P_L(v, q)` in `ℚ[[v, q]]`.
* `exAI_Phi`: `Φ(v, q)`, the coefficientwise limit of `L^{-3} log P_L(v, q)` (equation
  `field:local-phi`); the limit is taken along `L = 3, 4, …`.
* `exAI_hQ i k = [v^i q^k] ∂_v Φ` and `exAI_aQ m k = [v^m q^k] q ∂_q Φ`, the two arrays of
  equation `field:ht-coefficients` as rational numbers, and their integer versions `exAI_h`,
  `exAI_a` (the integer parts; the arrays are integral by `exAI_integral`).

Objects of the proofs, for a finite graph given by an edge set `E : Finset (Sym2 V)`:

* `exAI_edgeP E`: the polynomial `∑_{A ⊆ E} (∏_{e ∈ A} x_e) q^{|∂A|/2}` with an independent
  activity `x_e` for every edge (variable `some e`) and the field variable `q` (variable `none`);
* `exAI_edgeLog E`: its formal logarithm;
* `exAI_mon μ k`: the exponent of the monomial `x^μ q^k`;
* `exAI_edgeLam μ k`: the coefficient of `x^μ q^k` in the logarithm for the support graph of `μ`;
* `exAI_spec`: the specialisation of the variables, `x_e ↦ v` and `q ↦ q`.
-/

set_option autoImplicit false

open Filter

namespace Ising3D

noncomputable section

/-! ### The torus polynomial, its logarithm and `Φ` -/

/-- The odd boundary `∂A` of a set `A` of edges of the torus `T_L`: the sites lying on an odd
number of edges of `A` (tex l.765-768). -/
def exAI_odd (L : ℕ) [NeZero L] (A : Finset (Sym2 (InfraSite L))) : Finset (InfraSite L) :=
  Finset.univ.filter fun x ↦ Odd (A.filter fun e ↦ x ∈ e).card

/-- The torus polynomial in a field, `P_L(v, q) = ∑_{A ⊆ E(T_L)} v^{|A|} q^{|∂A|/2}` (equation
`field:source-poly`, tex l.766-768); the variable `0` is `v`, the variable `1` is `q`. -/
def exAI_P (L : ℕ) [NeZero L] : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ (infraEdges L).powerset,
    MvPolynomial.X 0 ^ A.card * MvPolynomial.X 1 ^ ((exAI_odd L A).card / 2)

/-- The formal logarithm `log P_L(v, q) = ∑_{r ≥ 1} (-1)^{r+1} (P_L - 1)^r / r` in `ℚ[[v, q]]`. -/
def exAI_logP (L : ℕ) [NeZero L] : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_P L) : MvPowerSeries (Fin 2) ℚ) - 1)

/-- `Φ(v, q) = lim_{L → ∞} L^{-3} log P_L(v, q)` (equation `field:local-phi`, tex l.774-776),
the coefficientwise limit along the tori of side `L = 3, 4, …`. By `exAI_stab` every coefficient
is eventually constant. -/
def exAI_Phi : MvPowerSeries (Fin 2) ℚ := fun e ↦
  limUnder atTop fun L : ℕ ↦ MvPowerSeries.coeff e (exAI_logP (L + 3)) / ((L + 3 : ℕ) : ℚ) ^ 3

/-! ### The arrays -/

/-- `h_{i,k} = [v^i q^k] ∂_v Φ = (i + 1) [v^{i+1} q^k] Φ` (equation `field:ht-coefficients`,
tex l.779-783; the paper writes `h_{m-1,k}`), as a rational number. -/
def exAI_hQ (i k : ℕ) : ℚ :=
  (i + 1 : ℚ) * MvPowerSeries.coeff (Finsupp.single 0 (i + 1) + Finsupp.single 1 k) exAI_Phi

/-- `a_{m,k} = [v^m q^k] q ∂_q Φ = k [v^m q^k] Φ` (equation `field:ht-coefficients`,
tex l.779-783), as a rational number. -/
def exAI_aQ (m k : ℕ) : ℚ :=
  (k : ℚ) * MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi

/-- The integer array `h_{i,k}`: the integer part of `exAI_hQ i k`, which is an integer
(`exAI_integral`, `exAI_h_cast`). -/
def exAI_h (i k : ℕ) : ℤ := ⌊exAI_hQ i k⌋

/-- The integer array `a_{m,k}`: the integer part of `exAI_aQ m k`, which is an integer
(`exAI_integral`, `exAI_a_cast`). -/
def exAI_a (m k : ℕ) : ℤ := ⌊exAI_aQ m k⌋

/-! ### Edge activities -/

section Edge

variable {V : Type*} [DecidableEq V]

/-- The polynomial `∑_{A ⊆ E} (∏_{e ∈ A} x_e) q^{|∂A|/2}` of a finite graph with edge set `E`,
with an independent activity `x_e` (variable `some e`) for every edge and the field variable `q`
(variable `none`); `∂A` is the set of vertices of odd degree in `A` (`cubAA_bdry`). This is
equation `field:source-poly` with independent edge activities (tex l.4000). -/
def exAI_edgeP (E : Finset (Sym2 V)) : MvPolynomial (Option (Sym2 V)) ℤ :=
  ∑ A ∈ E.powerset, (∏ e ∈ A, MvPolynomial.X (some e)) *
    MvPolynomial.X none ^ ((cubAA_bdry A).card / 2)

/-- The formal logarithm of `exAI_edgeP E` in `ℚ[[x_e, q]]`. -/
def exAI_edgeLog (E : Finset (Sym2 V)) : MvPowerSeries (Option (Sym2 V)) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) :
      MvPowerSeries (Option (Sym2 V)) ℚ) - 1)

/-- The exponent of the monomial `x^μ q^k`. -/
def exAI_mon (μ : Sym2 V →₀ ℕ) (k : ℕ) : Option (Sym2 V) →₀ ℕ :=
  μ.mapDomain some + Finsupp.single none k

/-- The connected coefficient in a field: the coefficient of `x^μ q^k` in the logarithm of
`exAI_edgeP` for the support graph of the edge multiplicity `μ`. Every finite graph containing
the support gives the same value (`exAI_coeff_edgeLog`). -/
def exAI_edgeLam (μ : Sym2 V →₀ ℕ) (k : ℕ) : ℚ :=
  MvPowerSeries.coeff (exAI_mon μ k) (exAI_edgeLog μ.support)

/-- The specialisation of the variables: every edge activity becomes `v` (variable `0`), the
field variable stays `q` (variable `1`). -/
def exAI_spec : Option (Sym2 V) → Fin 2 := fun s ↦ s.elim 1 fun _ ↦ 0

end Edge

/-! ### Basic facts -/

/-- The odd boundary of a set of torus edges is the boundary `cubAA_bdry` of stage AA. -/
theorem exAI_odd_eq_bdry (L : ℕ) [NeZero L] (A : Finset (Sym2 (InfraSite L))) :
    exAI_odd L A = cubAA_bdry A := by
  ext x
  rw [cubAA_mem_bdry, exAI_odd, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩

end

end Ising3D
