import Mathlib

/-!
# Paper I · Differential Transcendence and Non-Holonomicity of the Three-Dimensional Ising Model

Start with Part II for the ten statements from arXiv:2612.02396v1. Each group of
theorems uses a different set of variables.

* **Section 2 and Appendix A.** At high temperature, set the two transverse
  couplings equal. The rational coefficients in `u` record the first poles in `q`.
* **Section 3.** At low temperature, expand in `q = exp(−4K_x)` and
  `u = exp(−4K_⊥)`. Theorem 3.1 has separate formal and analytic statements.
* **Section 4.** In the isotropic model, `z = tanh K`. The base field changes
  from `ℂ(z)` to the Laurent expansions of global meromorphic functions in 4.6.

Read `¬ SatisfiesADE G` as “no nonzero polynomial relation among the derivatives
of `G` holds over the indicated field.” The other ADE predicates specify the
derivatives and domain in each case.

Each placeholder corresponds to a proof in `Verification.Proofs.PaperI`.
This specification imports only Mathlib.
-/

noncomputable section

namespace Ising3D

/-! # Part I. Definitions -/

/-! ## Finite boxes and the high-temperature pressure series

Start with open boxes and even subgraphs. Divide the logarithm by the number
of sites and take each coefficient separately. The three squared variables
are `q`, `u` and `v`. Identifying all three gives `isotropicSeries`.
-/

section
noncomputable section
open Filter Topology
open scoped PowerSeries Polynomial

/-- Sites of the simple cubic lattice `ℤ³`. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The unit lattice vector in direction `d`. -/
def unitVec (d : Fin 3) : Site := Pi.single d 1

/-- The open box `[L 0] × [L 1] × [L 2]`: the sites `x` with `0 ≤ x i < L i`. -/
def box (L : Fin 3 → ℕ) : Finset Site :=
  Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (L i)

/-- Nearest-neighbour bonds of a finite region `Λ` with free boundary: the pair `(x, d)` stands
for the bond `{x, x + e_d}`, and both of its ends lie in `Λ`. -/
def bonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  (Λ ×ˢ Finset.univ).filter fun b ↦ b.1 + unitVec b.2 ∈ Λ

/-- The number of bonds of `E` that meet the site `x`. -/
def bondDegree (E : Finset (Site × Fin 3)) (x : Site) : ℕ :=
  (E.filter fun b ↦ b.1 = x ∨ b.1 + unitVec b.2 = x).card

/-- The even subgraphs of `Λ`: sets of bonds of `Λ` in which every site has even degree. -/
def evenSubgraphs (Λ : Finset Site) : Finset (Finset (Site × Fin 3)) :=
  (bonds Λ).powerset.filter fun E ↦ ∀ x ∈ Λ, Even (bondDegree E x)

/-- The high-temperature polynomial `Z_Λ^{HT}(x, y, z) = Σ_E x^{|E_x|} y^{|E_y|} z^{|E_z|}`, the
sum over the even subgraphs `E` of `Λ`; the variable `d : Fin 3` is `tanh K_d`. -/
def htPolynomial (Λ : Finset Site) : MvPolynomial (Fin 3) ℤ :=
  ∑ E ∈ evenSubgraphs Λ, ∏ b ∈ E, MvPolynomial.X b.2

/-- `log Z_Λ^{HT}` as a formal power series in `x, y, z` with rational coefficients. -/
def htLog (Λ : Finset Site) : MvPowerSeries (Fin 3) ℚ :=
  (PowerSeries.log ℚ).subst
    (((MvPolynomial.map (Int.castRingHom ℚ) (htPolynomial Λ) : MvPolynomial (Fin 3) ℚ) :
      MvPowerSeries (Fin 3) ℚ) - 1)

/-- The reduced high-temperature free energy `f(q, u, v) = lim_B N⁻¹ log Z_B^{HT}`, the
coefficientwise limit over boxes `B = [L 0] × [L 1] × [L 2]` with all sides tending to infinity
(`N = L 0 * L 1 * L 2` sites). It is a power series in `q = x²`, `u = y²`, `v = z²`: the
coefficient of `q^a u^b v^c` is the limit of the coefficient of `x^{2a} y^{2b} z^{2c}`. (An even
subgraph has an even number of bonds in each direction, so no other monomials occur.) -/
def htFreeEnergy : MvPowerSeries (Fin 3) ℚ := fun m ↦
  limUnder atTop fun L : Fin 3 → ℕ ↦
    MvPowerSeries.coeff (2 • m) (htLog (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ)

/-- The isotropic reduced pressure `p(t) = f(t, t, t)`, a power series in `t = tanh² K`. -/
def isotropicSeries : ℚ⟦X⟧ :=
  MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) htFreeEnergy

/-- The `k`-th formal derivative `G^{(k)}` of a power series in one variable. -/
def iterDeriv (k : ℕ) (G : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  (fun H : ℂ⟦X⟧ ↦ PowerSeries.derivative H)^[k] G

end

end

/-! ## Spins -/

section
noncomputable section
open Filter Topology

/-- The spin at `x` in the configuration whose set of minus spins is `S`. -/
def spin {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ := if x ∈ S then -1 else 1

end

end

/-! ## Equal transverse couplings

Identifying `u` with `v` leaves two variables. The coefficient of `uⁿ` then
collects all original terms with transverse exponents adding up to `n`.
-/

section
open scoped PowerSeries Polynomial
noncomputable section

/-- The equal-transverse germ `F(q, u) = f(q, u, u)`; variable `0` is `q`, variable `1` is `u`. -/
def equalTransverse : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.rename ![0, 1, 1] htFreeEnergy

end

end

/-! ## Rational functions regular at a point

At a potential pole, check membership in `regAt ζ` before interpreting
`ratEval ζ`. In A.1 the factor `1 − qʳ` cancels the simple pole.
-/

section
open scoped Polynomial

/-- The value at `z` of a rational function in `q` (a junk value if `z` is a pole). -/
noncomputable def ratEval (z : ℂ) (f : RatFunc ℚ) : ℂ := RatFunc.eval (algebraMap ℚ ℂ) z f

/-- The rational functions in `q` that are regular at `z`: the reduced denominator does not
vanish at `z`. -/
noncomputable def regAt (z : ℂ) : Subring (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ ℂ) z f.denom ≠ 0}
  mul_mem' := by
    intro f g hf hg h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd f g) h
    rw [Polynomial.eval₂_mul] at this
    exact (mul_eq_zero.mp this).elim hf hg
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_add_dvd f g) h
    rw [Polynomial.eval₂_mul] at this
    exact (mul_eq_zero.mp this).elim hf hg
  zero_mem' := by simp
  neg_mem' := by
    intro f hf h
    have hneg : -f = RatFunc.C (-1) * f := by simp
    rw [hneg] at h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd (RatFunc.C (-1)) f) h
    rw [RatFunc.denom_C, one_mul] at this
    exact hf this

end

/-! ## Transverse coefficients and mixed jets

A slice `R_{j,k}` fixes the two transverse powers separately. Their sum
over `j + k = n` is `T_n`. Theorem 2.1 uses mixed derivatives, while
Corollary 2.2 fixes `q` and only differentiates the remaining variable.
-/

section
open scoped PowerSeries Polynomial
noncomputable section

/-- The germ `F^ρ(q, u) = f(q, u, ρ u)` on the plane `z² = ρ y²`. -/
def transverseRatio (ρ : ℚ) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.subst
    (![MvPowerSeries.X 0, MvPowerSeries.X 1, MvPowerSeries.C ρ * MvPowerSeries.X 1] :
      Fin 3 → MvPowerSeries (Fin 2) ℚ) htFreeEnergy

/-- Exponents of the longitudinal variable and the two transverse variables. -/
def expo (a j k : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, j, k]

/-- Extract the coefficient of `v^j w^k` as a series in the longitudinal variable. -/
def slice (Δ : MvPowerSeries (Fin 3) ℚ) (j k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (expo a j k) Δ

/-- `T_n(q) = Σ_{j+k=n} R_{j,k}(q)`: the coefficient of `u^n` in `F(q, u) = Σ_n T_n(q) u^n`. -/
def transverseCoeff (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) equalTransverse

/-- `G` satisfies an algebraic differential equation over `ℂ(t)`: a nonzero polynomial `P` with
coefficients in `ℂ[t]` (equivalently in `ℂ(t)`) has `P(G, G', G'', …) = 0`. -/
def SatisfiesADE (G : ℂ⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧
    MvPolynomial.aeval (fun k ↦ iterDeriv k G) P = 0

/-- The jet `δ^a ∂_q^b G` of a two-variable series, with `δ = u ∂_u`. -/
def mixedJet (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) : MvPowerSeries (Fin 2) ℂ :=
  (fun H ↦ MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H)^[a] ((⇑(MvPowerSeries.pderiv 0))^[b] G)

end

end

/-! ## Hasse derivatives and Laurent series

Theorem 4.5 works modulo two. A Hasse derivative uses the integer binomial
coefficient directly, so its definition never divides by a factorial.
-/

section
noncomputable section
open scoped Polynomial PowerSeries
section HasseDeriv
variable {R : Type*} [CommSemiring R]

/-- The `j`-th Hasse derivative `∂^{[j]} f = Σ_n binom(n + j, j) f_{n+j} zⁿ` of a power series
`f = Σ_n f_n zⁿ`. -/
def hasseObsDeriv (j : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.choose (n + j) j : R) * PowerSeries.coeff (n + j) f

end HasseDeriv
section Jets

/-- The field `(ZMod p)⸨z⸩` of Laurent series as an algebra over the field `RatFunc (ZMod p)`
of rational functions: Mathlib's scoped instance `RatFunc.liftAlgebra`, specialised and made
available without `open scoped RatFunc` (with the general scoped instance in scope, instance
search for the module structure of intermediate fields exceeds the default limits). -/
instance hasseObsLaurentAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) :=
  RatFunc.liftAlgebra (ZMod p) (LaurentSeries (ZMod p))

end Jets
end

end

/-! ## Jets in characteristic two -/

section
noncomputable section
open PowerSeries

/-- Normalised jets `∂^{[j]} f / f ∈ F₂((z))` of a power series. -/
def modTwoJet (f : (ZMod 2)⟦X⟧) (j : ℕ) : LaurentSeries (ZMod 2) :=
  ((hasseObsDeriv j f : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) / (f : LaurentSeries (ZMod 2))

end

end

/-! ## Thermodynamic series and weighted jet spans

Theorem 4.4 studies pairs and triples of ordinary derivatives over `ℂ(z)`.
Theorem 4.5 instead counts monomials of bounded weight in normalized Hasse
derivatives over `𝔽₂`. The order `j` contributes weight `j` per factor.
-/

section
noncomputable section
open PowerSeries

/-- The reduced free energy `F(z) = p(z²)` in `ℂ⟦z⟧`. -/
def artIndepF : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) (expand 2 two_ne_zero isotropicSeries)

/-- `H = F'` in `ℂ⟦z⟧`. -/
def artIndepH : ℂ⟦X⟧ := PowerSeries.derivative artIndepF

/-- The pressure `P = log 2 - (3/2) log(1 - z²) + F`; the middle term is
`Σ_{n ≥ 2, n even} (3/n) zⁿ`. -/
def artIndepP : ℂ⟦X⟧ :=
  C (Real.log 2 : ℂ) + mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artIndepF

/-- The energy per site `u = -J (3z + (1 - z²) H)` for a coupling `J`. -/
def artIndepEnergy (J : ℂ) : ℂ⟦X⟧ := -(C J * (3 * X + (1 - X ^ 2) * artIndepH))

/-- The weighted polynomial span `𝒲_f(N) ⊆ F₂⸨z⸩`: the `F₂`-span of the monomials
`z^k Π_j a_j(f)^{e_j}` of weight `k + Σ_j j e_j ≤ N`, `a_j(f) = ∂^{[j]} f / f` (Section 4). -/
def artIndepWeightSpan (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    Submodule (ZMod 2) (LaurentSeries (ZMod 2)) :=
  Submodule.span (ZMod 2) {w | ∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ N ∧
    w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k * e.prod (fun j m ↦ modTwoJet f j ^ m)}

end

end

/-! ## The growth condition

In Theorem 4.5 fix an integral representative `E` of `exp p`. For any proposed
constant `C` there is a weight cutoff `N` where the dimension exceeds
`C (N + 1)²`. This is a statement about the absence of a uniform bound.
-/

section
noncomputable section
open PowerSeries

/-- The statement of Theorem 4.5 (`artIndep_superquadratic`) as a proposition: for every
`E ∈ 1 + tℤ⟦t⟧` with `exp p = E`, `dim 𝒲_{Ḡ}(N) / N²` is unbounded, where `G(z) = E(z²)`. -/
def artIndep_growthStatement : Prop :=
  ∀ E : ℤ⟦X⟧, constantCoeff E = 1 →
    (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E →
      ∀ C : ℕ, ∃ N : ℕ, C * (N + 1) ^ 2 < Module.finrank (ZMod 2)
        (artIndepWeightSpan (map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E)) N)

end

end

/-! ## Plus boundary conditions and the finite-volume sum

For the low-temperature expansion, count each bond meeting the box once.
Only spins inside the box vary. This convention determines `lowT_Z` below.
-/

section
noncomputable section
open Filter Topology

/-- The bonds `{x, x + e_d}` of `ℤ³`, encoded as `(x, d)`, with at least one end in `Λ`: the
internal bonds of `Λ` and the bonds crossing its boundary. -/
def quickEvalHt_plusBonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  (Λ ×ˢ Finset.univ) ∪ (Λ ×ˢ Finset.univ).image fun b ↦ (b.1 - unitVec b.2, b.2)

/-- The energy `Σ_{(x, d) ∈ E} K_d σ_x σ_{x + e_d}` of the bonds `E` in the configuration with set
of minus spins `S`. -/
def quickEvalHt_energy (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ) (S : Finset Site) : ℝ :=
  ∑ b ∈ E, K b.2 * (spin S b.1 * spin S (b.1 + unitVec b.2))

/-- The unnormalised expectation `Σ_{S ⊆ Λ} A(S) exp(energy_E(S))`. The spins outside `Λ` are `+1`
(as `S ⊆ Λ`); the partition function is the value at the observable `1`. -/
def quickEvalHt_sum (Λ : Finset Site) (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ)
    (A : Finset Site → ℝ) : ℝ :=
  ∑ S ∈ Λ.powerset, A S * Real.exp (quickEvalHt_energy E K S)

end

end

/-! ## Series for the meromorphic transcendence theorem

In Theorem 4.6, `artMerF`, `artMerH`, `artMerP` and `artMerEnergy` have the
same formulas as their `artIndep` counterparts in 4.4. The coefficient
field changes. Here `G` denotes the normalized partition function.
-/

section
noncomputable section
open PowerSeries Filter Topology
open scoped Polynomial

/-- The reduced free energy `F(z) = p(z²)` in `ℂ⟦z⟧`. -/
def artMerF : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) (expand 2 two_ne_zero isotropicSeries)

/-- The same germ with rational coefficients, `F(z) = p(z²) ∈ ℚ⟦z⟧`. -/
def artMerFQ : ℚ⟦X⟧ := expand 2 two_ne_zero isotropicSeries

/-- `H = F'` in `ℂ⟦z⟧`. -/
def artMerH : ℂ⟦X⟧ := PowerSeries.derivative artMerF

/-- The normalised unit `G = exp F`, i.e. `G(z) = E(z²)` with `E = exp p`. -/
def artMerG : ℂ⟦X⟧ :=
  map (algebraMap ℚ ℂ)
    (expand 2 two_ne_zero ((PowerSeries.exp ℚ).subst isotropicSeries : ℚ⟦X⟧))

/-- The pressure `P = log 2 - (3/2) log(1 - z²) + F`; the middle term is
`Σ_{n ≥ 2, n even} (3/n) zⁿ`. -/
def artMerP : ℂ⟦X⟧ :=
  C (Real.log 2 : ℂ) + mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artMerF

/-- The energy per site `u = -J (3z + (1 - z²) H)` for a coupling `J`. -/
def artMerEnergy (J : ℂ) : ℂ⟦X⟧ := -(C J * (3 * X + (1 - X ^ 2) * artMerH))

/-- The sum `h(z) = Σ hₙ zⁿ` of a complex power series (meaningful on its disc of convergence). -/
def artMerSum (h : ℂ⟦X⟧) (z : ℂ) : ℂ := ∑' n, coeff n h * z ^ n

end

end

/-! ## Geometric bounds on coefficients -/

section
noncomputable section
open PowerSeries Filter Topology
open scoped Polynomial

/-- `f` has geometrically bounded coefficients, `‖fₙ‖ ≤ C Bⁿ` for some `C` and `B > 0`
(equivalently, `f` has a positive radius of convergence). -/
def artMerGeom (f : ℂ⟦X⟧) : Prop := ∃ C B : ℝ, 0 < B ∧ ∀ n, ‖coeff n f‖ ≤ C * B ^ n

end

end

/-! ## The pressure over the rationals -/

section
noncomputable section
open PowerSeries Filter Topology
open scoped Polynomial

/-- The rational series `P - log 2 = Σ_{n ≥ 2, n even} (3/n) zⁿ + F`. -/
def artMerPQ : ℚ⟦X⟧ :=
  mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0) + artMerFQ

end

end

/-! ## The formal low-temperature series

At low temperature `q` and `u` now stand for exponentials of the couplings.
Count bonds crossing the boundary of the minus-spin set, group configurations
by their exponents `(A,B)` and take the logarithm of `Ξ_L`. The formal part of
Theorem 3.1 proves convergence of each coefficient after division by `L³`.
-/

section
open Filter Topology

/-- The direction-`i` bonds `{v, v + e_i}` with exactly one end in `S`, encoded by the lower end
`v` (bonds to sites outside a box are included). -/
def lowT_bdry (i : Fin 3) (S : Finset Site) : Finset Site :=
  (S ∪ S.image (· - unitVec i)).filter fun v ↦ (v ∈ S) ≠ (v + unitVec i ∈ S)

/-- `A(S) = |∂_x S| / 2`. -/
def lowT_A (S : Finset Site) : ℕ := (lowT_bdry 0 S).card / 2

/-- `B(S) = (|∂_y S| + |∂_z S|) / 2`. -/
def lowT_B (S : Finset Site) : ℕ := ((lowT_bdry 1 S).card + (lowT_bdry 2 S).card) / 2

/-- `d(m) = ⌊m² / 4⌋`. -/
def lowT_d (m : ℕ) : ℕ := m ^ 2 / 4

/-- The cube `Λ_L = [0, L)³`. -/
def lowT_cube (L : ℕ) : Finset Site := box fun _ ↦ L

/-- `Ξ_L(q, u) = Σ_{S ⊆ Λ_L} q^{A(S)} u^{B(S)}`, variable `0` is `q`, variable `1` is `u`. -/
noncomputable def lowT_Xi (L : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ (lowT_cube L).powerset, MvPolynomial.X 0 ^ lowT_A S * MvPolynomial.X 1 ^ lowT_B S

/-- The formal logarithm `log Ξ_L = Σ_{k ≥ 1} (-1)^{k+1} (Ξ_L - 1)^k / k ∈ ℚ[[q, u]]`. -/
noncomputable def lowT_logXi (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (lowT_Xi L) : MvPowerSeries (Fin 2) ℚ) - 1)

/-- The formal reduced pressure `f(q, u)`: the coefficientwise limit of `L^{-3} log Ξ_L`. -/
noncomputable def lowT_freeEnergy : MvPowerSeries (Fin 2) ℚ := fun e ↦
  limUnder atTop fun L : ℕ ↦ MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3

/-- The exponent of the monomial `q^a u^m`. -/
noncomputable def lowT_mono (a m : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 m

/-- The plus-boundary partition function of `Λ_L` with couplings `(K_x, K_⊥, K_⊥)`: free spins on
`Λ_L`, plus spins outside, and every bond meeting `Λ_L` counted once. -/
noncomputable def lowT_Z (L : ℕ) (Kx Kp : ℝ) : ℝ :=
  quickEvalHt_sum (lowT_cube L) (quickEvalHt_plusBonds (lowT_cube L)) ![Kx, Kp, Kp] fun _ ↦ 1

/-- `G(q, u)` satisfies an algebraic differential equation in `u` alone over `ℂ(q, u)`: a nonzero
polynomial with coefficients in `ℂ[q, u]` vanishes on the jets `δ^a G`, `δ = u ∂/∂u`
(`mixedJet G a 0`). Denominators in `ℂ(q, u)` can be cleared, so this is the general case. -/
def lowT_SatisfiesADEu (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
    MvPolynomial.aeval (fun a : ℕ ↦ mixedJet G a 0) P = 0

/-- The same with the ordinary derivative `∂/∂u` in place of `δ`. -/
def lowT_SatisfiesADEuOrd (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
    MvPolynomial.aeval (fun a : ℕ ↦ (⇑(MvPowerSeries.pderiv 1))^[a] G) P = 0

end

/-! ## Analytic functions at low temperature

The analytic part of Theorem 3.1 supplies convergence on a complex polydisc.
The operations `δ = u ∂_u` and `∂_u` both hold the first coordinate fixed.
-/

section
/-- The radius `ρ = e^{-24}` of the analytic polydisc. -/
noncomputable def lowTA_rho : ℝ := Real.exp (-24)

/-- The open polydisc `{(q, u) : |q| < r, |u| < r}` in `ℂ²`. -/
def lowTA_polydisc (r : ℝ) : Set (ℂ × ℂ) := {x | ‖x.1‖ < r ∧ ‖x.2‖ < r}

/-- The analytic reduced pressure: the sum `Σ_e [q^{e₀} u^{e₁}] f · q^{e₀} u^{e₁}` of the formal
reduced pressure `f = lowT_freeEnergy`. -/
noncomputable def lowTA_F (x : ℂ × ℂ) : ℂ :=
  ∑' e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1

/-- The Euler derivative `δG = u ∂G/∂u` in the second variable, the first one held fixed. -/
noncomputable def lowTA_deltaU (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  x.2 * deriv (fun u ↦ G (x.1, u)) x.2

/-- The ordinary derivative `∂G/∂u` in the second variable, the first one held fixed. -/
noncomputable def lowTA_derivU (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  deriv (fun u ↦ G (x.1, u)) x.2

/-- `G` satisfies an algebraic differential equation in `u` alone (for `δ = u ∂/∂u`) on the
polydisc of radius `r`: a nonzero polynomial with coefficients in `ℂ[q, u]` vanishes on the jets
`G, δG, δ²G, …` at every point of the polydisc. -/
def lowTA_ADEuOn (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_deltaU^[a] G) x) P = 0

/-- The same as `lowTA_ADEuOn` with the ordinary derivative `∂/∂u`. -/
def lowTA_ADEuOrdOn (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_derivU^[a] G) x) P = 0

end

/-! ## Laurent series over the complex numbers -/

section
open scoped PowerSeries Polynomial LaurentSeries
noncomputable section

/-- The field `ℂ⸨z⸩` of Laurent series as an algebra over `ℂ(z)` (Mathlib's scoped
`RatFunc.liftAlgebra`, specialised as in `hasseObsLaurentAlgebra`). -/
instance comb_laurentAlgebraC : Algebra (RatFunc ℂ) (LaurentSeries ℂ) :=
  RatFunc.liftAlgebra ℂ (LaurentSeries ℂ)

end

end

/-! ## Pressure and partition function on a slit domain

The reduced function is analytic at the origin. The full pressure adds
two logarithms. Corollary 3.2 chooses their principal branches by removing
the nonpositive real axis from each coordinate.
-/

section
open scoped Polynomial

/-- The finite-volume logarithm obtained by summing the formal logarithm at the origin. -/
noncomputable def lowTX_ell (L : ℕ) (x : ℂ × ℂ) : ℂ :=
  ∑' e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1

/-- The slit polydisc: points of the open polydisc of radius `r` with `q, u ∉ (-∞, 0]`. -/
def lowTX_slit (r : ℝ) : Set (ℂ × ℂ) :=
  {x | x ∈ lowTA_polydisc r ∧ x.1 ∈ Complex.slitPlane ∧ x.2 ∈ Complex.slitPlane}

/-- The full pressure `𝒫 = -¼ log q - ½ log u + F(q, u)` (principal branches). -/
noncomputable def lowTX_pressure (x : ℂ × ℂ) : ℂ :=
  -(1 / 4) * Complex.log x.1 - (1 / 2) * Complex.log x.2 + lowTA_F x

/-- The full partition function per site `𝒵 = exp 𝒫`. -/
noncomputable def lowTX_partitionZ (x : ℂ × ℂ) : ℂ := Complex.exp (lowTX_pressure x)

end

/-! ## Anisotropic pressures and their derivatives

Return to high temperature for Theorem 2.1. Here `q` and `u` are squared
hyperbolic tangents. The four functions are the reduced and full pressures
and their respective exponentials.
-/

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology
noncomputable section

/-- The reduced pressure `𝓕(q, u) = f(q, u, u)` of `eq:anisotropic-definitions` as a function,
the sum of the coefficientwise series. -/
def combR_anisoF (x : ℂ × ℂ) : ℂ :=
  ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
    (x.1 ^ m 0 * x.2 ^ (m 1 + m 2))

/-- The pressure `𝒫 = log 2 - ½ log(1 - q) - log(1 - u) + 𝓕` (principal logarithms). -/
def combR_anisoP (x : ℂ × ℂ) : ℂ :=
  (Real.log 2 : ℂ) - (1 / 2) * Complex.log (1 - x.1) - Complex.log (1 - x.2) + combR_anisoF x

/-- The normalised partition function per site `𝒢 = e^𝓕`. -/
def combR_anisoG (x : ℂ × ℂ) : ℂ := Complex.exp (combR_anisoF x)

/-- The partition function per site `𝒵 = e^𝒫 = 2𝒢/((1 - q)^{1/2}(1 - u))`. -/
def combR_anisoZ (x : ℂ × ℂ) : ℂ := Complex.exp (combR_anisoP x)

/-- The partial derivative `∂_q` in the first variable. -/
def combR_derivQ (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ := deriv (fun q ↦ G (q, x.2)) x.1

/-- The mixed jet `(u∂_u)^a ∂_q^b G` of a function of `(q, u)`. -/
def combR_jet (G : ℂ × ℂ → ℂ) (a b : ℕ) : ℂ × ℂ → ℂ :=
  lowTA_deltaU^[a] (combR_derivQ^[b] G)

/-- `G` satisfies an algebraic partial differential equation on the polydisc of radius `r`: a
nonzero polynomial with coefficients in `ℂ[q, u]` in the jets `(u∂_u)^a ∂_q^b G` vanishes at
every point of the polydisc. -/
def combR_ADE2On (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun ab ↦ combR_jet G ab.1 ab.2 x) P = 0

end

end

/-! ## Ordinary transverse derivatives on a domain

Corollary 3.2 uses `NoTransverseODE` to group four exclusions. For each of
the Euler and ordinary derivatives it rules out both a polynomial relation
among the derivatives and a linear relation with polynomial coefficients.
-/

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology
noncomputable section

/-- `G` satisfies an algebraic differential equation in `V` for the ordinary derivative `∂_V`
(`Q` held fixed) on the set `S`, with coefficients in `ℂ[Q, V]`. -/
def combR_ADEuOrdOnSet (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ S,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_derivU^[a] G) x) P = 0

/-- An algebraic differential equation in the transverse Euler derivatives on `S`. -/
def lowTX_ADEuOnSet (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ S,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_deltaU^[a] G) x) P = 0

/-- A nonzero linear relation with polynomial coefficients among the Euler derivatives. -/
def combR_DFiniteuOnSet (h : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧ ∀ x ∈ S,
    (a.sum fun i c ↦ MvPolynomial.eval ![x.1, x.2] c * (lowTA_deltaU^[i] h) x) = 0

/-- The same with the ordinary derivative `∂_V`. -/
def combR_DFiniteuOrdOnSet (h : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧ ∀ x ∈ S,
    (a.sum fun i c ↦ MvPolynomial.eval ![x.1, x.2] c * (lowTA_derivU^[i] h) x) = 0

/-- No algebraic or linear transverse ODE with polynomial coefficients holds on `S`.
The two pairs use the Euler derivative and the ordinary derivative, respectively. -/
def NoTransverseODE (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  (¬ lowTX_ADEuOnSet G S ∧ ¬ combR_DFiniteuOnSet G S) ∧
    (¬ combR_ADEuOrdOnSet G S ∧ ¬ combR_DFiniteuOrdOnSet G S)

end

end

/-! ## The partition function per site

Return to the single variable `z`. The full partition function has constant
term two. Subtracting `log 2` first lets us exponentiate over the rationals.
-/

section
set_option autoImplicit false
open PowerSeries
noncomputable section

/-- The partition function per site with rational coefficients,
`𝒵 = 2 exp(P - log 2) = 2 exp(-(3/2) log(1 - z²) + F) ∈ ℚ⟦z⟧`. -/
def combQI_ZQ : ℚ⟦X⟧ := C (2 : ℚ) * ((PowerSeries.exp ℚ).subst artMerPQ : ℚ⟦X⟧)

/-- **The partition function per site** `𝒵 = 2 G / (1 - z²)^{3/2} = e^P ∈ ℂ⟦z⟧`. -/
def combQI_Z : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) combQI_ZQ

end

end

/-! ## The field of meromorphic germs

The coefficients in Theorem 4.6 come from functions meromorphic on the
whole complex plane. Expand each at zero, then adjoin one of the six
thermodynamic series to this field at a time.
-/

section
set_option autoImplicit false
open PowerSeries Filter Topology
noncomputable section

/-- `x ∈ ℂ⸨z⸩` is the **Laurent expansion at `0`** of the function `c`: for some `N`, the series
`z^N x` is a power series `p` with positive radius of convergence (`artMerGeom p`) and
`z^N c(z) = Σ pₙ zⁿ` on a punctured neighbourhood of `0`. Only the germ of `c` on punctured
neighbourhoods of `0` matters, and `x` is determined by it (`combQI_isLaurentAt0_unique`). -/
def combQI_IsLaurentAt0 (c : ℂ → ℂ) (x : LaurentSeries ℂ) : Prop :=
  ∃ (N : ℕ) (p : ℂ⟦X⟧), artMerGeom p ∧
    HahnSeries.single (N : ℤ) (1 : ℂ) * x = HahnSeries.ofPowerSeries ℤ ℂ p ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ N * c z = artMerSum p z

/-- The set of Laurent expansions at `0` of the functions meromorphic on `ℂ`. -/
def combQI_merSet : Set (LaurentSeries ℂ) :=
  {x | ∃ c : ℂ → ℂ, MeromorphicOn c Set.univ ∧ combQI_IsLaurentAt0 c x}

/-- The field `𝕄 = Mer(ℂ)` inside `ℂ⸨z⸩`: the subfield generated by the Laurent expansions at
`0` of the functions meromorphic on `ℂ`. By `combQI_coe_merField` it consists exactly of these
expansions. -/
def combQI_merField : Subfield (LaurentSeries ℂ) := Subfield.closure combQI_merSet

/-- `𝕄(h)`: the subfield of `ℂ⸨z⸩` generated over `𝕄 = Mer(ℂ)` by the germ `h`. -/
def combQI_merAdjoin (h : ℂ⟦X⟧) : IntermediateField ↥combQI_merField (LaurentSeries ℂ) :=
  IntermediateField.adjoin ↥combQI_merField
    ({HahnSeries.ofPowerSeries ℤ ℂ h} : Set (LaurentSeries ℂ))

end

end

/-! # Part II. Selected theorems

## A. Anisotropic high temperature · Theorem 2.1, Corollary 2.2 and Proposition A.1
-/

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

/-- **Theorem 2.1.**
Anisotropic high temperature. For each allowed radius, none of the four functions satisfies a
polynomial PDE in the indicated jets. -/
theorem combR_aniso_function_no_ADE {r : ℝ} (hr : 0 < r) (hr' : r ≤ 121 / 10000) :
    -- Check F, P, exp F and exp P separately for algebraic PDEs in the mixed jets.
    ¬ combR_ADE2On combR_anisoF r ∧ ¬ combR_ADE2On combR_anisoP r ∧
      ¬ combR_ADE2On combR_anisoG r ∧ ¬ combR_ADE2On combR_anisoZ r := by
  sorry

end

section
open scoped Polynomial PowerSeries LaurentSeries RatFunc

/-- **Corollary 2.2, formal part.**
Specialize the rational functions `T_n` at a transcendental `q₀`. The resulting
one-variable formal series satisfies no algebraic ODE. Proposition A.1 below
supplies the rational representatives required by `hT`. -/
theorem equalTransverse_specialization_no_ADE (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (PowerSeries.mk fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n)) := by
  sorry

end

section
open scoped PowerSeries Polynomial LaurentSeries

/-- **Proposition A.1.**
One pair of rational families realizes all the slices and their antidiagonal sums.
At every primitive root of order `r ≥ 2`, each slice of total order below `2r − 1` is
regular, while the sum of order `2r − 1` has a simple pole. -/
theorem first_cyclotomic_pole :
    -- 1. Choose R and T once, before choosing a root of unity.
    ∃ (R : ℕ → ℕ → RatFunc ℚ) (T : ℕ → RatFunc ℚ),
      (∀ j k, (R j k : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) ∧
      (∀ n, (T n : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) ∧
      (∀ n, T n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, R p.1 p.2) ∧

      -- 2. For ζ of order r, every slice and sum below order 2r − 1 is regular at ζ.
      ∀ (r : ℕ), 2 ≤ r → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
        (∀ j k, j + k < 2 * r - 1 → R j k ∈ regAt ζ) ∧
        (∀ n, n < 2 * r - 1 → T n ∈ regAt ζ) ∧

        -- 3. The pole of T_{2r−1} is simple. Multiplying by 1 − qʳ gives a nonzero value at ζ.
        T (2 * r - 1) ∉ regAt ζ ∧
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * T (2 * r - 1) ∈ regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * T (2 * r - 1)) ≠ 0 := by
  sorry

end

section
open Filter Topology

/-! ## B. Low temperature · Theorem 3.1 and Corollary 3.2 -/

/-- **Theorem 3.1, formal part.**
The coefficientwise limit, support and extremal coefficients, and both transverse differential
obstructions. -/
theorem lowT_formal_main :
    -- 1. Fix a monomial and take the infinite-volume limit of its coefficient.
    (∀ e : Fin 2 →₀ ℕ, Tendsto
        (fun L : ℕ ↦ ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
        (𝓝 ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ))) ∧

      -- 2. At transverse order m the largest allowed power of q is d(m) = ⌊m²/4⌋.
      (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      -- That upper bound is attained for every m ≥ 2, with coefficient 1 or 2.
      (∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy =
        if Even m then 1 else 2) ∧

      -- 3. Exclude an algebraic ODE for either choice of transverse derivative.
      ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ lowT_SatisfiesADEuOrd (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) := by
  sorry

end

section
open Filter Topology

/-- **Theorem 3.1, analytic part.**
The holomorphic logarithms vanish at the origin and converge locally uniformly after
division by volume. Their limit sums the formal series, gives the physical pressure
for both couplings above six and satisfies neither transverse differential equation. -/
theorem low_temperature_analytic_limit :
    -- 1. Each finite cube has an analytic logarithm normalized to zero at the origin.
    (∀ L : ℕ, AnalyticOnNhd ℂ (lowTX_ell L) (lowTA_polydisc lowTA_rho) ∧
      lowTX_ell L (0, 0) = 0 ∧
      (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
        (lowTX_ell L x)) ∧
      ∀ x ∈ lowTA_polydisc lowTA_rho,
        Complex.exp (lowTX_ell L x) = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L)) ∧

    -- 2. The logarithms per site converge locally uniformly.
    TendstoLocallyUniformlyOn (fun (L : ℕ) (x : ℂ × ℂ) ↦ lowTX_ell L x / (L : ℂ) ^ 3)
      lowTA_F atTop (lowTA_polydisc lowTA_rho) ∧
    -- The limit sums the formal series and is analytic throughout the polydisc.
    (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) (lowTA_F x)) ∧
      AnalyticOnNhd ℂ lowTA_F (lowTA_polydisc lowTA_rho) ∧

      -- 3. When both couplings exceed six, the physical pressure is Kx + 2Kp + F.
      (∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
        Tendsto (fun L : ℕ ↦ Real.log (lowT_Z L Kx Kp) / (L : ℝ) ^ 3) atTop
          (𝓝 (Kx + 2 * Kp +
            (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re)) ∧
        (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).im = 0) ∧

      -- 4. Every allowed radius gives both differential obstructions.
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOn lowTA_F r) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOrdOn lowTA_F r) := by
  sorry

end

section
open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

/-- **Corollary 3.2.**
Differential transcendence and non-D-finiteness in the transverse variable, for ordinary
and Euler derivatives. The full pressure and partition function use the principal branches.
The transverse response differentiates both transverse couplings together. -/
theorem low_temperature_differential_transcendence {r : ℝ} (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    -- 1. The normalized functions and the response use the full polydisc.
    NoTransverseODE (fun x ↦ Complex.exp (lowTA_F x)) (lowTA_polydisc r) ∧
    (∀ j : ℕ, NoTransverseODE (lowTA_deltaU^[j] lowTA_F) (lowTA_polydisc r)) ∧
    NoTransverseODE (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) (lowTA_polydisc r) ∧

    -- 2. The full pressure and partition function use the slit domain.
    NoTransverseODE lowTX_pressure (lowTX_slit r) ∧
    NoTransverseODE lowTX_partitionZ (lowTX_slit r) ∧
    (∀ x ∈ lowTX_slit r, lowTX_partitionZ x =
      x.1 ^ (-(1 / 4) : ℂ) * x.2 ^ (-(1 / 2) : ℂ) * Complex.exp (lowTA_F x)) ∧

    -- 3. Vary both transverse couplings together. The derivative is 2 − 4δF.
    ∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
      HasDerivAt (fun K : ℝ ↦
          lowTX_pressure ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ)))
        (2 - 4 * lowTA_deltaU lowTA_F
          ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))) Kp ∧
      -- Taking the real part gives the physical response.
      HasDerivAt (fun K : ℝ ↦ Kx + 2 * K +
          (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ))).re)
        (2 - 4 * (lowTA_deltaU lowTA_F
          ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re) Kp := by
  sorry

end

section
open scoped PowerSeries Polynomial LaurentSeries

/-! ## C. Isotropic high temperature · Theorems 4.1, 4.4, 4.5 and 4.6 -/

/-- **Theorem 4.1.**
Infinite derivative spans for the normalized partition function and any power series
satisfying the displayed quadratic identity. -/
theorem comb_partition_span_not_finite :
    -- The derivatives of G span an infinite-dimensional space over ℂ(z).
    ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun j : ℕ ↦ ((iterDeriv j artMerG : ℂ⟦X⟧) : LaurentSeries ℂ))) ∧

    -- The conclusion also holds for every Z satisfying the quadratic identity.
    ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 = 4 * artMerG ^ 2 →
      ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun j : ℕ ↦ ((iterDeriv j Zs : ℂ⟦X⟧) : LaurentSeries ℂ))) := by
  sorry

end

section
open PowerSeries
universe u v

/-- **Theorem 4.4.**
The two pairs of jets have transcendence degree two over ℂ(z). The two triples have
transcendence degree three. -/
theorem combQI_main_thm_indep :
    -- Pairs. H and H′ are independent. The analogous energy pair requires J ≠ 0.
    Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)} :
            Set (LaurentSeries ℂ))) = 2 ∧
      (∀ J : ℂ, J ≠ 0 → Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))} :
            Set (LaurentSeries ℂ))) = 2) ∧

      -- Triples. Test F, F′, F″ together and P, P′, P″ together in a separate clause.
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepF,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepF),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepF))} :
            Set (LaurentSeries ℂ))) = 3 ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepP,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepP),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepP))} :
            Set (LaurentSeries ℂ))) = 3 := by
  sorry

end

section
open PowerSeries

/-- **Theorem 4.5.**
The weighted dimension of the normalized Hasse jets modulo two has no quadratic
upper bound. Unfold `artIndep_growthStatement` to see the quantifiers over `E`,
the bound `C` and the cutoff `N`. -/
theorem artTower_growthStatement_holds : artIndep_growthStatement := by
  sorry

end

section
open PowerSeries
universe u v

/-- **Theorem 4.6.**
Individual transcendence of the six germs over the field of Laurent expansions of globally
meromorphic functions. -/
theorem combQI_main_thm_mer :
    -- First identify the base field with the set of global meromorphic expansions.
    (combQI_merField : Set (LaurentSeries ℂ)) = combQI_merSet ∧

      -- Each of the six extensions adjoins one germ and has transcendence degree one.
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerF) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerH) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerG) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerP) = 1 ∧
      (∀ J : ℂ, J ≠ 0 →
        Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin (artMerEnergy J)) = 1) ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin combQI_Z) = 1 := by
  sorry

end

end Ising3D

end
