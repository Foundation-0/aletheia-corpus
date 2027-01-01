import Ising.PaperII.DifferentialAlgebra.Layers.Main

set_option autoImplicit false

/-!
# Paper II, Appendix I: the representation classes (definitions, stage P2R)

Source: `appendices/I-differential-transcendence.tex` of "Differential Galois theory and the
exact free energy of the three-dimensional Ising model", l.333-470 (the representation classes
`𝒪`, `𝒢_H`, `𝒢_DA`, lem:period, lem:closure).

The paper describes the integrals in two conventions: branches holomorphic jointly in the
parameter `ξ` and the angular variables near a fixed torus, or elements of a common iterated
Laurent series field in the angular variables with `ξ`-powers bounded below; and it says that
"both conventions permit differentiation with respect to `ξ` and integration by parts in each
angular variable". The proofs use these two properties and nothing else. The definitions below
therefore take them as the interface.

* `p2R_GermField E`: a field `K` of germs in the magnetic variable `ξ` over the field `E` of
  constants (the paper's `E'`), with the derivation `∂_ξ` and the coordinate `ξ`. Examples:
  `E((ξ - c))` (file `P2RFormal.lean`), every larger differential field.
* `p2R_DA δ F g`, `p2R_DFin δ F g`: `g` is differentially algebraic, D-finite over the
  subfield `F` for the derivation `δ`. For a germ field the base `F` is `E(ξ)`, `p2R_rat 𝒦`.
* `p2R_TorusInt 𝒦 m`: a convention for integrating over the `m`-torus: a domain `H` of
  integrands with the coordinates `ξ, z_1, …, z_m`, the partial derivatives, and the residue
  `Res_z : H → K`, which is linear over `E[ξ]`, commutes with `∂_ξ` and kills every
  `∂_{z_j}`-derivative. `p2R_mean S Φ = Res_z (Φ / (z_1 ⋯ z_m))` is the normalized angular
  integral `⟨Φ⟩_m` of l.344-347.
* `p2R_JointDFin S Φ`: the mixed derivatives of `Φ` span a finite-dimensional vector space
  over `E(ξ, z)` (eq:periods); `p2R_periods 𝒦` is the set of the periods `⟨Φ⟩_m`.
* `p2R_classO 𝒦`, `p2R_classGH 𝒦`, `p2R_GDA 𝒦`: the classes `𝒪`, `𝒢_H`, `𝒢_DA`. The members
  are described by how they are built; no condition on differential equations enters `𝒢_H` and
  `𝒢_DA` beyond the one on the integrands that the paper states.
* `p2R_Comp 𝒦₁ 𝒦₂`: composition of germs `a(s) ↦ a(b(ξ))`, a partially defined ring
  homomorphism that satisfies the chain rule.
* `p2R_Expansion 𝒦`: an embedding of the formal series `E⟦ξ⟧` in a germ field.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

universe u

/-! ## Differentially algebraic and D-finite elements of a differential field -/

section Differential

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The subfield `F` of `K` is stable under the derivation `δ`. -/
def p2R_Stable (δ : Derivation k K K) (F : IntermediateField k K) : Prop :=
  ∀ a ∈ F, δ a ∈ F

/-- `g ∈ K` is differentially algebraic over the subfield `F` (App. I l.73-76): a nonzero
polynomial with coefficients in `F` vanishes on finitely many of `g, δ g, δ² g, …`. -/
def p2R_DA (δ : Derivation k K K) (F : IntermediateField k K) (g : K) : Prop :=
  ∃ P : MvPolynomial ℕ F, P ≠ 0 ∧ MvPolynomial.aeval (fun n ↦ (⇑δ)^[n] g) P = 0

/-- `g ∈ K` is D-finite over the subfield `F` (App. I l.77-81): `g` satisfies a nontrivial
homogeneous linear differential equation with coefficients in `F`. -/
def p2R_DFin (δ : Derivation k K K) (F : IntermediateField k K) (g : K) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → F), p ≠ 0 ∧ ∑ j, (p j : K) * (⇑δ)^[j] g = 0

/-- The subfield generated over `F` by `g` and all its derivatives (the "generated differential
field" of the proof of lem:closure, l.444-446). -/
def p2R_diffField (δ : Derivation k K K) (F : IntermediateField k K) (g : K) :
    IntermediateField F K :=
  IntermediateField.adjoin F (Set.range fun n : ℕ ↦ (⇑δ)^[n] g)

end Differential

/-! ## Fields of germs in the magnetic variable -/

/-- A field of germs in one variable over the field `E` of constants: a field `K ⊇ E` with an
`E`-linear derivation `d` and an element `x` with `d x = 1`. The paper's case is a field of
formal or analytic germs in `ξ`, with `E = E'`, `d = ∂_ξ`, `x = ξ`. The constants of `K` may be
larger than `E` ("constants of integration may be adjoined as constants", l.382-384). -/
structure p2R_GermField (E : Type u) [Field E] where
  /-- The germs. -/
  K : Type u
  /-- They form a field. -/
  [field : Field K]
  /-- The elements of `E` are constants. -/
  [algebra : Algebra E K]
  /-- The derivation `∂_ξ`. -/
  d : Derivation E K K
  /-- The coordinate `ξ`. -/
  x : K
  /-- `∂_ξ ξ = 1`. -/
  d_x : d x = 1

attribute [instance] p2R_GermField.field p2R_GermField.algebra

/-- The subfield `E(ξ)` of a field of germs. -/
def p2R_rat {E : Type u} [Field E] (𝒦 : p2R_GermField E) : IntermediateField E 𝒦.K :=
  IntermediateField.adjoin E {𝒦.x}

/-- **The class `DA_ξ(E(ξ))`** of App. I l.261-265: the germs differentially algebraic over
`E(ξ)`. -/
def p2R_DAx {E : Type u} [Field E] (𝒦 : p2R_GermField E) (g : 𝒦.K) : Prop :=
  p2R_DA 𝒦.d (p2R_rat 𝒦) g

/-- The germs D-finite in `ξ` over `E(ξ)`. -/
def p2R_DFinx {E : Type u} [Field E] (𝒦 : p2R_GermField E) (g : 𝒦.K) : Prop :=
  p2R_DFin 𝒦.d (p2R_rat 𝒦) g

/-! ## Angular integration -/

/-- **A convention for angular integrals over the `m`-torus** (App. I l.341-354). The
integrands form a domain `H` over the field `E` of constants; `v none` is the parameter `ξ`,
`v (some j)` is the angular variable `z_j = e^{iθ_j}`, invertible near the torus; `D none = ∂_ξ`
and `D (some j) = ∂_{z_j}` are the partial derivatives. `res` is the residue `Res_z`, the
coefficient of `(z_1 ⋯ z_m)⁻¹`, with values in the germs in `ξ`. The three properties of `res`
are those of both conventions of the paper: it is linear over `E[ξ]`, it commutes with the
differentiation with respect to `ξ`, and the residue of a `z_j`-derivative vanishes
(integration by parts). Concrete conventions are constructed in `P2RFormal.lean` (iterated
Laurent series) and `P2RAnalytic.lean` (functions holomorphic near the torus). -/
structure p2R_TorusInt {E : Type u} [Field E] (𝒦 : p2R_GermField E) (m : ℕ) where
  /-- The integrands. -/
  H : Type u
  /-- They form a commutative ring. -/
  [ring : CommRing H]
  /-- The ring of integrands has no zero divisors. -/
  [domain : IsDomain H]
  /-- The elements of `E` are constant integrands. -/
  [algebra : Algebra E H]
  /-- The coordinates: `ξ` (index `none`) and `z_1, …, z_m`. -/
  v : Option (Fin m) → H
  /-- The partial derivatives `∂_ξ`, `∂_{z_1}, …, ∂_{z_m}`. -/
  D : Option (Fin m) → Derivation E H H
  /-- `∂_i v_j = δ_{ij}`. -/
  D_v : ∀ i j, D i (v j) = if i = j then 1 else 0
  /-- The partial derivatives commute. -/
  D_comm : ∀ i j h, D i (D j h) = D j (D i h)
  /-- The angular variables are invertible. -/
  isUnit_z : ∀ j, IsUnit (v (some j))
  /-- The residue `Res_z`. -/
  res : H →ₗ[E] 𝒦.K
  /-- `Res_z (ξ h) = ξ Res_z h`. -/
  res_xi : ∀ h, res (v none * h) = 𝒦.x * res h
  /-- Differentiation with respect to the parameter. -/
  res_dxi : ∀ h, res (D none h) = 𝒦.d (res h)
  /-- Integration by parts: the residue of a `z_j`-derivative is zero. -/
  res_dz : ∀ j h, res (D (some j) h) = 0

attribute [instance] p2R_TorusInt.ring p2R_TorusInt.domain p2R_TorusInt.algebra

section Torus

variable {E : Type u} [Field E] {𝒦 : p2R_GermField E} {m : ℕ} (S : p2R_TorusInt 𝒦 m)

/-- **The normalized angular integral** `⟨Φ⟩_m = ∫_{𝕋^m} Φ ∏ dz_j/(2πi z_j)` (App. I l.344-347),
as the residue of `Φ/(z_1 ⋯ z_m)` (l.391-394). -/
def p2R_mean (Φ : S.H) : 𝒦.K :=
  S.res (Φ * ∏ j, Ring.inverse (S.v (some j)))

/-- The mixed derivative `∂_ξ^{a_ξ} ∂_{z_1}^{a_1} ⋯ ∂_{z_m}^{a_m}`. -/
def p2R_mixed (a : Option (Fin m) → ℕ) : Module.End E S.H :=
  (S.D none).toLinearMap ^ a none *
    ((List.finRange m).map fun j ↦ (S.D (some j)).toLinearMap ^ a (some j)).prod

/-- The subfield `E(ξ, z_1, …, z_m)` of the field of fractions of the ring of integrands. -/
def p2R_angRat : IntermediateField E (FractionRing S.H) :=
  IntermediateField.adjoin E (Set.range fun i ↦ algebraMap S.H (FractionRing S.H) (S.v i))

/-- **Joint D-finiteness** (eq:periods): the mixed partial derivatives of the integrand span a
finite-dimensional vector space over `E(ξ, z_1, …, z_m)`. -/
def p2R_JointDFin (Φ : S.H) : Prop :=
  FiniteDimensional (p2R_angRat S) (Submodule.span (p2R_angRat S)
    (Set.range fun a ↦ algebraMap S.H (FractionRing S.H) (p2R_mixed S a Φ)))

/-- The integrand `P` is algebraic over `E(ξ, z_1, …, z_m)`; rational functions are the case
of degree one. -/
def p2R_AlgFun (P : S.H) : Prop :=
  IsAlgebraic (p2R_angRat S) (algebraMap S.H (FractionRing S.H) P)

/-- `Λ` is a branch of `log P` among the integrands: `P ≠ 0` and `∂_v Λ = ∂_v P / P` for each
of the variables `v = ξ, z_1, …, z_m`. -/
def p2R_IsLog (Λ P : S.H) : Prop :=
  P ≠ 0 ∧ ∀ i, P * S.D i Λ = S.D i P

end Torus

section Classes

variable {E : Type u} [Field E] (𝒦 : p2R_GermField E)

/-- **The periods** of (eq:periods): the angular integrals of jointly D-finite integrands, over
tori of every dimension. -/
def p2R_periods : Set 𝒦.K :=
  {I | ∃ (m : ℕ) (S : p2R_TorusInt 𝒦 m) (Φ : S.H), p2R_JointDFin S Φ ∧ I = p2R_mean S Φ}

/-- **The classical class `𝒪`** (App. I l.356-362): the finite expressions
`A + Σ_ℓ c_ℓ ⟨log P_ℓ⟩_{m_ℓ}` with `A` D-finite in `ξ`, `c_ℓ ∈ E` and `P_ℓ` rational or algebraic
over `E(ξ, z)`; `Λ_ℓ` is the branch of `log P_ℓ`. -/
def p2R_classO : Set 𝒦.K :=
  {G | ∃ (A : 𝒦.K) (N : ℕ) (c : Fin N → E) (m : Fin N → ℕ) (S : ∀ l, p2R_TorusInt 𝒦 (m l))
      (P Λ : ∀ l, (S l).H),
    p2R_DFinx 𝒦 A ∧ (∀ l, p2R_AlgFun (S l) (P l) ∧ p2R_IsLog (S l) (Λ l) (P l)) ∧
      G = A + ∑ l, c l • p2R_mean (S l) (Λ l)}

/-- **The generalized class `𝒢_H`** (App. I l.374-376): finite sums and products of periods with
coefficients in `E(ξ)`, that is, the `E(ξ)`-algebra generated by the periods. -/
def p2R_classGH : Subalgebra (p2R_rat 𝒦) 𝒦.K :=
  Algebra.adjoin (p2R_rat 𝒦) (p2R_periods 𝒦)

/-- **Composition of germs** `a(s) ↦ a(b(ξ))` (App. I l.377-380, l.458-470). It is defined on a
subring `dom` of the germs `a` in the variable `s` which contains `s` and is stable under
`d/ds`; it is a homomorphism of `E`-algebras, and it satisfies the chain rule
`∂_ξ (a ∘ b) = (a' ∘ b) ∂_ξ b`, where `b` is the image of the coordinate `s`. (For germs at a
point where the inner germ is constant only the germs `a` without a pole can be composed, hence
the domain.) -/
structure p2R_Comp (𝒦₁ 𝒦₂ : p2R_GermField E) where
  /-- The germs that can be composed. -/
  dom : Subalgebra E 𝒦₁.K
  /-- The coordinate `s` can be composed. -/
  x_mem : 𝒦₁.x ∈ dom
  /-- The domain is stable under `d/ds`. -/
  d_mem : ∀ a ∈ dom, 𝒦₁.d a ∈ dom
  /-- The composition `a ↦ a ∘ b`. -/
  map : dom →ₐ[E] 𝒦₂.K
  /-- The chain rule. -/
  chain : ∀ a : dom, 𝒦₂.d (map a) = map ⟨𝒦₁.d a, d_mem a a.2⟩ * 𝒦₂.d (map ⟨𝒦₁.x, x_mem⟩)

/-- **The generalized class `𝒢_DA`** (App. I l.376-384): the smallest family of sets of germs,
one for each field of germs over `E`, that contains the periods and the elements of `E(ξ)` and
is closed under

* the arithmetic operations, including division by nonzero elements (`add`, `mul`, `inv`;
  differences and quotients follow because `-1 ∈ E(ξ)`),
* the adjunction of algebraic elements (`alg`: a root of a nonzero polynomial whose coefficients
  are in the class),
* differentiation (`deriv`) and antidifferentiation (`prim`, every antiderivative, so that the
  constants of integration are included),
* composition of germs, whenever it is defined (`comp`; inner and outer germ are in the class of
  their variable). -/
inductive p2R_GDA : (𝒦 : p2R_GermField E) → 𝒦.K → Prop
  /-- The periods of (eq:periods). -/
  | period {𝒦 : p2R_GermField E} {I : 𝒦.K} (h : I ∈ p2R_periods 𝒦) : p2R_GDA 𝒦 I
  /-- The elements of `E(ξ)`. -/
  | rat {𝒦 : p2R_GermField E} {r : 𝒦.K} (h : r ∈ p2R_rat 𝒦) : p2R_GDA 𝒦 r
  /-- Sums. -/
  | add {𝒦 : p2R_GermField E} {f g : 𝒦.K} (hf : p2R_GDA 𝒦 f) (hg : p2R_GDA 𝒦 g) :
      p2R_GDA 𝒦 (f + g)
  /-- Products. -/
  | mul {𝒦 : p2R_GermField E} {f g : 𝒦.K} (hf : p2R_GDA 𝒦 f) (hg : p2R_GDA 𝒦 g) :
      p2R_GDA 𝒦 (f * g)
  /-- Inverses of nonzero elements. -/
  | inv {𝒦 : p2R_GermField E} {f : 𝒦.K} (h0 : f ≠ 0) (hf : p2R_GDA 𝒦 f) : p2R_GDA 𝒦 f⁻¹
  /-- Elements algebraic over elements of the class. -/
  | alg {𝒦 : p2R_GermField E} {f : 𝒦.K} (p : Polynomial 𝒦.K) (h0 : p ≠ 0)
      (hp : ∀ n, p2R_GDA 𝒦 (p.coeff n)) (hf : p.eval f = 0) : p2R_GDA 𝒦 f
  /-- Derivatives. -/
  | deriv {𝒦 : p2R_GermField E} {f : 𝒦.K} (hf : p2R_GDA 𝒦 f) : p2R_GDA 𝒦 (𝒦.d f)
  /-- Antiderivatives. -/
  | prim {𝒦 : p2R_GermField E} {f : 𝒦.K} (hf : p2R_GDA 𝒦 (𝒦.d f)) : p2R_GDA 𝒦 f
  /-- Compositions. -/
  | comp {𝒦₁ 𝒦₂ : p2R_GermField E} (φ : p2R_Comp 𝒦₁ 𝒦₂) (a : φ.dom)
      (ha : p2R_GDA 𝒦₁ (a : 𝒦₁.K)) (hb : p2R_GDA 𝒦₂ (φ.map ⟨𝒦₁.x, φ.x_mem⟩)) :
      p2R_GDA 𝒦₂ (φ.map a)

/-- **An expansion**: an embedding of the formal power series `E⟦ξ⟧` in a field of germs that
fixes the constants, sends `ξ` to `ξ` and commutes with `∂_ξ`. The inclusion
`E⟦ξ⟧ ⊆ E((ξ))` is the main example; composed with a differential embedding of `E((ξ))` in a
larger field (Puiseux series, `log ξ`, …) it gives the others. -/
structure p2R_Expansion where
  /-- The ring homomorphism `E⟦ξ⟧ → K`. -/
  map : E⟦X⟧ →ₐ[E] 𝒦.K
  /-- `ξ ↦ ξ`. -/
  map_X : map PowerSeries.X = 𝒦.x
  /-- The expansion commutes with the derivations. -/
  map_d : ∀ G, map (PowerSeries.derivative G) = 𝒦.d (map G)

end Classes

end

end Ising3D
