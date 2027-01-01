import Ising.PaperII.DifferentialAlgebra.Layers.Field
import Ising.PaperII.MagneticField.Response.MovingPoleIdentities

set_option autoImplicit false

/-!
# Paper II, Appendix I: closure properties of differentially algebraic series over any field

The proofs of cor:DTkernels and cor:KDT use that differential algebraicity over `E(X)` is
preserved by subtraction, by multiplication and division by rational functions, by
differentiation and by composition with a rational substitution ("closure under subtraction
(lemma lem:closure)", "this triangular transformation is invertible", App. I l.188-199 and
l.526-527). The library has these closure properties for `ℂ⟦X⟧` over `ℂ(X)`
(`MovPCTame.lean`, `MovPCClosure.lean`). The constants of Appendix I are `ℂ((y))` and
arbitrary extensions of `ℚ(y)`, so this file redoes the argument over an arbitrary field `E` of
characteristic zero; the algebraic tools (`MovPBTools.lean`, `MovPCTools.lean`) are already
stated for any field.

* `p2Q_tame S`: the subalgebra `S ⊆ E⟦X⟧` is finitely generated over `E` and the derivative
  of every element of `S` is algebraic over `S`.
* `p2Q_DAlg_iff_tame`: `G` is differentially algebraic if and only if it is algebraic over
  such a subalgebra containing `X` (finite transcendence degree of the generated differential
  field; proof of lem:closure, l.444-452).
* `p2Q_da E`: the differentially algebraic series form a subalgebra of `E⟦X⟧`
  (`p2Q_DAlg_add`, `p2Q_DAlg_mul`, `p2Q_DAlg_sub`, …), containing the polynomials and all
  series algebraic over `E[X]` (`p2Q_DAlg_polynomial`, `p2Q_DAlg_of_isAlgebraic`).
* `p2Q_DAlg_derivative_iff`: `G'` is differentially algebraic if and only if `G` is.
* `p2Q_DAlg_of_mul`, `p2Q_DAlg_X_mul_iff`: division.
* `p2Q_DAlg_subst`: composition `G ∘ φ` with a differentially algebraic `φ ≠ 0` without
  constant term (lem:closure, l.458-469).
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

variable {E : Type*} [Field E]

/-! ## Finitely generated classes almost stable under differentiation -/

/-- A subalgebra `S ⊆ E⟦X⟧` is *tame* when it is finitely generated over `E` and the
derivative of every element of `S` is algebraic over `S`. -/
def p2Q_tame (S : Subalgebra E E⟦X⟧) : Prop :=
  S.FG ∧ ∀ s ∈ S, IsAlgebraic S (d⁄dX s)

/-- The join of two tame subalgebras is tame. -/
theorem p2Q_tame_sup {S T : Subalgebra E E⟦X⟧} (hS : p2Q_tame S) (hT : p2Q_tame T) :
    p2Q_tame (S ⊔ T) :=
  ⟨hS.1.sup hT.1, movPC_isAlgebraic_derivation_sup (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) S T
    (fun s hs ↦ movPC_isAlgebraic_mono le_sup_left (hS.2 s hs))
    (fun s hs ↦ movPC_isAlgebraic_mono le_sup_right (hT.2 s hs))⟩

/-- The polynomial algebra `E[X]` is tame. -/
theorem p2Q_tame_adjoin_X : p2Q_tame (Algebra.adjoin E ({X} : Set E⟦X⟧)) := by
  refine ⟨Subalgebra.fg_def.mpr ⟨{X}, Set.finite_singleton _, rfl⟩,
    movPC_isAlgebraic_derivation_adjoin (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) _ _
      Algebra.subset_adjoin fun t ht ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp ht, PowerSeries.derivative_X]
  exact isAlgebraic_one

/-- All derivatives of a series algebraic over a tame subalgebra are algebraic over it. -/
theorem p2Q_tame_iterDeriv [CharZero E] {S : Subalgebra E E⟦X⟧} (hS : p2Q_tame S) {G : E⟦X⟧}
    (hG : IsAlgebraic S G) (k : ℕ) : IsAlgebraic S (spread_iterDeriv k G) := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [spread_iterDeriv_succ]
    exact movPB_isAlgebraic_derivation S (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) hS.2 ih

/-- **An autonomous relation is an algebraic differential equation.** A nonzero polynomial
relation with constant coefficients among `G, G', …, G^{(n-1)}` makes `G` differentially
algebraic. -/
theorem p2Q_DAlg_of_relation (G : E⟦X⟧) (n : ℕ) (Q : MvPolynomial (Fin n) E) (hQ : Q ≠ 0)
    (h : MvPolynomial.aeval (fun i : Fin n ↦ spread_iterDeriv i G) Q = 0) : p2Q_DAlg G := by
  refine ⟨MvPolynomial.map (algebraMap E E[X]) (MvPolynomial.rename Fin.val Q), ?_, ?_⟩
  · intro h0
    have h1 : MvPolynomial.rename (Fin.val : Fin n → ℕ) Q = 0 :=
      MvPolynomial.map_injective _ (algebraMap E E[X]).injective (by rw [h0, map_zero])
    exact hQ (MvPolynomial.rename_injective _ Fin.val_injective (by rw [h1, map_zero]))
  · rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename]
    exact h

/-- **A series algebraic over a tame subalgebra is differentially algebraic.** With `N`
generators, the `N + 1` series `G, …, G^{(N)}` are algebraically dependent over `E`. -/
theorem p2Q_DAlg_of_tame [CharZero E] {S : Subalgebra E E⟦X⟧} (hS : p2Q_tame S) {G : E⟦X⟧}
    (hG : IsAlgebraic S G) : p2Q_DAlg G := by
  obtain ⟨N, hN⟩ := movPC_fg_dependent S hS.1
  obtain ⟨Q, hQ0, hQ⟩ := movPC_exists_relation
    (hN (fun i : Fin (N + 1) ↦ spread_iterDeriv i G) fun i ↦ p2Q_tame_iterDeriv hS hG i)
  exact p2Q_DAlg_of_relation G (N + 1) Q hQ0 hQ

/-! ## The converse -/

/-- A subalgebra containing `X` contains the image of every polynomial. -/
theorem p2Q_algebraMap_mem (S : Subalgebra E E⟦X⟧) (hX : (X : E⟦X⟧) ∈ S) (p : E[X]) :
    algebraMap E[X] E⟦X⟧ p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply E E[X] E⟦X⟧]
    exact S.algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | monomial n a ih =>
    have hXa : algebraMap E[X] E⟦X⟧ Polynomial.X = X := by
      rw [spread_algebraMap_coe, Polynomial.coe_X]
    rw [pow_succ, ← mul_assoc, map_mul, hXa]
    exact S.mul_mem ih hX

/-- An element algebraic over `E[X][T]` is algebraic over the `E`-algebra `E[X, T]`. -/
theorem p2Q_isAlgebraic_adjoin_insert_X (T : Set E⟦X⟧) {x : E⟦X⟧}
    (h : IsAlgebraic (Algebra.adjoin E[X] T) x) :
    IsAlgebraic (Algebra.adjoin E (insert (X : E⟦X⟧) T)) x := by
  have hX : (X : E⟦X⟧) ∈ Algebra.adjoin E (insert (X : E⟦X⟧) T) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hle : ∀ y ∈ Algebra.adjoin E[X] T, y ∈ Algebra.adjoin E (insert (X : E⟦X⟧) T) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)
    | algebraMap p => exact p2Q_algebraMap_mem _ hX p
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | mul y z _ _ hy hz => exact Subalgebra.mul_mem _ hy hz
  let φ : Algebra.adjoin E[X] T →+* Algebra.adjoin E (insert (X : E⟦X⟧) T) :=
    (Algebra.adjoin E[X] T).val.toRingHom.codRestrict
      (Algebra.adjoin E (insert (X : E⟦X⟧) T)) (fun y ↦ hle y y.2)
  refine movPC_isAlgebraic_map φ (RingHom.id E⟦X⟧) ?_ (fun _ ↦ rfl) h
  intro a b hab
  have h1 : ((φ a : Algebra.adjoin E (insert (X : E⟦X⟧) T)) : E⟦X⟧) = φ b :=
    congrArg Subtype.val hab
  exact Subtype.ext h1

/-- **A differentially algebraic series is algebraic over a tame subalgebra.** Let `m` be
least such that `G, G', …, G^{(m)}` are algebraically dependent over `E[X]`. Then
`S = E[X, G, …, G^{(m-1)}]` is tame, contains `X`, and `G` is algebraic over it. -/
theorem p2Q_exists_tame {G : E⟦X⟧} (h : p2Q_DAlg G) :
    ∃ S : Subalgebra E E⟦X⟧, p2Q_tame S ∧ (X : E⟦X⟧) ∈ S ∧ IsAlgebraic S G := by
  classical
  obtain ⟨P, hP0, hP⟩ := h
  have hex : ∃ n : ℕ, ¬ AlgebraicIndependent E[X] (fun i : Fin n ↦ spread_iterDeriv i G) := by
    refine ⟨P.vars.sup id + 1, fun hind ↦ hP0 ?_⟩
    have h1 : AlgebraicIndependent E[X]
        ((fun k ↦ spread_iterDeriv k G) ∘ ((↑) : Set.Iio (P.vars.sup id + 1) → ℕ)) :=
      hind.comp (fun k : Set.Iio (P.vars.sup id + 1) ↦ (⟨k.1, k.2⟩ : Fin _))
        (fun a b hab ↦ Subtype.ext (congrArg Fin.val hab))
    refine algebraicIndependent_comp_subtype.mp h1 P ?_ hP
    rw [MvPolynomial.mem_supported]
    intro k hk
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hn := Nat.find_spec hex
  have hmin := fun k ↦ Nat.find_min' (m := k) hex
  generalize Nat.find hex = n at hn hmin
  rcases n with _ | m
  · refine absurd (algebraicIndependent_empty_type_iff.mpr fun p q hpq ↦ ?_) hn
    rw [spread_algebraMap_coe, spread_algebraMap_coe] at hpq
    exact Polynomial.coe_injective E hpq
  have hm : AlgebraicIndependent E[X] (fun i : Fin m ↦ spread_iterDeriv i G) := by
    by_contra hc
    have := hmin m hc
    omega
  have hsnoc : (fun i : Fin (m + 1) ↦ spread_iterDeriv i G) =
      Fin.snoc (fun i : Fin m ↦ spread_iterDeriv i G) (spread_iterDeriv m G) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  rw [hsnoc, artIndep_snoc_iff] at hn
  have halg0 : IsAlgebraic
      (Algebra.adjoin E[X] (Set.range fun i : Fin m ↦ spread_iterDeriv i G))
      (spread_iterDeriv m G) := by
    by_contra hc
    exact hn ⟨hm, hc⟩
  set T : Set E⟦X⟧ := Set.range fun i : Fin m ↦ spread_iterDeriv i G with hT
  set S : Subalgebra E E⟦X⟧ := Algebra.adjoin E (insert (X : E⟦X⟧) T) with hS
  have halg : IsAlgebraic S (spread_iterDeriv m G) := p2Q_isAlgebraic_adjoin_insert_X T halg0
  have hjet : ∀ k, k ≤ m → IsAlgebraic S (spread_iterDeriv k G) := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact isAlgebraic_algebraMap (⟨spread_iterDeriv k G,
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨⟨k, hlt⟩, rfl⟩)⟩ : S)
    · exact halg
  refine ⟨S, ⟨Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).insert _, rfl⟩,
    movPC_isAlgebraic_derivation_adjoin (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) S _
      Algebra.subset_adjoin fun t ht ↦ ?_⟩,
    Algebra.subset_adjoin (Set.mem_insert _ _), hjet 0 (Nat.zero_le m)⟩
  rcases ht with rfl | ⟨i, rfl⟩
  · rw [PowerSeries.derivative_X]
    exact isAlgebraic_one
  · change IsAlgebraic S (d⁄dX (spread_iterDeriv i G))
    rw [← spread_iterDeriv_succ]
    exact hjet _ i.2

/-- **Characterisation of differential algebraicity** (proof of lem:closure, l.444-452). A
series `G ∈ E⟦X⟧` is differentially algebraic over `E(X)` if and only if it is algebraic over
a finitely generated subalgebra `S ∋ X` of `E⟦X⟧` whose elements have derivatives algebraic
over `S`. -/
theorem p2Q_DAlg_iff_tame [CharZero E] (G : E⟦X⟧) :
    p2Q_DAlg G ↔ ∃ S : Subalgebra E E⟦X⟧, p2Q_tame S ∧ (X : E⟦X⟧) ∈ S ∧ IsAlgebraic S G :=
  ⟨p2Q_exists_tame, fun ⟨_, hS, _, hG⟩ ↦ p2Q_DAlg_of_tame hS hG⟩

/-- Two differentially algebraic series are algebraic over one tame subalgebra containing
`X`. -/
theorem p2Q_exists_tame_pair {G H : E⟦X⟧} (hG : p2Q_DAlg G) (hH : p2Q_DAlg H) :
    ∃ S : Subalgebra E E⟦X⟧, p2Q_tame S ∧ (X : E⟦X⟧) ∈ S ∧ IsAlgebraic S G ∧
      IsAlgebraic S H := by
  obtain ⟨S, hS, hXS, hGS⟩ := p2Q_exists_tame hG
  obtain ⟨T, hT, -, hHT⟩ := p2Q_exists_tame hH
  exact ⟨S ⊔ T, p2Q_tame_sup hS hT, (le_sup_left : S ≤ S ⊔ T) hXS,
    movPC_isAlgebraic_mono le_sup_left hGS, movPC_isAlgebraic_mono le_sup_right hHT⟩

/-! ## Ring operations -/

variable [CharZero E]

/-- The sum of two differentially algebraic series is differentially algebraic. -/
theorem p2Q_DAlg_add {G H : E⟦X⟧} (hG : p2Q_DAlg G) (hH : p2Q_DAlg H) : p2Q_DAlg (G + H) := by
  obtain ⟨S, hS, -, hGS, hHS⟩ := p2Q_exists_tame_pair hG hH
  exact p2Q_DAlg_of_tame hS (hGS.add hHS)

/-- The product of two differentially algebraic series is differentially algebraic. -/
theorem p2Q_DAlg_mul {G H : E⟦X⟧} (hG : p2Q_DAlg G) (hH : p2Q_DAlg H) : p2Q_DAlg (G * H) := by
  obtain ⟨S, hS, -, hGS, hHS⟩ := p2Q_exists_tame_pair hG hH
  exact p2Q_DAlg_of_tame hS (hGS.mul hHS)

/-- Every element of `E[X]`, viewed in `E⟦X⟧`, is differentially algebraic. -/
theorem p2Q_DAlg_of_mem_adjoin_X {G : E⟦X⟧}
    (hG : G ∈ Algebra.adjoin E ({X} : Set E⟦X⟧)) : p2Q_DAlg G :=
  p2Q_DAlg_of_tame p2Q_tame_adjoin_X
    (isAlgebraic_algebraMap (⟨G, hG⟩ : Algebra.adjoin E ({X} : Set E⟦X⟧)))

/-- Constants are differentially algebraic. -/
theorem p2Q_DAlg_algebraMap (c : E) : p2Q_DAlg (algebraMap E E⟦X⟧ c) :=
  p2Q_DAlg_of_mem_adjoin_X (Subalgebra.algebraMap_mem _ c)

/-- Constants are differentially algebraic. -/
theorem p2Q_DAlg_C (c : E) : p2Q_DAlg (C c : E⟦X⟧) :=
  p2Q_DAlg_algebraMap c

/-- The variable `X` is differentially algebraic. -/
theorem p2Q_DAlg_X : p2Q_DAlg (X : E⟦X⟧) :=
  p2Q_DAlg_of_mem_adjoin_X (Algebra.subset_adjoin rfl)

variable (E) in
/-- **The differentially algebraic power series form a subalgebra** of `E⟦X⟧` (closure under
sums, products and constants; lem:closure). -/
def p2Q_da : Subalgebra E E⟦X⟧ where
  carrier := {G | p2Q_DAlg G}
  mul_mem' := p2Q_DAlg_mul
  add_mem' := p2Q_DAlg_add
  algebraMap_mem' := p2Q_DAlg_algebraMap

/-- Membership in `p2Q_da E` is `p2Q_DAlg`. -/
theorem p2Q_mem_da (G : E⟦X⟧) : G ∈ p2Q_da E ↔ p2Q_DAlg G :=
  Iff.rfl

/-- The zero series is differentially algebraic. -/
theorem p2Q_DAlg_zero : p2Q_DAlg (0 : E⟦X⟧) :=
  (p2Q_da E).zero_mem

/-- The series `1` is differentially algebraic. -/
theorem p2Q_DAlg_one : p2Q_DAlg (1 : E⟦X⟧) :=
  (p2Q_da E).one_mem

/-- The negative of a differentially algebraic series is differentially algebraic. -/
theorem p2Q_DAlg_neg {G : E⟦X⟧} (hG : p2Q_DAlg G) : p2Q_DAlg (-G) :=
  (p2Q_da E).neg_mem hG

/-- **Closure under subtraction** (used in the proof of cor:DTkernels, l.193-195). -/
theorem p2Q_DAlg_sub {G H : E⟦X⟧} (hG : p2Q_DAlg G) (hH : p2Q_DAlg H) : p2Q_DAlg (G - H) :=
  (p2Q_da E).sub_mem hG hH

/-- Powers of a differentially algebraic series are differentially algebraic. -/
theorem p2Q_DAlg_pow {G : E⟦X⟧} (hG : p2Q_DAlg G) (n : ℕ) : p2Q_DAlg (G ^ n) :=
  (p2Q_da E).pow_mem hG n

/-- Polynomials are differentially algebraic. -/
theorem p2Q_DAlg_polynomial (p : E[X]) : p2Q_DAlg (p : E⟦X⟧) := by
  rw [← spread_algebraMap_coe]
  exact p2Q_algebraMap_mem (p2Q_da E) p2Q_DAlg_X p

/-- **Algebraic series are differentially algebraic**: a series algebraic over `E[X]` is
algebraic over the tame subalgebra `E[X]` of `E⟦X⟧`. -/
theorem p2Q_DAlg_of_isAlgebraic {G : E⟦X⟧} (hG : IsAlgebraic E[X] G) : p2Q_DAlg G := by
  have hX : (X : E⟦X⟧) ∈ Algebra.adjoin E ({X} : Set E⟦X⟧) := Algebra.subset_adjoin rfl
  let φ : E[X] →+* Algebra.adjoin E ({X} : Set E⟦X⟧) :=
    (algebraMap E[X] E⟦X⟧).codRestrict (Algebra.adjoin E ({X} : Set E⟦X⟧))
      (p2Q_algebraMap_mem _ hX)
  refine p2Q_DAlg_of_tame p2Q_tame_adjoin_X
    (movPC_isAlgebraic_map φ (RingHom.id E⟦X⟧) (fun p q hpq ↦ ?_) (fun _ ↦ rfl) hG)
  have h1 : algebraMap E[X] E⟦X⟧ p = algebraMap E[X] E⟦X⟧ q := congrArg Subtype.val hpq
  rw [spread_algebraMap_coe, spread_algebraMap_coe] at h1
  exact Polynomial.coe_injective E h1

/-! ## Derivatives and primitives -/

/-- **The derivative** of a differentially algebraic series is differentially algebraic. -/
theorem p2Q_DAlg_derivative {G : E⟦X⟧} (hG : p2Q_DAlg G) : p2Q_DAlg (d⁄dX G) := by
  obtain ⟨S, hS, -, hGS⟩ := p2Q_exists_tame hG
  exact p2Q_DAlg_of_tame hS
    (movPB_isAlgebraic_derivation S (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) hS.2 hGS)

omit [CharZero E] in
/-- **A formal primitive** of a differentially algebraic series is differentially algebraic:
an equation for `G'` is an equation for `G` with the derivative orders shifted by one
(proof of cor:DTkernels, l.198-199). No hypothesis on the characteristic or the ring. -/
theorem p2Q_DAlg_primitive {R : Type*} [CommRing R] {G : R⟦X⟧}
    (hG : p2Q_DAlg (d⁄dX G)) : p2Q_DAlg G := by
  obtain ⟨P, hP0, hP⟩ := hG
  refine ⟨MvPolynomial.rename Nat.succ P, fun h0 ↦ hP0
    (MvPolynomial.rename_injective _ Nat.succ_injective (by rw [h0, map_zero])), ?_⟩
  rw [MvPolynomial.aeval_rename]
  have hjet : (fun k ↦ spread_iterDeriv k G) ∘ Nat.succ =
      fun k ↦ spread_iterDeriv k (d⁄dX G) :=
    funext fun k ↦ (p2Q_iterDeriv_derivative k G).symm
  rw [hjet]
  exact hP

/-- A series is differentially algebraic if and only if its derivative is. -/
theorem p2Q_DAlg_derivative_iff (G : E⟦X⟧) : p2Q_DAlg (d⁄dX G) ↔ p2Q_DAlg G :=
  ⟨p2Q_DAlg_primitive, p2Q_DAlg_derivative⟩

/-! ## Division -/

/-- **Division.** If `D ≠ 0` and `D`, `D · G` are differentially algebraic, then so is `G`. -/
theorem p2Q_DAlg_of_mul {D G : E⟦X⟧} (hD0 : D ≠ 0) (hD : p2Q_DAlg D)
    (hDG : p2Q_DAlg (D * G)) : p2Q_DAlg G := by
  obtain ⟨S, hS, -, hDS, hDGS⟩ := p2Q_exists_tame_pair hD hDG
  exact p2Q_DAlg_of_tame hS (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hD0) hDS hDGS)

/-- `X · G` is differentially algebraic if and only if `G` is. -/
theorem p2Q_DAlg_X_mul_iff (G : E⟦X⟧) : p2Q_DAlg (X * G) ↔ p2Q_DAlg G :=
  ⟨p2Q_DAlg_of_mul X_ne_zero p2Q_DAlg_X, p2Q_DAlg_mul p2Q_DAlg_X⟩

/-- Multiplication by a nonzero polynomial does not change differential algebraicity. -/
theorem p2Q_DAlg_polynomial_mul_iff {p : E[X]} (hp : p ≠ 0) (G : E⟦X⟧) :
    p2Q_DAlg ((p : E⟦X⟧) * G) ↔ p2Q_DAlg G :=
  ⟨p2Q_DAlg_of_mul (fun h ↦ hp (Polynomial.coe_injective E (by rw [h, Polynomial.coe_zero])))
    (p2Q_DAlg_polynomial p), p2Q_DAlg_mul (p2Q_DAlg_polynomial p)⟩

/-! ## Composition -/

omit [CharZero E] in
/-- Substitution of a nonzero series without constant term is injective. -/
theorem p2Q_subst_eq_zero (φ : E⟦X⟧) (hφ0 : constantCoeff φ = 0) (hφ : φ ≠ 0)
    (f : E⟦X⟧) (h : (f.subst φ : E⟦X⟧) = 0) : f = 0 := by
  by_contra hf
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have hfac := PowerSeries.X_pow_order_mul_divXPowOrder (f := f)
  have hg : PowerSeries.constantCoeff (PowerSeries.divXPowOrder f) ≠ 0 := by
    rw [Ne, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]
    exact hf
  rw [← hfac, ← PowerSeries.coe_substAlgHom hs, map_mul, map_pow, PowerSeries.substAlgHom_X]
    at h
  rcases mul_eq_zero.1 h with h1 | h1
  · exact pow_ne_zero _ hφ h1
  · apply hg
    have hc := congrArg (PowerSeries.coeff 0) h1
    rw [PowerSeries.coe_substAlgHom, exAA_coeff_subst _ _ hφ0 0 0 le_rfl, map_zero,
      zero_add, Finset.sum_range_one, pow_zero, PowerSeries.coeff_zero_one, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    exact hc

/-- **Composition** (lem:closure, l.458-469; the chain rule makes the image of a tame
subalgebra under `G ↦ G ∘ φ`, joined with a tame subalgebra for `φ`, tame). If `G` and
`φ ≠ 0` are differentially algebraic and `φ` has no constant term, then `G ∘ φ` is
differentially algebraic. -/
theorem p2Q_DAlg_subst {G φ : E⟦X⟧} (hφ0 : constantCoeff φ = 0) (hφ : φ ≠ 0)
    (hφd : p2Q_DAlg φ) (hG : p2Q_DAlg G) : p2Q_DAlg (G.subst φ : E⟦X⟧) := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  set Φ : E⟦X⟧ →ₐ[E] E⟦X⟧ := PowerSeries.substAlgHom hsub with hΦ
  have hΦa : ∀ f : E⟦X⟧, Φ f = f.subst φ := fun f ↦ by
    rw [hΦ, PowerSeries.coe_substAlgHom]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    rw [hΦa] at hf
    exact p2Q_subst_eq_zero φ hφ0 hφ f hf
  obtain ⟨S, hS, -, hGS⟩ := p2Q_exists_tame hG
  obtain ⟨T, hT, -, hφT⟩ := p2Q_exists_tame hφd
  have hφ' : IsAlgebraic T (d⁄dX φ) :=
    movPB_isAlgebraic_derivation T (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) hT.2 hφT
  have htame : p2Q_tame (S.map Φ ⊔ T) := by
    refine ⟨(hS.1.map Φ).sup hT.1,
      movPC_isAlgebraic_derivation_sup (d⁄dX : Derivation E E⟦X⟧ E⟦X⟧) _ _ ?_
        (fun s hs ↦ movPC_isAlgebraic_mono le_sup_right (hT.2 s hs))⟩
    rintro _ ⟨s, hs, rfl⟩
    change IsAlgebraic _ (d⁄dX (Φ s))
    rw [hΦa, PowerSeries.derivative_subst hsub, ← hΦa]
    exact (movPC_isAlgebraic_mono le_sup_left
      (movPC_isAlgebraic_map_subalgebra Φ hinj S (hS.2 s hs))).mul
      (movPC_isAlgebraic_mono le_sup_right hφ')
  rw [← hΦa]
  exact p2Q_DAlg_of_tame htame
    (movPC_isAlgebraic_mono le_sup_left (movPC_isAlgebraic_map_subalgebra Φ hinj S hGS))

end

end Ising3D
