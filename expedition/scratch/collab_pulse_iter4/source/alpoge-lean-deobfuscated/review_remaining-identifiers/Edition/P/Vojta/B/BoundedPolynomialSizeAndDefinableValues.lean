/- Reading edition
Develops size bounds for integer polynomials under negation, sums, powers, renaming and
determinants, and uses them to define complex valued definable families from polynomial
graphs.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
noncomputable section
namespace ArithmeticCore.Vojta.DefinableAlgebraOps
open ArithmeticCore.Vojta MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem polynomial_size_le_of_bounded {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.Vojta.Bounded2 g p) : polynomialSize3 p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem bounded_size_self (p : MvPolynomial σ ℤ) : V.Vojta.Bounded2 (polynomialSize3 p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem shiftChain_size_of_bounded {P : Type} [HasSize P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : ShiftChainCondition g)
    (h : ∀ π, V.Vojta.Bounded2 (g π) (p π)) : ShiftChainCondition fun π => polynomialSize3 (p π) :=
  (hg.add ((ShiftChainCondition.const 2).pow hg)).of_le2 fun π => polynomial_size_le_of_bounded (h π)

variable (hPolyBound22 : V.Vojta.PolynomialBoundProperties)
include hPolyBound22

theorem bounded_mono233 {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.Vojta.Bounded2 g P) : V.Vojta.Bounded2 g' P :=
  (hPolyBound22 σ σ g g' P P).1 le h
theorem bounded_X7 (i : σ) : V.Vojta.Bounded2 1 (X i : MvPolynomial σ ℤ) := (hPolyBound22 σ σ 0 0 0 0).2.2.1 i
theorem bounded_C_of_nat_abs_le7 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.Vojta.Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (hPolyBound22 σ σ g g 0 0).2.2.2.1 m h
theorem bounded_neg8 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.Vojta.Bounded2 g P) : V.Vojta.Bounded2 g (-P) :=
  (hPolyBound22 σ σ g g P P).2.2.2.2.1 h
theorem bounded_add9 {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.Vojta.Bounded2 g P) (h' : V.Vojta.Bounded2 g Q) :
    V.Vojta.Bounded2 (g + 1) (P + Q) := (hPolyBound22 σ σ g g P Q).2.2.2.2.2.1 h h'
theorem bounded_pow7 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.Vojta.Bounded2 g P) (k : ℕ) : V.Vojta.Bounded2 (k * g) (P ^ k) :=
  (hPolyBound22 σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem bounded_rename59 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.Vojta.Bounded2 g P) (f : σ → τ) :
    V.Vojta.Bounded2 g (rename f P) := (hPolyBound22 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem bounded_finset_sum9 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.Vojta.Bounded2 g (f i)) :
    V.Vojta.Bounded2 (g + s.card) (∑ i ∈ s, f i) := ((hPolyBound22 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem bounded_finset_prod2 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.Vojta.Bounded2 g (f i)) :
    V.Vojta.Bounded2 (s.card * g) (∏ i ∈ s, f i) := ((hPolyBound22 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem bounded_det7 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.Vojta.Bounded2 g (M i j)) : V.Vojta.Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (hPolyBound22 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem boundedDiophantine_mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : IsBoundedDiophantine b R) (le : b ≤ b') : IsBoundedDiophantine b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : GaussianRayAgreement}

theorem definableFamily_unit {φ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) : IsDefinableFamily Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.sigmaProj Γ _)

theorem definableFamily_sum_elim {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : IsDefinableFamily Γ W a) (h' : IsDefinableFamily Γ W' a') :
    IsDefinableFamily Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.exists_uniform_sigma_size_bound
  obtain ⟨B', hB', hle'⟩ := hc'.exists_uniform_sigma_size_bound
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (ShiftChainCondition.sigma2 ShiftChainCondition.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, boundedDiophantine_mono d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, boundedDiophantine_mono d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (hPolyBound22 : V.Vojta.PolynomialBoundProperties) (D : DefinableLogic)

include D in
theorem definableValue_var : IsDefinableValue (Γ.adjoinCoordinates fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).pullback4 (Hom.identity4 _) fun _ => ()

include D in
theorem definable_eq_values {φ ψ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ) : UniformlyDefinable Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (definableFamily_unit h)

include D in
theorem definableValue_of_graph {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), IsDefinableValue Γ' a →
    UniformlyDefinable Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : IsDefinableValue Γ φ :=
  h _ (Hom.adjoinProj Γ fun _ => Unit) (fun _ x => x.2 ()) (definableValue_var D)

include hPolyBound22 D in
theorem definableValue_aeval {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : ShiftChainCondition fun π => polynomialSize3 (p π)) (ha : IsDefinableFamily Γ W a) : IsDefinableValue Γ fun π x => aeval (a π x) (p π) := by
  have hq : ShiftChainCondition fun π => polynomialSize3 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    shiftChain_size_of_bounded (g := fun π => max 1 (polynomialSize3 (p π)) + 1) (((ShiftChainCondition.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact bounded_add9 hPolyBound22 (bounded_mono233 hPolyBound22 (le_max_left _ _) (bounded_X7 hPolyBound22 _))
        (bounded_neg8 hPolyBound22 (bounded_rename59 hPolyBound22 (bounded_mono233 hPolyBound22 (le_max_right _ _) (bounded_size_self _)) _))
  have hz : UniformlyDefinable ((Γ.adjoinCoordinates fun _ => Unit).adjoinCoordinates fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : IsDefinableFamily (Γ.adjoinCoordinates fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    definableFamily_sum_elim (D.var fun _ => Unit) (ha.pull (Hom.adjoinProj Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.adjoinCoordinates fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include hPolyBound22 D in
theorem definableValue_intCast_aux {m : Γ.P → ℤ} (hm : ShiftChainCondition m) : IsDefinableValue Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (shiftChain_size_of_bounded (g := fun π => max 1 (m π).natAbs + 1) (((ShiftChainCondition.const 1).max hm.nat_abs).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact bounded_add9 hPolyBound22 (bounded_mono233 hPolyBound22 (le_max_left _ _) (bounded_X7 hPolyBound22 _))
        (bounded_neg8 hPolyBound22 (bounded_C_of_nat_abs_le7 hPolyBound22 _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end ArithmeticCore.Vojta.DefinableAlgebraOps
