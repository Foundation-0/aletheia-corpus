/- Reading edition
Combines formulas for bounded rational expressions, implicit derivatives, determinants,
and diagonal restrictions to express the existence of bounded Jacobian certificates.
-/

import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces2.Vojta
open Complexes.FirstOrder3 Complexes.IndexedDefinability DefinabilityApi
namespace JacobianCertificateFormulas

def IsJacobianCertificate {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  GridBoundary E τ ∧ f ≠ 0 ∧ HasBoundedRationalExpression b y f ∧ (∀ a, τ a ≠ 0 ∧ HasBoundedRationalExpression b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ base_scale_input (u j) (v j) ≠ 0 ∧ HasBoundedRationalExpression b y (ξ j) ∧ ∀ i, HasBoundedRationalExpression b y (u j i) ∧ HasBoundedImplicitDerivative b τ (u j i) fun a => v j a i) ∧
  RestrictsWithDiagonal b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => base_scale_input (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  RestrictsWithDiagonal b y (fun j => scaledAndReciprocalFamily ((base_scale_input (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure AdmissibleData2 (Γ : EncodedContext) {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : IsPrimrecBoundedIndex Γ ι
  E : bigN Γ E
  b : bigN Γ b
  m : bigN Γ m
  c : bigN Γ c
  p : bigN Γ p
  y : Vec2 Γ y
  τ : Vec2 Γ τ

variable (K : GaloisBasis) (M : FormulaClosureProperties) (V : BoundedValueFormulas) (R : IndependenceAndDerivativeFormulas) (C : DiagonalRestrictionFormulas2) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, NatCoded (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem is_scalar_div (hf : AdmissibleSubspaceSequence Γ f) (hg : AdmissibleSubspaceSequence Γ g) : AdmissibleSubspaceSequence Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem is_scalar_inv (hf : AdmissibleSubspaceSequence Γ f) : AdmissibleSubspaceSequence Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem AdmissibleData2.reindex6 (h : AdmissibleData2 Γ E b m c y τ) (w : HomogeneousSelfMap Γ Δ σ) : AdmissibleData2 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨hOrth3 K w h.t, is_nat_comp K w h.E, is_nat_comp K w h.b, is_nat_comp K w h.m, is_nat_comp K w h.c, is_nat_comp K w h.p, (isVector_pullback K w h.y :), (isVector_pullback K w h.τ :)⟩

include M
theorem is_scalar_binary_values_input {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : bigN Γ p) (hu : Vec2 Γ u)
    (hWitness : Vec2 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : AdmissibleSubspaceSequence Γ fun a => base_scale_input (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (isVector_of_coords K fun _ _ w _ hq => (is_scalar_div M (definable_comp_apply2 K w hWitness hq :) (definable_comp_apply2 K w hu (isIndex_prod_components K hq).2 :) :))

theorem is_vector_implicit_derivative_input {u : ∀ a, Fin (p a) → ℂ} (hp : bigN Γ p) (hf : AdmissibleSubspaceSequence Γ f) (hτ : Vec2 Γ τ) (hu : Vec2 Γ u) (hg : AdmissibleSubspaceSequence Γ g) :
    Vec2 Γ fun a => scaledAndReciprocalFamily (f a) (τ a) (u a) (g a) := by
  have y := sort_fin2 K hp
  have s1 : Vec2 Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    is_scalar_div M (hAbsBound4 K (index_projection_morphism K Γ fun a => Option (Fin (p a))) hf) (isVector_option_elim_one K y hτ)
  have s2 : Vec2 Γ fun a i => (u a i)⁻¹ := is_scalar_inv M hu
  have s := isVector_sum_elim K (isType_option K y) s1 (isVector_option_elim K (is_index_sum K y y) (isVector_sum_elim K y hu s2) (is_scalar_inv M hg))
  exact s

theorem admissible_zero_inverse_vector (hp : bigN Γ p) (hg : AdmissibleSubspaceSequence Γ g) : Vec2 Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  isVector_sum_elim K (isType_option K (sort_fin2 K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (definable_zero2 K _)
    (hAbsBound4 K (index_projection_morphism K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (is_scalar_inv M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem is_formula_has_bounded_rational_expression (h : AdmissibleData2 Γ E b m c y τ) (hf : AdmissibleSubspaceSequence Γ f) : IsFormula Γ fun a => HasBoundedRationalExpression (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem is_formula_bounded_values_and_derivatives {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : AdmissibleData2 Γ E b m c y τ) (hu : Vec2 Γ u)
    (hWitness : Vec2 Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    IsFormula Γ fun a => ∀ i, HasBoundedRationalExpression (b a) (y a) (u a i) ∧ HasBoundedImplicitDerivative (b a) (τ a) (u a i) fun l => v a l i :=
  hActive K (sort_fin2 K h.p) (Φ := fun a i => HasBoundedRationalExpression (b a) (y a) (u a i) ∧ HasBoundedImplicitDerivative (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.reindex6 K w
    have x := definable_comp_apply2 K w hu hi
    have z : Vec2 Δ fun e l => v (σ e) l (i e) := isVector_of_coords K fun _ _ w' _ hl => (definable_comp_apply2 K (computable_comp3 K w w') hWitness (hCofWeight K hl (hSizeBound17 K w' hi :) :) :)
    exact isFormula_and2 K (is_formula_has_bounded_rational_expression V h' x) ((R Δ (fun e => Fin (p (σ e))) (sort_fin2 K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem is_formula_jacobian_certificate (h : AdmissibleData2 Γ E b m c y τ) (hu : Vec2 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (hWitness : Vec2 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : Vec2 Γ ξ) (hf : AdmissibleSubspaceSequence Γ f) :
    IsFormula Γ fun a => IsJacobianCertificate (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := sort_fin2 K h.p
  have hGammaProp : Vec2 Γ fun a j => base_scale_input (u a j) (v a j) := isVector_of_coords K fun _ σ w j hj =>
    is_scalar_binary_values_input K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (is_nat_comp K w h.p) (is_vector_fixed_row K (isVector_pullback K w hu :) hj :)
      (is_vector_fixed_row K (isVector_pullback K w hWitness :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := hActive K yp (Φ := fun a i => τ a i ≠ 0 ∧ HasBoundedRationalExpression (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    isFormula_and2 K (isFormula_ne_zero K (definable_comp_apply2 K w h.τ hi :) :) (is_formula_has_bounded_rational_expression V (h.reindex6 K w) (definable_comp_apply2 K w h.τ hi :) :)
  have hUnif := hActive K (sort_fin2 K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ base_scale_input (u a j) (v a j) ≠ 0 ∧ HasBoundedRationalExpression (b a) (y a) (ξ a j) ∧
      ∀ i, HasBoundedRationalExpression (b a) (y a) (u a j i) ∧ HasBoundedImplicitDerivative (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    isFormula_and2 K (isFormula_ne_zero K (definable_comp_apply2 K w hξ hj :) :) (isFormula_and2 K (isFormula_ne_zero K (definable_comp_apply2 K w hGammaProp hj :) :) (isFormula_and2 K (is_formula_has_bounded_rational_expression V (h.reindex6 K w) (definable_comp_apply2 K w hξ hj :) :)
      (is_formula_bounded_values_and_derivatives K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.reindex6 K w) (is_vector_fixed_row K (isVector_pullback K w hu :) hj :)
        (is_vector_fixed_row K (isVector_pullback K w hWitness :) hj :))))
  have hTriv := C Γ (fun _ => Unit) (embed4 K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => base_scale_input (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (isType_option K yp) h.b h.c (definable_zero2 K _)
    (isVector_of_coords K fun _ _ w _ hq => (is_scalar_div M (is_scalar_div M (scale2 K (definable_comp_apply2 K w hGammaProp (isIndex_prod_components K hq).1 :) (is_nat_comp K w h.m)) (hAbsBound4 K w hf))
      (definable_comp_apply2 K w (isVector_option_elim_one K yp h.τ) (isIndex_prod_components K hq).2 :) :)) (definable_zero2 K _)
  have hMain := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => scaledAndReciprocalFamily ((base_scale_input (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (is_index_sum K (isType_option K yp) (isType_option K (is_index_sum K yp yp))) h.b h.c h.y
    (isVector_of_coords K fun _ _ w _ hq => by
      have j := (isIndex_prod_components K hq).1
      have x := definable_comp_apply2 K w hξ j
      have s := definable_apply K (is_vector_implicit_derivative_input K M (is_nat_comp K w h.p) (is_scalar_div M (scale2 K (segmentProfile K (definable_comp_apply2 K w hGammaProp j :) x) (is_nat_comp K w h.m)) (hAbsBound4 K w hf)) (isVector_pullback K w h.τ :)
        (is_vector_fixed_row K (isVector_pullback K w hu :) j :) x) (isIndex_prod_components K hq).2
      exact s)
    (isVector_of_coords K fun _ _ w _ hq => (definable_apply K (admissible_zero_inverse_vector K M (is_nat_comp K w h.p) (definable_comp_apply2 K w hξ (isIndex_prod_components K hq).1 :)) (isIndex_prod_components K hq).2 :))
  have s := isFormula_and2 K s1 (isFormula_and2 K (isFormula_ne_zero K hf) (isFormula_and2 K (is_formula_has_bounded_rational_expression V h hf) (isFormula_and2 K s2 (isFormula_and2 K hUnif (isFormula_and2 K hTriv hMain)))))
  exact s

theorem hSecondProduct (h : AdmissibleData2 Γ E b m c y τ) (hu : Vec2 Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (hWitness : Vec2 Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    IsFormula Γ fun a => ∃ ξ f, IsJacobianCertificate (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  is_formula_exists_vector K (sort_fin2 K h.c) (Φ := fun a ξ => ∃ f, IsJacobianCertificate (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    xc K (Φ := fun e f => IsJacobianCertificate (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => is_formula_jacobian_certificate K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.reindex6 K (computable_comp3 K w w')) (isVector_pullback K (computable_comp3 K w w') hu :) (isVector_pullback K (computable_comp3 K w w') hWitness :) (isVector_pullback K w' hξ :) hf

theorem is_formula_exists_jacobian_certificate (h : AdmissibleData2 Γ E b m c y τ) : IsFormula Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    IsJacobianCertificate (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := sort_fin2 K h.p
  have hcSpec := sort_fin2 K h.c
  have s := is_formula_exists_vector K (lift6 K hcSpec yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      IsJacobianCertificate (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    is_formula_exists_vector K (hOrth3 K w (lift6 K hcSpec (lift6 K yp yp)) :) (Φ := fun e W => ∃ ξ f, IsJacobianCertificate (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        hSecondProduct K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.reindex6 K (computable_comp3 K w w'))
          (isVector_pullback K w' hU :) hW
  exact isFormula_congr s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end JacobianCertificateFormulas

theorem bounded_jacobian_data_is_formula : GaloisBasis → FormulaClosureProperties → BoundedValueFormulas → IndependenceAndDerivativeFormulas → DiagonalRestrictionFormulas2 → BoundedJacobianDataFormulas := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := isFormula_exists_le K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      JacobianCertificateFormulas.IsJacobianCertificate (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    isFormula_exists_le K (is_nat_comp K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      JacobianCertificateFormulas.IsJacobianCertificate (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        JacobianCertificateFormulas.is_formula_exists_jacobian_certificate K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨hOrth3 K (computable_comp3 K w w') t, is_nat_comp K (computable_comp3 K w w') hE, is_nat_comp K (computable_comp3 K w w') hb, hm, is_nat_comp K w' hc, is_nat_comp K (computable_comp3 K w w') hp,
            (isVector_pullback K (computable_comp3 K w w') hy :), (isVector_pullback K (computable_comp3 K w w') hτ :)⟩
  exact s

end SmoothHypersurfaces2.Vojta
