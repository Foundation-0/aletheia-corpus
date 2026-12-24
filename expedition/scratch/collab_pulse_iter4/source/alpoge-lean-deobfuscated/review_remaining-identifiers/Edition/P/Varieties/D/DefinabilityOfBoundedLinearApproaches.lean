/- Reading edition
Proves definability of the existence of a linear
approach. The search hypotheses allow bounded existential
quantification over the parameters q, c and m.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.D.DefinableRationalCertificates

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.C
open Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi ProjectiveVarieties2.E ProjectiveVarieties2.E.RationalCertificateDefinability
namespace modelInput2

def Control {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  Vojta.GridBoundary E τ ∧ π ≠ 0 ∧ (∀ I, HasBoundedRationalExpression k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ HasBoundedRationalExpression k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ HasBoundedRationalExpression k y (z l) ∧ Vojta.HasBoundedImplicitDerivative k τ (z l) (v l)) ∧ (∀ h, (∀ u, HasBoundedRationalExpression k y (Ξ h u)) ∧ ∀ a b, HasBoundedRationalExpression k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ IsDiagonalRestrictionData k y τ π z Ξ t

variable (K : GaloisBasis) (M : FormulaClosureProperties) (V : BoundedValueFormulas) (R : IndependenceAndDerivativeFormulas) (C : DiagonalRestrictionFormulas2) {Γ : EncodedContext} {ι : Γ.α → Type}
  [∀ a, NatCoded (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem guardByZero_mem {f g : Γ.α → ℂ} (hf : AdmissibleSubspaceSequence Γ f) (hg : AdmissibleSubspaceSequence Γ g) : AdmissibleSubspaceSequence Γ fun a => guardByZero ![f a] (g a) :=
  isScalar_congr (definable_ite3 K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (definable_zero2 K Γ)) (definable_one2 K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [guardByZero, e]

include M
theorem guardByZero_inv_closed {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : bigN Γ p) (hq : bigN Γ q) (hz : Vec2 Γ z) (hXiDef2 : Vec2 Γ Ξ) :
    (Vec2 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => guardByZero ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      Vec2 Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, Vec2 Γ x → Vec2 Γ fun a (u : Fin (p a) × Fin (q a)) => guardByZero ![Ξ a u] (x a u.2) := fun hx => isVector_of_coords K fun _ _ w _ hu =>
    guardByZero_mem K (definable_comp_apply2 K w hXiDef2 hu :) (definable_comp_apply2 K w hx (isIndex_prod_components K hu).2 :)
  have s2 : Vec2 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have hInvMem : Vec2 Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ hXiDef2 hXiDef2).1
  exact ⟨isScalar_congr (DefinabilityApi.isVector_sum_elim K (lift6 K (sort_fin2 K hp) (sort_fin2 K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    isScalar_congr (DefinabilityApi.isVector_sum_elim K (lift6 K (sort_fin2 K hp) (sort_fin2 K hq)) hInvMem hInvMem) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : UniformParameterBounds Γ E b b q c m y τ) (hz : Vec2 Γ z)
    (hWitness : Vec2 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (hXiDef2 : Vec2 Γ Ξ) (ht : Vec2 Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    IsFormula Γ fun a => (∀ u, HasBoundedRationalExpression (b a) (y a) (Ξ a u)) ∧ ∀ i k, HasBoundedRationalExpression (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  isFormula_and2 K (hActive K (lift6 K (sort_fin2 K h.p) (sort_fin2 K h.q)) (Φ := fun a u => HasBoundedRationalExpression (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) (definable_comp_apply2 K w hXiDef2 hi :) :))
    (hActive K (sort_fin2 K h.p) (Φ := fun a i => ∀ k, HasBoundedRationalExpression (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      hActive K (sort_fin2 K (is_nat_comp K s h.p)) (Φ := fun e k => HasBoundedRationalExpression (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := computable_comp3 K s s'
        have a := admissible_sum_of_pullbacks K (sort_fin2 K (is_nat_comp K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => segmentProfile K (definable_comp_apply2 K (computable_comp3 K s₂ s₃) ht (hCofWeight K hj (hSizeBound17 K (computable_comp3 K s' s₃) hi :)) :)
            (admissible_sum_of_pullbacks K (sort_fin2 K (is_nat_comp K (computable_comp3 K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              segmentProfile K (definable_comp_apply2 K (computable_comp3 K (computable_comp3 K s₂ s₃) s₄) hXiDef2 (hCofWeight K (hSizeBound17 K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (definable_comp_apply2 K (computable_comp3 K (computable_comp3 K s₂ s₃) s₄) hWitness (hCofWeight K hl (hSizeBound17 K (computable_comp3 K s₃ s₄) hk :)) :) (definable_comp_apply2 K (computable_comp3 K (computable_comp3 K s₂ s₃) s₄) hz hl :)).2)
        exact isFormula_and2 K (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K s₂) (definable_comp_apply2 K s₂ ht (hCofWeight K (hSizeBound17 K s' hi :) hk) :) :) (eq K a (definable_ite3 K _ (isFormula_index_eq3 K hk (hSizeBound17 K s' hi :)) (definable_one2 K _) (definable_zero2 K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem rowSchedule (h : UniformParameterBounds Γ E b b q c m y τ) (hz : Vec2 Γ z) (hWitness : Vec2 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (hXiDef2 : Vec2 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : Vec2 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : Vec2 Γ π) :
    IsFormula Γ fun a => Control (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := sort_fin2 K h.p
  have hProdType := lift6 K yp (sort_fin2 K h.q)
  have hMType := isType_fin_arrow K yp h.m
  have hOptProdType := lift6 K (isType_option K yp) hMType
  have hTypeComb := is_index_sum K hOptProdType hProdType
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have hFormula := hActive K hMType (Φ := fun a I => HasBoundedRationalExpression (b a) (y a) (π a I)) fun _ _ w _ hi => (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) (definable_comp_apply2 K w hπ hi :) :)
  have hTauFormula := hActive K yp (Φ := fun a i => τ a i ≠ 0 ∧ HasBoundedRationalExpression (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    isFormula_and2 K (isFormula_ne_zero K (definable_comp_apply2 K w h.τ hi :) :) (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) (definable_comp_apply2 K w h.τ hi :) :)
  have hZFormula := hActive K (sort_fin2 K h.q) (Φ := fun a l => z a l ≠ 0 ∧ HasBoundedRationalExpression (b a) (y a) (z a l) ∧ Vojta.HasBoundedImplicitDerivative (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := definable_comp_apply2 K w hz hl
    have hWeight : Vec2 Δ fun e => v (σ e) (l e) := (is_vector_fixed_row K (isVector_pullback K w hWitness :) hl :)
    exact isFormula_and2 K (isFormula_ne_zero K x) (isFormula_and2 K (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) x) ((R Δ (fun e => Fin (p (σ e))) (sort_fin2 K (is_nat_comp K w h.p)) _ _ (is_nat_comp K w h.b) (isVector_pullback K w h.τ :)).2 _ _ x hWeight))
  have r : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), Datum2 Δ j → Vec2 Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (is_vector_fixed_row K (isVector_pullback K w hXiDef2 :) hj :)
  have hXiFormula := hActive K (sort_fin2 K h.c) (Φ := fun a j => (∀ u, HasBoundedRationalExpression (b a) (y a) (Ξ a j u)) ∧ ∀ i k, HasBoundedRationalExpression (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.comp_selfMap K w) (isVector_pullback K w hz :) (isVector_pullback K w hWitness :) (r Δ σ w j hj) (is_vector_fixed_row K (isVector_pullback K w ht :) hj :)
  have a : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), Datum2 Δ j →
      Vec2 Δ fun e => combinedRowEntries (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : Vec2 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => invOrOne (u.1.elim 1 (τ (σ e)) * multilinearContract (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      admissible_cast_inv K M (definable_option_mul_multilinear_contract K (t := fun e => t (σ e) (j e)) (is_nat_comp K w h.m) (is_nat_comp K w h.p) (isVector_pullback K w h.τ :) (isVector_pullback K w hπ :) (is_vector_fixed_row K (isVector_pullback K w ht :) hj :))
    have a2 : Vec2 Δ fun e u => invOrOne (Ξ (σ e) (j e) u) := admissible_cast_inv K M (r Δ σ w j hj)
    have s := DefinabilityApi.isVector_sum_elim K (hOrth3 K w hOptProdType :) a1 a2
    exact s
  have hCUnit := C Γ (fun _ => Unit) (embed4 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => combinedRowEntries (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) hTypeComb h.b h.c (definable_zero2 K _)
    (isVector_of_coords K fun Δ σ w _ hr => (definable_apply K (a Δ σ w _ (isIndex_prod_components K hr).1) (isIndex_prod_components K hr).2 :)) (definable_zero2 K _)
  have hCMain := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (combinedRowEntries (τ a) (π a) (Ξ a j) (t a j)) fun u => guardByZero ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (is_index_sum K hTypeComb (is_index_sum K hProdType hProdType)) h.b h.c h.y
    (isVector_of_coords K fun Δ σ w _ hr => by
      have j := (isIndex_prod_components K hr).1
      have s := definable_apply K (DefinabilityApi.isVector_sum_elim K (hOrth3 K w hTypeComb :) (a Δ σ w _ j) (guardByZero_inv_closed K M (is_nat_comp K w h.p) (is_nat_comp K w h.q) (isVector_pullback K w hz :) (r Δ σ w _ j)).1) (isIndex_prod_components K hr).2
      exact s)
    (isVector_of_coords K fun Δ σ w _ hr => by
      have z0 : Vec2 Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := definable_zero2 K _
      have s := definable_apply K (DefinabilityApi.isVector_sum_elim K (hOrth3 K w hTypeComb :) z0 (guardByZero_inv_closed K M (is_nat_comp K w h.p) (is_nat_comp K w h.q) (isVector_pullback K w hz :) (r Δ σ w _ (isIndex_prod_components K hr).1)).2) (isIndex_prod_components K hr).2
      exact s)
  have s := isFormula_and2 K s1 (isFormula_and2 K (isFormula_not2 K (formula_eq_zero K hMType hπ)) (isFormula_and2 K hFormula (isFormula_and2 K hTauFormula (isFormula_and2 K hZFormula (isFormula_and2 K hXiFormula (isFormula_and2 K hCUnit hCMain))))))
  exact s

theorem isFormula_exists_certificate_tail (h : UniformParameterBounds Γ E b b q c m y τ) (hz : Vec2 Γ z) (hWitness : Vec2 Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (hXiDef2 : Vec2 Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    IsFormula Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), Control (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := is_formula_exists_vector K (lift6 K (sort_fin2 K h.c) (lift6 K (sort_fin2 K h.p) (sort_fin2 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      Control (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    is_formula_exists_vector K (hOrth3 K w (isType_fin_arrow K (sort_fin2 K h.p) h.m) :) (Φ := fun e π => Control (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        rowSchedule K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.comp_selfMap K (computable_comp3 K w w'))
          (isVector_pullback K (computable_comp3 K w w') hz :) (isVector_pullback K (computable_comp3 K w w') hWitness :) (isVector_pullback K (computable_comp3 K w w') hXiDef2 :) (isVector_pullback K w' hT :) hπ
  exact isFormula_congr s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem isFormula_exists_certificate_witnesses (h : UniformParameterBounds Γ E b b q c m y τ) (hz : Vec2 Γ z) :
    IsFormula Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), Control (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := is_formula_exists_vector K (lift6 K (sort_fin2 K h.q) (sort_fin2 K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), Control (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    is_formula_exists_vector K (hOrth3 K w (lift6 K (sort_fin2 K h.c) (lift6 K (sort_fin2 K h.p) (sort_fin2 K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), Control (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => isFormula_exists_certificate_tail K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.comp_selfMap K (computable_comp3 K w w')) (isVector_pullback K (computable_comp3 K w w') hz :) (isVector_pullback K w' hU :) hW
  exact isFormula_congr s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def HasLinearApproach {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), Control E e y τ z v Ξ t π

theorem hDiscrBound3 (h : UniformParameterBounds Γ E b b q b b y τ) : IsFormula Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, HasLinearApproach (E a) (b a) (y a) (τ a) (q a) c m :=
  isFormula_exists_le K h.b (Φ := fun a c => ∃ m ≤ b a, HasLinearApproach (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    isFormula_exists_le K (is_nat_comp K w h.b) (Φ := fun e m => HasLinearApproach (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      is_formula_exists_vector K (sort_fin2 K (is_nat_comp K (computable_comp3 K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          Control (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.comp_selfMap K (computable_comp3 K (computable_comp3 K w w') w₃)
        isFormula_exists_certificate_witnesses K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, is_nat_comp K (computable_comp3 K w' w₃) hc, is_nat_comp K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end modelInput2

theorem approach_definable_of_search : SearchFoundations → ApproachDefinability := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toGaloisBasis
  have h : RationalCertificateDefinability.UniformParameterBounds Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := isFormula_exists_le K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, modelInput2.HasLinearApproach (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.comp_selfMap K w
    modelInput2.hDiscrBound3 K o.more o.denominatorInput o.valuationInput2 o.specializationInput ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties2.C
