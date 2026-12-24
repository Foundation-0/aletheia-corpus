/- Reading edition
Defines derivations killing a set, iterated application along words, commutators, jet
ideals, relation-bound predicates, and extends linear derivations to tensor products, with
evaluation and base-change maps on pure tensors.
-/

import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.C
open scoped TensorProduct
noncomputable section

structure RelativeDerivation {T : Type} [CommRing T] (H : Set T) where
  f : T →+ T
  mul : ∀ a b, f (a * b) = a * f b + b * f a
  kill : ∀ c ∈ H, f c = 0

section ring
variable {T I : Type} [CommRing T] {H : Set T}

def dyadicScale (D : I → RelativeDerivation H) (l : List I) (g : T) : T := l.foldr (fun i x => (D i).f x) g
@[simp] theorem applyWord_nil (D : I → RelativeDerivation H) (g : T) : dyadicScale D [] g = g := rfl
@[simp] theorem applyWord_cons (D : I → RelativeDerivation H) (i : I) (l : List I) (g : T) : dyadicScale D (i :: l) g = (D i).f (dyadicScale D l g) := rfl
theorem applyWord_append (D : I → RelativeDerivation H) (l l' : List I) (g : T) : dyadicScale D (l ++ l') g = dyadicScale D l (dyadicScale D l' g) := List.foldr_append
theorem iterated_derivation_map_list {J : Type} {H' : Set T} (D : I → RelativeDerivation H) (D' : J → RelativeDerivation H') (φ : I → J) (h : ∀ i, (D' (φ i)).f = (D i).f)
    (l : List I) (g : T) : dyadicScale D' (l.map φ) g = dyadicScale D l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, h]
theorem RelativeDerivation.one2 (δ : RelativeDerivation H) : δ.f 1 = 0 := by
  have := δ.mul 1 1
  simpa using this
theorem RelativeDerivation.map_mul_of_map_eq_zero (δ : RelativeDerivation H) {c : T} (hc : δ.f c = 0) (a : T) : δ.f (c * a) = c * δ.f a := by
  rw [δ.mul, hc, mul_zero, add_zero]
def RelativeDerivation.to (δ : RelativeDerivation H) {H' : Set T} (h : ∀ c ∈ H', δ.f c = 0) : RelativeDerivation H' := ⟨δ.f, δ.mul, h⟩
def RelativeDerivation.commutator3 (δ ε : RelativeDerivation H) : RelativeDerivation H where
  f := δ.f.comp ε.f - ε.f.comp δ.f
  mul a b := by simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, δ.mul, ε.mul, map_add]; ring
  kill c hc := by simp [δ.kill c hc, ε.kill c hc]

def derivIdeal (D : I → RelativeDerivation H) (N : Ideal T) : Ideal T where
  carrier := {P | P ∈ N ∧ ∀ i, (D i).f P ∈ N}
  add_mem' h h' := ⟨N.add_mem h.1 h'.1, fun i => by rw [map_add]; exact N.add_mem (h.2 i) (h'.2 i)⟩
  zero_mem' := ⟨N.zero_mem, fun i => by simp⟩
  smul_mem' c P h := ⟨N.smul_mem c h.1, fun i => by
    rw [smul_eq_mul, (D i).mul]; exact N.add_mem (N.mul_mem_left _ (h.2 i)) (N.mul_mem_right _ h.1)⟩
def iterateDerivIdeal (D : I → RelativeDerivation H) (m : Ideal T) : ℕ → Ideal T
  | 0 => m
  | j + 1 => derivIdeal D (iterateDerivIdeal D m j)
def NonzeroNatCastsAreUnits (T : Type) [CommRing T] : Prop := ∀ n : ℕ, n ≠ 0 → IsUnit (n : T)
def HasPrimeDimensionBound (T : Type) [CommRing T] (t : ℕ) : Prop := ∃ d : Ideal T → ℕ, (∀ p, p.IsPrime → d p ≤ t) ∧
  ∀ p q, p.IsPrime → q.IsPrime → p < q → d q < d p
end ring

section field
variable {E : Type} [Field E]
def IsTranslationBound (H : Set E) (j : ℕ) {ι : Type} [Fintype ι] (a r : ι → E) : Prop :=
  ∀ l : List (RelativeDerivation H), l.length ≤ j → ∑ i, r i * dyadicScale id l (a i) = 0
def TranslationBoundStabilizes (H : Set E) (A : ℕ → Set E) (β : ℕ) : Prop :=
  ∀ (n q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) → IsTranslationBound H (β * n) a r → ∀ j, IsTranslationBound H j a r
def hasControlledRelations (H : Set E) (A : ℕ → Set E) (G : Set E) (β : ℕ) : Prop := ∃ c, ∀ n j, j + c ≤ β * n → ∀ g ∈ G,
  ∃ (q : ℕ) (a r : Fin q → E), (∀ i, a i ∈ A n) ∧ IsTranslationBound H j (Fin.cons g a : Fin (q + 1) → E) (Fin.cons 1 r)
abbrev boundedStrip (κ E : Type) [Field κ] [Field E] [Algebra κ E] : Set E := Set.range (algebraMap κ E)
def commonDerivationKernel (K : Set E) (A : ℕ → Set E) (β : ℕ) : Set E := {g | ∀ H, K ⊆ H → TranslationBoundStabilizes H A β → ∀ δ : RelativeDerivation H, δ.f g = 0}
structure IsMultiplicativeFractionFamily (κ : Type) [Field κ] [Algebra κ E] (A : ℕ → Set E) : Prop where
  one : ∀ n, 1 ∈ A n
  mul : ∀ n m a b, a ∈ A n → b ∈ A m → a * b ∈ A (n + m)
  gen : ∀ g : E, ∃ n, ∃ b ∈ Submodule.span κ (A n), b ≠ 0 ∧ g * b ∈ Submodule.span κ (A n)
end field

section tensor
variable {κ E : Type} (L : Type) [Field κ] [Field E] [Field L] [Algebra κ E] [Algebra κ L] {H : Set E}
def RelativeDerivation.ratio_scalar_descends (h : boundedStrip κ E ⊆ H) (δ : RelativeDerivation H) : E →ₗ[κ] E where
  toFun := δ.f
  map_add' := map_add δ.f
  map_smul' c a := by simp only [Algebra.smul_def, RingHom.id_apply]; exact δ.map_mul_of_map_eq_zero (δ.kill _ (h ⟨c, rfl⟩)) a
def tensorDerivation (h : boundedStrip κ E ⊆ H) (δ : RelativeDerivation H) : RelativeDerivation (∅ : Set (E ⊗[κ] L)) where
  f := ((δ.ratio_scalar_descends h).rTensor L).toAddMonoidHom
  mul a b := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' h1 h2 => simp only [add_mul, map_add, h1, h2]; ring
    | tmul r g =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' h1 h2 => simp only [mul_add, map_add, h1, h2]; ring
      | tmul r' g' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul]
        show δ.f (r * r') ⊗ₜ[κ] (g * g') = (r * δ.f r') ⊗ₜ[κ] (g * g') + (r' * δ.f r) ⊗ₜ[κ] (g' * g)
        rw [δ.mul, TensorProduct.add_tmul, mul_comm g' g]
  kill _ h := h.elim
@[simp] theorem tensorDerivation_tmul (h : boundedStrip κ E ⊆ H) (δ : RelativeDerivation H) (r : E) (g : L) : (tensorDerivation L h δ).f (r ⊗ₜ[κ] g) = δ.f r ⊗ₜ[κ] g := rfl
variable {L}
def ev (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) : F ⊗[κ] L →ₐ[F] E :=
  Algebra.TensorProduct.lift (Algebra.ofId F E) w fun _ _ => Commute.all _ _
@[simp] theorem ev_tmul (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (w : L →ₐ[κ] E) (r : F)
    (g : L) : ev F w (r ⊗ₜ[κ] g) = algebraMap F E r * w g := rfl
def evaluationKernelFiltration (h : boundedStrip κ E ⊆ H) (w : L →ₐ[κ] E) (j : ℕ) : Ideal (E ⊗[κ] L) := iterateDerivIdeal (tensorDerivation L h) (RingHom.ker (ev E w)) j
def V (κ E : Type) [Field κ] [Field E] [Algebra κ E] [Algebra κ L] (A : Set L) : Submodule E (E ⊗[κ] L) :=
  Submodule.span E ((fun a => (1 : E) ⊗ₜ[κ] a) '' A)
def filteredVanishingIdeal (w : L →ₐ[κ] E) (A : ℕ → Set L) (s : ℕ) : Ideal (E ⊗[κ] L) :=
  Ideal.span {P | ∃ n, P ∈ V κ E (A n) ∧ P ∈ evaluationKernelFiltration subset_rfl w (s * n)}
def up (F E : Type) [Field F] [Field E] [Algebra κ F] [Algebra κ E] [Algebra F E] [IsScalarTower κ F E] :
    F ⊗[κ] L →ₐ[F] E ⊗[κ] L := Algebra.TensorProduct.map (Algebra.ofId F E) (AlgHom.id κ L)
@[simp] theorem up_tmul (F : Type) [Field F] [Algebra κ F] [Algebra F E] [IsScalarTower κ F E] (r : F) (g : L) :
    up F E (r ⊗ₜ[κ] g) = algebraMap F E r ⊗ₜ[κ] g := rfl
end tensor

end
end BoundContext.C
