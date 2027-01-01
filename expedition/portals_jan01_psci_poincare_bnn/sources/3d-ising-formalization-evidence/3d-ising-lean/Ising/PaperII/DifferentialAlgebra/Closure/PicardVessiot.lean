import Ising.Shared.Foundations.Prelude

set_option autoImplicit false

/-!
# Picard–Vessiot extensions and differential Galois groups

Shared definitions for the formalisation of "Differential Galois theory and the exact free
energy of the three-dimensional Ising model" (Paper II): the Kummer extension of §3.1, the
cyclic extensions of §3.2 and the magnetic fixed field of §4.1 are all asserted to be
Picard–Vessiot extensions with an explicitly given differential Galois group.

The paper works with a field `L` carrying finitely many commuting derivations `δ i` and a
subfield `F` stable under them, and uses the definition of Crespo–Hajto–Mohseni
(Definition 2.18) in the following form, spelled out in §3.1 of the paper:

* there is a fundamental matrix `Y ∈ GL_n(L)` of the system `δ i Y = A i * Y`;
* the entries of `Y` generate `L` over `F`;
* adjoining the solutions introduces no new constants, a constant being an element
  annihilated by every `δ i`.

No algebraic closedness of the field of constants is assumed (the paper's constant fields are
`ℚ(ζ₇)(t, y)`, an algebraic closure of `ℚ(y)`, and `ℚ(y)`).

The differential Galois group is the group of automorphisms of `L` that fix `F` and commute
with every `δ i` (§3.1: "Its elements are the automorphisms of `L_G` that fix `E_G^*` and
commute with every `δ_w`").
-/

namespace Ising3D

variable {ι : Type*}

/-- The constants of a family `δ` of derivations of a field `L`: the elements annihilated by
every `δ i`. -/
def p2PV_constants {L : Type*} [Field L] (δ : ι → Derivation ℤ L L) : Subfield L where
  carrier := {x | ∀ i, δ i x = 0}
  mul_mem' := by
    intro a b ha hb i
    simp [Derivation.leibniz, ha i, hb i]
  one_mem' := by
    intro i
    exact (δ i).map_one_eq_zero
  add_mem' := by
    intro a b ha hb i
    simp [ha i, hb i]
  zero_mem' := by
    intro i
    simp
  neg_mem' := by
    intro a ha i
    simp [ha i]
  inv_mem' := by
    intro a ha i
    by_cases h : a = 0
    · simp [h]
    · have h1 : δ i (a * a⁻¹) = 0 := by
        rw [mul_inv_cancel₀ h]
        exact (δ i).map_one_eq_zero
      rw [Derivation.leibniz, ha i, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left h

theorem p2PV_mem_constants {L : Type*} [Field L] (δ : ι → Derivation ℤ L L) (x : L) :
    x ∈ p2PV_constants δ ↔ ∀ i, δ i x = 0 :=
  Iff.rfl

/-- The differential Galois group of `L/F` for the derivations `δ`: the `F`-automorphisms of
`L` that commute with every `δ i`. -/
def p2PV_dGal (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (δ : ι → Derivation ℤ L L) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ i x, σ (δ i x) = δ i (σ x)}
  mul_mem' := by
    intro σ τ hσ hτ i x
    simp only [AlgEquiv.mul_apply]
    rw [hτ i x, hσ i (τ x)]
  one_mem' := by
    intro i x
    rfl
  inv_mem' := by
    intro σ hσ i x
    apply σ.injective
    rw [hσ i (σ⁻¹ x)]
    simp only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

theorem p2PV_mem_dGal (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (δ : ι → Derivation ℤ L L) (σ : L ≃ₐ[F] L) :
    σ ∈ p2PV_dGal F δ ↔ ∀ i x, σ (δ i x) = δ i (σ x) :=
  Iff.rfl

/-- `L/F` is a Picard–Vessiot extension for the linear system `δ i Y = A i * Y`,
`A i ∈ M_n(F)`: the subfield `F` is stable under the derivations, the system has a fundamental
matrix `Y ∈ GL_n(L)` whose entries generate `L` over `F`, and every constant of `L` lies in
`F`. -/
structure p2PV_IsPicardVessiot {n : Type*} [Fintype n] [DecidableEq n]
    (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (δ : ι → Derivation ℤ L L) (A : ι → Matrix n n F) : Prop where
  /-- `F` is a differential subfield of `L`. -/
  stable : ∀ i (a : F), δ i (algebraMap F L a) ∈ (algebraMap F L).range
  /-- A fundamental matrix of solutions whose entries generate `L` over `F`. -/
  fund : ∃ Y : Matrix n n L, IsUnit Y.det ∧
    (∀ i, Y.map (fun x => δ i x) = (A i).map (algebraMap F L) * Y) ∧
    IntermediateField.adjoin F (Set.range fun p : n × n => Y p.1 p.2) = ⊤
  /-- No new constants. -/
  no_new_constants : ∀ x : L, (∀ i, δ i x = 0) → x ∈ (algebraMap F L).range

end Ising3D
