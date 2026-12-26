import Conjectures.QuadraticTriplicate.DimTwo
import Mathlib.FieldTheory.Finiteness

/-!
# Order-three symmetry of quadratic triplicate functions

Main results of `results/quadratic-triplicate-functions/PROOF.md`:
the change space `Z = ⟨F x + F (J x)⟩` is trivial or has dimension at least three when `m ≥ 3`,
the two-output-bit projection criterion, and the dimension four example.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset F4

section general

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

lemma natCard_pow (S : Submodule (ZMod 2) W) : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
  have := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- For `m ≥ 3` the change space has dimension zero or at least three. -/
theorem finrank_changeSpace {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V}
    (hJ : Rot J) (hm : 3 ≤ m) :
    Module.finrank (ZMod 2) (changeSpace F J) = 0 ∨
      3 ≤ Module.finrank (ZMod 2) (changeSpace F J) := by
  have h2 := card_changeSpace_ne_two hF hJ
  have h4 := card_changeSpace_ne_four hF hJ hm
  have hc := natCard_pow (changeSpace F J)
  rw [hc] at h2 h4
  by_contra hcon
  push Not at hcon
  have : Module.finrank (ZMod 2) (changeSpace F J) = 1 ∨
      Module.finrank (ZMod 2) (changeSpace F J) = 2 := by omega
  rcases this with h | h <;> rw [h] at h2 h4 <;> simp at h2 h4

/-- The change space is zero exactly when `F ∘ J = F`. -/
theorem changeSpace_eq_bot_iff (F : V → W) (J : V →+ V) :
    changeSpace F J = ⊥ ↔ ∀ x, F (J x) = F x := by
  constructor
  · intro h x
    have : F x + F (J x) ∈ changeSpace F J := Submodule.subset_span ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact (add_eq_zero_iff_eq'.1 this).symm
  · intro h
    rw [changeSpace, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    show F x + F (J x) = 0
    rw [h, add_self]

/-- The two-output-bit criterion: if the projection of `F` along a subspace of dimension at most
two is unchanged by the order-three map `J`, then so is `F`. -/
theorem project_invariant {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V}
    (hJ : Rot J) (hm : 3 ≤ m) {W' : Type*} [AddCommGroup W'] [Module (ZMod 2) W']
    (π : W →ₗ[ZMod 2] W') (hπ : Module.finrank (ZMod 2) (LinearMap.ker π) ≤ 2)
    (h : ∀ x, π (F (J x)) = π (F x)) : ∀ x, F (J x) = F x := by
  have hle : changeSpace F J ≤ LinearMap.ker π := by
    rw [changeSpace, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, h]
    exact ZModModule.add_self _
  have hr := Submodule.finrank_mono hle
  rcases finrank_changeSpace hF hJ hm with h0 | h3
  · have hb : changeSpace F J = ⊥ := Submodule.finrank_eq_zero.1 h0
    exact (changeSpace_eq_bot_iff F J).1 hb
  · omega

end general

section example4

/-- `ZMod 2`-module structure on the field of four elements. -/
instance : Module (ZMod 2) F4 :=
  AddCommGroup.zmodModule (fun x => by revert x; decide)

/-- The cube of an element of `F4`, which lies in `{0, 1}`. -/
def cub (a : F4) : ZMod 2 := (a * a * a).re

/-- The dimension four example: `(a, b) ↦ (a³, b³, a b²)`. -/
def exF (x : F4 × F4) : ZMod 2 × ZMod 2 × F4 := (cub x.1, cub x.2, x.1 * (x.2 * x.2))

/-- The order-three map `(a, b) ↦ (ω a, ω² b)`. -/
def exJ : F4 × F4 →+ F4 × F4 :=
  AddMonoidHom.prodMap (AddMonoidHom.mulLeft w) (AddMonoidHom.mulLeft (w * w))

theorem exF_triplicate : Triplicate exF 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [Fintype.card_prod, F4.card]
  · simp [Fintype.card_prod, F4.card, ZMod.card]

theorem exJ_rot : Rot exJ := by
  intro x
  revert x
  decide +kernel

theorem exF_card : Nat.card (changeSpace exF exJ) = 4 := by
  have h2 := card_changeSpace_ne_two exF_triplicate exJ_rot
  have hc := natCard_pow (changeSpace exF exJ)
  have hne : changeSpace exF exJ ≠ ⊥ := by
    rw [Ne, changeSpace_eq_bot_iff]
    intro h
    have key : ∃ x : F4 × F4, exF (exJ x) ≠ exF x := by decide +kernel
    obtain ⟨x, hx⟩ := key
    exact hx (h x)
  have hle : Nat.card (changeSpace exF exJ) ≤ 4 := by
    let K : Submodule (ZMod 2) (ZMod 2 × ZMod 2 × F4) :=
      { carrier := {w | w.1 = 0 ∧ w.2.1 = 0}
        add_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c {w} hw => ⟨by simp [hw.1], by simp [hw.2]⟩ }
    have hZK : changeSpace exF exJ ≤ K := by
      rw [changeSpace, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have key : ∀ x : F4 × F4, (exF x + exF (exJ x)).1 = 0 ∧ (exF x + exF (exJ x)).2.1 = 0 := by
        decide +kernel
      exact key x
    have inj : Function.Injective (fun w : changeSpace exF exJ => w.1.2.2) := by
      intro u v h
      apply Subtype.ext
      have hu := hZK u.2
      have hv := hZK v.2
      exact Prod.ext (hu.1.trans hv.1.symm) (Prod.ext (hu.2.trans hv.2.symm) h)
    have := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_eq_fintype_card (α := F4), F4.card] at this
    exact this
  rw [hc] at h2 hle ⊢
  have : Module.finrank (ZMod 2) (changeSpace exF exJ) ≠ 0 := fun h0 =>
    hne (Submodule.finrank_eq_zero.1 h0)
  have hk : Module.finrank (ZMod 2) (changeSpace exF exJ) ≤ 2 := by
    by_contra hcon
    have : 2 ^ 3 ≤ 2 ^ Module.finrank (ZMod 2) (changeSpace exF exJ) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : Module.finrank (ZMod 2) (changeSpace exF exJ) = 2 := by
    rcases (show Module.finrank (ZMod 2) (changeSpace exF exJ) = 1 ∨
      Module.finrank (ZMod 2) (changeSpace exF exJ) = 2 by omega) with h | h
    · rw [h] at h2; simp at h2
    · exact h
  rw [this]; norm_num

end example4

end Conjectures.QuadraticTriplicate
