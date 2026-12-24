/- Reading edition
Constructs the subring of equivariant endomorphisms, proves monotonicity of order bounds
and combines the supplied inputs to establish the second joint condition.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.EndomorphismOrders
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem intMatrixCast_one3 (R : Type) [Ring R] : intMatrixCast4 R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mem_hom_iff_intertwines2 {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a ∧ ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers a := Iff.rfl

theorem mul_mem_hom {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {L'' : LatticeRepresentationData Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [mem_hom_iff_intertwines2] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem mem_hom_of_mem_hom_top {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := mem_hom_iff_intertwines2.2 ⟨(mem_hom_iff_intertwines2.1 ha).1, fun s _ => (mem_hom_iff_intertwines2.1 ha).2 s (Subgroup.mem_top s)⟩

def endomorphismSubring (L : LatticeRepresentationData Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := mul_mem_hom (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := mem_hom_iff_intertwines2.2 ⟨by rw [intMatrixCast_one3, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [intMatrixCast_one3, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem mem_endomorphism_subring_iff {L : LatticeRepresentationData Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ endomorphismSubring L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem small_mono30 {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : Small2 X S) (hXY : X ≤ Y) : Small2 Y S := by
  unfold Small2 at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem order_bound_mono {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨small_mono30 h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem factorial_succ_le_first_bound {R n : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (hn : n ≤ R) : (n + 1).factorial ≤ GrowthBounds.E 1 R :=
  GrowthBounds.le_E_one_of_Le hR ((GrowthBounds.Le.factorial3 (GrowthBounds.Le.add (GrowthBounds.Le.pairSub (j := 0) hn) GrowthBounds.Le.discriminant_estimates_le_bound)).mono)

theorem endomorphism_orders_of_inputs (h1 : HomSaturationAndIsometricMatchLaws) (h2 : IntegralAdjointsAndTraceNondegeneracy) (h3 : ReducedPolarizationBasis) (h4 : ReducedFormGeneratorBound) (h5 : OrderDiscriminantBound) (hNumerical2 : NumericalBounds) : EndomorphismOrdersFromProjectionBound := by
  intro Γ ι _ _ _ L R X χ Δ hR hn hLattice hInvariant
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ hLattice
  have hiso : IsometricMatch L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := hInvariant L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (GrowthBounds.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (factorial_succ_le_first_bound hR hn)
  have hS := h4 ι (GrowthBounds.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (GrowthBounds.le_E_of_le 1 hn)
    hc hc' hw hadj hP
  rw [(hNumerical2.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (endomorphismSubring L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, endomorphismSubring L₁ Δ, order_bound_mono hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine hNumerical2.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold scale2
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact mul_mem_hom (mem_hom_of_mem_hom_top hγ') (mul_mem_hom (mem_endomorphism_subring_iff.1 ha) (mem_hom_of_mem_hom_top hγ))
  · have h := mul_mem_hom (mem_hom_of_mem_hom_top hγ) (mul_mem_hom ha (mem_hom_of_mem_hom_top hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact mem_endomorphism_subring_iff.2 h

end TorsionPoints2.P.EndomorphismOrders

theorem TorsionPoints2.P.ord2 (h1 : TorsionPoints2.HomSaturationAndIsometricMatchLaws) (h2 : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy) (h3 : TorsionPoints2.ReducedPolarizationBasis) (h4 : TorsionPoints2.ReducedFormGeneratorBound) (h5 : TorsionPoints2.OrderDiscriminantBound) (hNumerical2 : TorsionPoints2.NumericalBounds) : TorsionPoints2.EndomorphismOrdersFromProjectionBound :=
  TorsionPoints2.P.EndomorphismOrders.endomorphism_orders_of_inputs h1 h2 h3 h4 h5 hNumerical2
