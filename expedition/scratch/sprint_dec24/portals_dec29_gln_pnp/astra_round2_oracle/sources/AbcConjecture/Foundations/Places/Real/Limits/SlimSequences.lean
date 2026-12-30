module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace HarderNarasimhan.IsIntegerLabel
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {z : M.F} {r r' : ℕ}

theorem within (h : IsIntegerLabel z r) : z.Within r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem of_within (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.Within r) : IsIntegerLabel z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem of_le (h : IsIntegerLabel z r) (le : r ≤ r') : IsIntegerLabel z r' := of_within h.1 (h.within.mono (Nat.cast_le.2 le))

theorem integral_step (h : IsIntegerLabel z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (mesh_iff_intLab.2 h).integral_step one_pos χ h₀ h₁ (r := r) (by simp)

theorem box_mesh {y : M.F} (hy : IsIntegerLabel y r) (hz : IsIntegerLabel z r') : IsIntegerLabel (y ⊞₂ z) (r + r') :=
  mesh_iff_intLab.1 (Nat.cast_add (R := ℝ) r r' ▸ (mesh_iff_intLab.2 hy).box one_pos (mesh_iff_intLab.2 hz))
end HarderNarasimhan.IsIntegerLabel

namespace Arith.IsNarrowFiltrationSeq
variable {A : Arith} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem of_le (h : A.IsNarrowFiltrationSeq lam c y) (le : c ≤ c') : A.IsNarrowFiltrationSeq lam c' y :=
  fun J => ⟨(h J).1, (h J).2.of_le (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c' z) : A.IsNarrowFiltrationSeq lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.box_mesh (hz J).2⟩

theorem mv (hy : A.IsNarrowFiltrationSeq lam c y) (g : ℕ → GG Name) : A.IsNarrowFiltrationSeq lam c fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J) :=
  fun J => ⟨(hy J).1.mv _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (PP.Hom.app_top _), (congrArg _ (hy J).2.2.2).trans (PP.Hom.app_bot _)⟩

theorem const (A : Arith) (lam : ℕ → ℕ) : A.IsNarrowFiltrationSeq lam 1 fun J => Fil.const (lam J) := fun J => by
  refine ⟨by simpa only [Fil.zero_addConst] using Fin'.zero.addConst (lam J), .of_within (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [Fil.const_step, this]
  · exact fun a ha => Fil.const_step_of_le (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => Fil.const_step_of_lt (by simpa using ha)

theorem within (h : A.IsNarrowFiltrationSeq lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).Within c := by
  refine ((h J).2.within.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end Arith.IsNarrowFiltrationSeq

theorem Fil.inv_smul_step {L : Type*} [RkLat L] {n : ℕ} (hn : n ≠ 0) (y : Fil L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [Fil.smul_step (by simpa using hn)]
  simp

end AbcFoundations
