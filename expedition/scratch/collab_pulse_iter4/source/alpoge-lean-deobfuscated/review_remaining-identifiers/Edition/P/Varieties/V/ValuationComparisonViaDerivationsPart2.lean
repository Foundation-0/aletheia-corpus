/- Reading edition
Compares the two valuation subrings on the prescribed derivative expressions. Each comparison
yields an inclusion, so antisymmetry gives uniqueness under the geometric hypotheses.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open UniformBounds2 in
theorem AuxInequalities.le {K R : Type} [Field K] [Field R] [Algebra K R] {n : ℕ} {D : Fin n → Derivation K R R} {V V' : ValuationSubring R} {ρ ρ' : R} (n' : ρ' ≠ 0)
    (d : ∀ w, ∃ c, V'.valuation w = V'.valuation (algebraMap K R c)) (hundred_le_lam : ∀ f : R, ∃ m > 0, ∃ g ≠ 0, TaggedIndex D m (fun O => (ht ![f] O)⁻¹) g)
    (h : ∀ m g, TaggedIndex D m (fun _ => 1) g → (V.valuation g ≤ V.valuation ρ ^ m ↔ V'.valuation g ≤ V'.valuation ρ' ^ m)) : V ≤ V' := fun f hf => by
  obtain ⟨m, -, g, hgProp, b⟩ := hundred_le_lam f
  obtain ⟨c, e⟩ := d (ρ' ^ m / g)
  replace e := e.symm
  rw [map_div₀, eq_div_iff (V'.valuation.ne_zero_iff.2 hgProp), ← map_mul, map_pow] at e
  have r : ∀ a, (∀ O : ValuationSubring R, O.valuation a ≤ ht ![f] O) → TaggedIndex D m (fun _ => 1) (a * (algebraMap K R c * g)) := fun a l O o =>
    ((b O o).smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o.2 c)))).smul (mul_inv_le_one_of_le₀ (l O) zero_le)
  have r1 := r 1 fun O => (map_one O.valuation).trans_le (one_le_height7 _ _)
  rw [one_mul] at r1
  have := (h m _ (r f fun O => valuation_le_inv_height ![f] O 0)).1 ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' ((V.valuation_le_one_iff f).2 hf)).trans ((h m _ r1).2 e.le)))
  rw [map_mul, e] at this
  exact (V'.valuation_le_one_iff f).1 ((mul_le_iff_le_one_left (pow_pos (V'.valuation.pos_iff.2 n') m)).1 this)

theorem unique_valuation_of_derivation_bounds : GeometricHypotheses → uniqueValuationGeneralType := fun o n K R _ _ _ _ O V z D f gt k => by
  obtain ⟨ρ, hRhoMem, a, b⟩ := (k true).2.1
  obtain ⟨ρ', hRhoPrimeMem, a', b'⟩ := (k false).2.1
  have hOSubV : ∀ i, ∀ c ∈ O, algebraMap K R c ∈ V i := fun i c m => (k i).1.ge m
  have h : ∀ m q, UniformBounds2.TaggedIndex D m (fun _ => 1) q → ((V true).valuation q ≤ (V true).valuation ρ ^ m ↔ (V false).valuation q ≤ (V false).valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l _ (hOSubV false)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l _ (hOSubV true)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have hundred_le_lam := fun y : R => (o.hundred_le_lam K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (AuxInequalities.le hRhoPrimeMem (k false).2.2 hundred_le_lam h) (AuxInequalities.le hRhoMem (k true).2.2 hundred_le_lam fun m q r => (h m q r).symm)
end ProjectiveVarieties2.D
