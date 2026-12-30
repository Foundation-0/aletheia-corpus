import Motives.AbelianVarieties.Shtukas.Shtuka.Notation
open scoped FiniteCoverTheory.Flags

namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter TensorProduct

class HasShort (W : HeightedPlaceSystem) : Prop where
  short {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr : O →ₗ[R] R} {A : I → Set GalQ} {x s : I → ℝ}
      {n t : I → ℕ} {y : ∀ i, W.Flag (Res R M (n i))} :
    Small V tr → Frames V A → I.Admissible x → (∀ i, 0 < s i) → I.Modulus n → t ≤ n →
    (W.generic I).Box y (fun i => (Res.down R M (n i) (t i)).ker) → W.Low y s →
    ∀ ε > 0, ∀ᶠ i in I.𝒰, ‖spreadFlag W V A x s y i‖ ^ 2 ≤
      (Module.finrank R O : ℝ) * Module.finrank R M * t i * Real.log (Adic.L R) + ε * I.U i

end ShtukaTheory.Shtuka
