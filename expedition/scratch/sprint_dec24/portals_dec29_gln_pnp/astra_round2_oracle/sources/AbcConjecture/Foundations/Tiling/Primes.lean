module

public import AbcConjecture.Foundations.Tiling.TileLimitLaws
public import AbcConjecture.Foundations.Tiling.TileLimitContext
public import AbcConjecture.Foundations.Tiling.TileLimitPrimes
public import AbcConjecture.Foundations.Tiling.GrothendieckGroup
public import AbcConjecture.Foundations.Tiling.TowerLimit
public import AbcConjecture.Foundations.Tiling.ModelAtZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling

theorem exists_towers (C : LiouvilleClass) (Z : ZeroModel C.F) : ∃ Δ, Towers LeveledPartitionParty.Chain (joinDeg Z.F) Δ := by
  refine towers_of_local _ fun I E P hP => ?_
  refine exists_additive I E _ (Z.joinDeg_add I E) (Z.joinDeg_diag I E) P hP (qPrime C Z I E) (fun ℓ hℓ => ?_)
    (qPrime_star C Z P hP)
  have hp := hP ℓ hℓ
  rw [qPrime_eq C hp Z]
  set Φ := cHatTileFun C hp Z I E
  exact ⟨⟨Φ.q_mono, Φ.q_tri, Φ.q_prime hp.ne_zero (cHatStage_smul C hp), Φ.q_move, Φ.q_context, Φ.q_raise,
    Φ.q_le Z⟩, Φ.q_sub, Φ.q_double⟩

theorem model_of_zero (C : LiouvilleClass) (Z : ZeroModel C.F) : ModelExists :=
  let ⟨Δ, hΔ⟩ := exists_towers C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem model (C : LiouvilleClass) : ModelExists :=
  let ⟨Z⟩ := zeroModel_exists C.F (C.homog _ C.mem)
  model_of_zero C Z

end AbcFoundations.Tiling
