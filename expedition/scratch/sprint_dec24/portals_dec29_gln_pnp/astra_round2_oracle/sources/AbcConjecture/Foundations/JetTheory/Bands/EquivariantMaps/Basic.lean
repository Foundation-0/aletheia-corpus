module

public import AbcConjecture.Foundations.JetTheory.Bands.Star

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.EquivariantMaps
open HCone Hadamard

variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : Act Γ M} {b : Act Γ N} (i : EquivariantHom a b)
theorem hom_isometry : Isometry i.fil := isometry_mapFiltration₃ _ _
theorem hom_dist (x y : M.F) : dist (i.fil x) (i.fil y) = dist x y := (hom_isometry i).dist_eq x y
theorem inner_equivariantHom_fil (x y : M.F) : ip (i.fil x) (i.fil y) = ip x y := inner_mapFiltration₂ _ _ x y
theorem hom_nrm (x : M.F) : nrm (i.fil x) = nrm x := norm_mapFiltration₂ _ _ x
theorem hom_box (x y : M.F) : i.fil (x ⊞₂ y) = i.fil x ⊞₂ i.fil y := mapFiltration_box₂ _ _ x y
theorem hom_smul (t : ℝ≥0) (x : M.F) : i.fil (t • x) = t • i.fil x := mapFiltration_smul₃ _ _ t x
theorem hom_mean (x : M.F) : (i.fil x).mean = x.mean := mean_mapFiltration₂ _ _ x
theorem fil_clip_eq_clip_fil (A : ℝ≥0) (x : M.F) : i.fil (x.clip A) = (i.fil x).clip A := mapFiltration_clip₂ _ _ A x
theorem hom_keeps {x y z : M.F} : Fil.Keeps (i.fil x) (i.fil y) (i.fil z) ↔ Fil.Keeps x y z := keeps_mapFiltration_iff _ _
theorem hom_tail (A : ℝ≥0) (x : M.F) : dist (i.fil x) ((i.fil x).clip A) = dist x (x.clip A) := by
  rw [← fil_clip_eq_clip_fil, hom_dist]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
theorem sR_hom (i : EquivariantHom a b) (z : OnePoint (ZMod p) → M.F) : sR (fun s => i.fil (z s)) = sR z := harderNarasimhanNorm_mapF _ _ z
theorem lineStar_mapEquivariant (i : EquivariantHom a b) (X : Member a) : (X.mapH i).lineStar = i.fil X.lineStar :=
  hInf_hom p _ _ _ i.hom (i.lg Unit)
theorem theta_mapEquivariant (i : EquivariantHom a b) (X : Member a) : (X.mapH i).theta = X.theta := by
  rw [Member.theta, lineStar_mapEquivariant, hom_nrm, Member.theta]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem opposite_V_mapEquivariant (i : EquivariantHom a b) (X : Member a) : (X.mapH i).V' = i.fil X.V' := (hom_box i _ _).symm

end AbcFoundations.JetTheory.EquivariantMaps
