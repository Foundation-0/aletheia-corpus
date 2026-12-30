module

public import AbcConjecture.Foundations.HadamardValuedLattices.UltraproductMaps
import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.ConeRigidity
import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.Ultralimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R]
open HCone
theorem exists_grAlong_ultra (M : FiniteLengthSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : Act G M)
    (hV : ∀ g, a.fil g V = V) : ∃ (C : ℕ → M.FChain) (𝒰 : Ultrafilter ℕ) (N : FiniteLengthSystem.{u} R)
      (U : IsUltra 𝒰 (fun i => (C i).gr) N) (V' : N.F) (b : Act G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      IsGrAlong (U.degen fun i => (C i).degen) V V' ∧ (U.degen fun i => (C i).degen).DegenerationEquivariant a b ∧
      (∀ g, b.fil g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Fil.KeepsSub (powFiltration ι ((U.degen fun i => (C i).degen).fil V)) (powFiltration ι V')
        ((U.degen fun i => (C i).degen).gr ι S) := exists_grAlong_ultra_aux M V a hV
theorem IsUltra.opp_degen {M N : FiniteLengthSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteLengthSystem.{u} R}
    (U : IsUltra 𝒰 P N) (d : ∀ i, Degen M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), Fil.Opp ((d i).fil n) ((d i).fil n')) :
    Fil.Opp ((U.degen d).fil n) ((U.degen d).fil n') := by
  rw [Fil.Opp, U.degen_fil, U.degen_fil, ← ((U.toRkLat Unit).lim_box (IsUltra.uniformIntegrable_degeneration_fil d n) (IsUltra.uniformIntegrable_degeneration_fil d n')).2,
    (U.toRkLat Unit).lim_congr (y := fun _ => Fil.const 0) h, ((U.toRkLat Unit).lim_const 0).2, Fil.zero_def]
theorem exists_grAlong_act (M : FiniteLengthSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : Act G M)
    (hV : ∀ g, a.fil g V = V) : ∃ (N : FiniteLengthSystem.{u} R) (d : Degen M N) (V' : N.F) (b : Act G N),
      IsGrAlong d V V' ∧ d.DegenerationEquivariant a b ∧ (∀ g, b.fil g V' = V') ∧
      (∀ n n' : M.F, Fil.Opp n n' → Fil.Keeps n n' V → Fil.Opp (d.fil n) (d.fil n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Fil.KeepsSub (powFiltration ι (d.fil V)) (powFiltration ι V') (d.gr ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := exists_grAlong_ultra M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.opp_degen _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).opp_grFil h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.keepsSub_lattice.2.1, h.keepsSub_lattice.1, hk t]
def Act.triv (G : Type) [Group G] (M : FiniteLengthSystem.{u} R) : Act G M :=
  ⟨⟨fun _ => PP.Hom.id _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem exists_grAlong (M : FiniteLengthSystem.{u} R) (V : M.F) :
    ∃ (N : FiniteLengthSystem.{u} R) (d : Degen M N) (V' : N.F), IsGrAlong d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exists_grAlong_act M V (Act.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace IsGrAlong
variable {M N : FiniteLengthSystem.{u} R} {d : Degen M N} {V : M.F} {V' : N.F} (h : IsGrAlong d V V')
include h
theorem fil_box_smul (x : M.F) (t : ℝ≥0) : d.fil (x ⊞₂ t • V) = d.fil x ⊞₂ t • d.fil V := by
  rw [d.fil_box, d.fil_smul]
  rw [d.fil_smul, coneInner_smul_right, coneInner_smul_right, h.ip_eq]
theorem dist_eq_iInf (x y : M.F) : dist (d.fil x) (d.fil y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_ray_iInf V x y)
theorem rig {x y : M.F} (e : ip V (x ⊞₂ y) = ip V x + ip V y) : dist (d.fil x) (d.fil y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_box_of_inner_add (by simp only [coneInner_smul_left, e, mul_add])
  simp only [h.dist_eq_iInf, flat, ciInf_const]
end IsGrAlong
theorem FChain.rig {M : FiniteLengthSystem.{u} R} (C : M.FChain) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : ip V (x ⊞₂ y) = ip V x + ip V y) :
    ip (C.grFil x) (C.grFil y) = ip x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_box_of_inner_add (by simp only [coneInner_smul_left, e, mul_add])
  have ge := C.iInf_ray_le hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.degen.fil x) (C.degen.fil y) = dist x y :=
    le_antisymm (by simpa using C.degen.fil_lip.dist_le_mul x y) ge
  rw [← C.degen_fil, ← C.degen_fil, ip, ip, eq, C.degen.nrm_fil, C.degen.nrm_fil]
theorem dist_box_smul_of_inner_add {M : FiniteLengthSystem.{u} R} {V x y : M.F} (e : ip V (x ⊞₂ y) = ip V x + ip V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_box_of_inner_add (by simp only [coneInner_smul_left, e, mul_add])
end FiniteLengthSystem

end AbcFoundations
