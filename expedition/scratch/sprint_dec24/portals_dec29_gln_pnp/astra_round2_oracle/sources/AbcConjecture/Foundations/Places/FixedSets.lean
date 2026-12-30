module

public import AbcConjecture.Foundations.HadamardValuedLattices
public import AbcConjecture.Foundations.Places.Groups
import AbcConjecture.Foundations.Places.FixedSets.Swap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard NameSwap
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [Hadamard X] [MulAction (GG Name) X] [IsIsometricSMul (GG Name) X]

abbrev stabilizerFixedSet (X : Type) [MulAction (GG Name) X] (Z : Var Name) : Set X := MulAction.fixedPoints (stab Z) X

omit [MetricSpace X] [Hadamard X] [IsIsometricSMul (GG Name) X] in
private theorem mem_fix {H : Subgroup (GG Name)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [Hadamard X] [IsIsometricSMul (GG Name) X] in
private theorem fix_anti {H H' : Subgroup (GG Name)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mem_fix.2 fun g hg => mem_fix.1 hp g (h hg)

private theorem cconv_fix (h : (MulAction.fixedPoints (GG Name) X).Nonempty) (H : Subgroup (GG Name)) :
    IsClosedConvexNonempty (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  cconv_fixed (h.imp fun _ hp g => hp g.1)

private theorem proj_smul_of_iff {K K' : Set X} (hK : IsClosedConvexNonempty K) (g : GG Name) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (map_proj (isometry_smul X g) hK p).symm

private theorem smul_proj_fix (h : (MulAction.fixedPoints (GG Name) X).Nonempty) {H : Subgroup (GG Name)}
    {s : GG Name} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← proj_smul_of_iff (K' := MulAction.fixedPoints H X) (cconv_fix h H) s, hp]
  intro y
  refine mem_fix.trans (.trans (forall₂_congr fun g hg => ?_) mem_fix.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [Hadamard X] in
private theorem dist_smul_le {g s : GG Name} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have near : dist (s • q) q ≤ 2 * dist q'' q := by
    have tri := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at tri
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have tri := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at tri
  linarith

private theorem proj_fix_keep_mem (h : (MulAction.fixedPoints (GG Name) X).Nonempty) {I I' : Finset Name} {p : X}
    (hp : p ∈ stabilizerFixedSet X (fine I')) :
    proj (⋂ S, MulAction.fixedPoints (keep I I' S) X) p ∈ stabilizerFixedSet X (fine (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (keep I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => cconv_fix h (keep I I' S)
  have lim := tendsto_proj_iInter cc (fun _ _ le => fix_anti (keep_mono le)) ne p
  have mem := Set.mem_iInter.1 (proj_mem (IsClosedConvexNonempty.iInter cc ne) p)
  refine mem_fix.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, keeps, comm, S', conj⟩ := exists_swap_conj S hg
  exact dist_smul_le (mem_fix.1 (mem S') _ conj) (smul_proj_fix h comm (mem_fix.1 hp s keeps))

theorem commuting_fix (h : (MulAction.fixedPoints (GG Name) X).Nonempty)
    (I I' : Finset Name) (p : X) (hp : p ∈ MulAction.fixedPoints (stab (fine I')) X) :
    proj (MulAction.fixedPoints (stab (fine I)) X) p =
      proj (MulAction.fixedPoints (stab (fine (I ∩ I'))) X) p := by
  have small : stabilizerFixedSet X (fine (I ∩ I')) ⊆ stabilizerFixedSet X (fine I) :=
    fix_anti (stab_mono (fine_anti Finset.inter_subset_left))
  have large : stabilizerFixedSet X (fine I) ⊆ ⋂ S, MulAction.fixedPoints (keep I I' S) X :=
    Set.subset_iInter fun S => fix_anti (keep_le S)
  have cc := IsClosedConvexNonempty.iInter (fun S => cconv_fix h (keep I I' S)) ((cconv_fix h _).ne.mono large)
  have mem := proj_fix_keep_mem (I := I) h hp
  rw [proj_eq_of_subset (cconv_fix h _) cc large (small mem),
    proj_eq_of_subset (cconv_fix h _) cc (small.trans large) mem]
theorem cconv_stabilizerFixedSet (h : (MulAction.fixedPoints (GG Name) X).Nonempty) (Z : Var Name) : IsClosedConvexNonempty (stabilizerFixedSet X Z) :=
  cconv_fix h _
omit [MetricSpace X] [Hadamard X] [IsIsometricSMul (GG Name) X] in
theorem stabilizerFixedSet_anti {Z Z' : Var Name} (h : Z ≤ Z') : stabilizerFixedSet X Z' ⊆ stabilizerFixedSet X Z := fix_anti (stab_mono h)
omit [MetricSpace X] [Hadamard X] [IsIsometricSMul (GG Name) X] in
theorem stabilizerFixedSet_empty : stabilizerFixedSet X (fine ∅) = MulAction.fixedPoints (GG Name) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem stabilizerFixedSet_inter (h : (MulAction.fixedPoints (GG Name) X).Nonempty) (I I' : Finset Name) :
    stabilizerFixedSet X (fine I) ∩ stabilizerFixedSet X (fine I') = stabilizerFixedSet X (fine (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (stabilizerFixedSet_anti (fine_anti Finset.inter_subset_left)) (stabilizerFixedSet_anti (fine_anti Finset.inter_subset_right)))
  rw [← proj_eq_self (cconv_stabilizerFixedSet h _) hp.1, commuting_fix h I I' p hp.2]
  exact proj_mem (cconv_stabilizerFixedSet h _) p
theorem dist_proj_stabilizerFixedSet_inter_sq_le (h : (MulAction.fixedPoints (GG Name) X).Nonempty) (I I' : Finset Name) (p : X) :
    dist p (proj (stabilizerFixedSet X (fine (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (stabilizerFixedSet X (fine I)) p) ^ 2 + dist p (proj (stabilizerFixedSet X (fine I')) p) ^ 2 :=
  efron_stein_inequality (K := fun I => stabilizerFixedSet X (fine I))
    ⟨fun _ => cconv_stabilizerFixedSet h _, stabilizerFixedSet_inter h,
      fun S T y hy => (commuting_fix h S T y hy).symm ▸ proj_mem (cconv_stabilizerFixedSet h _) y⟩ p I I'
theorem dist_proj_stabilizerFixedSet_le (h : (MulAction.fixedPoints (GG Name) X).Nonempty) (Z : Var Name) (p : X) (r : ℝ)
    (hr : ∀ g ∈ stab Z, dist (g • p) p ≤ r) : dist p (proj (stabilizerFixedSet X Z) p) ≤ r := by
  have : IsIsometricSMul (stab Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := exists_fixed (G := stab Z) p r fun g => hr g.1 g.2
  exact (dist_proj_le (cconv_stabilizerFixedSet h Z) p hy).trans (dist_comm y p ▸ hd)

end AbcFoundations
