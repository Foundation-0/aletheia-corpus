/- Reading edition
If isometric renamings of complete CAT(0) X fix o, Q is conjugation-stable and u is
fixed off A, swaps make proj (fixedOutside X Q J) u match the ∅ case if J ∩ A = ∅.
-/

module

public import P.PrimeCoordinates.R.RenamingSupportsAndConjugation
import P.PrimeCoordinates.D.DisjointSupportBarycenterConvergence

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
open CompleteCATZeroSpace

variable {X : Type} [MulAction RenamingGroup X]

def fixedOutside (X : Type) [MulAction RenamingGroup X] (Q : RenamingGroup → Finset CoordSlot → Prop) (J : Finset CoordSlot) : Set X :=
  {y | ∀ (g : RenamingGroup) (I' : Finset CoordSlot), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem fixedOutside_mono (Q : RenamingGroup → Finset CoordSlot → Prop) : Monotone (fixedOutside X Q) :=
  fun _ _ hSub _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right hSub)

def ConjugationStableOff (Q : RenamingGroup → Finset CoordSlot → Prop) (A : Finset CoordSlot) : Prop :=
  ∀ (σ g : RenamingGroup) (S I' I'' : Finset CoordSlot), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixed_of_conj_fixed {σ g : RenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem swap_smul_mem_fixedOutside {Q : RenamingGroup → Finset CoordSlot → Prop} {A J J' : Finset CoordSlot}
    (hQ : ConjugationStableOff Q A) {σ : RenamingGroup}
    (hσ : isInvolutiveSwap σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ fixedOutside X Q J) : σ • y ∈ fixedOutside X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', hDisjConj, hB⟩ := exists_conj_support_of_swap hσ hg
  exact smul_fixed_of_conj_fixed (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (hDisjConj hd))

variable [MetricSpace X] [CompleteCATZeroSpace X] [IsIsometricSMul RenamingGroup X]

theorem fixedOutside_closed_convex_nonempty {o : X} (ho : ∀ g : RenamingGroup, g • o = o) (Q : RenamingGroup →
    Finset CoordSlot → Prop) (J : Finset CoordSlot) :
    NonemptyClosedConvexSet (fixedOutside X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [fixedOutside, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [smul_geodesic g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem proj_fixedOutside_eq_proj_empty {o : X} (ho : ∀ g : RenamingGroup, g • o = o) {Q : RenamingGroup →
    Finset CoordSlot → Prop} {A : Finset CoordSlot}
    (hQ : ConjugationStableOff Q A) {u : X}
    (hu : ∀ (g : RenamingGroup) (I' : Finset CoordSlot), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset CoordSlot} (hDisjJA : Disjoint J A) : proj (fixedOutside X Q J) u = proj (fixedOutside X Q ∅) u := by
  have cc := fixedOutside_closed_convex_nonempty ho Q
  let D : Set X := ⋃ J : Finset CoordSlot, fixedOutside X Q (J \ A)
  have hD : NonemptyClosedConvexSet (closure D) :=
    (closedConvex_and_tendsto_proj_closure_iUnion (fun J => cc (J \ A))
      (fun _ _ h => fixedOutside_mono Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → fixedOutside X Q J ⊆ D := fun J hDisjJA =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint hDisjJA])
  have fixed : proj (closure D) u ∈ fixedOutside X Q ∅ := fun g I' q hg _ => by
    refine proj_closure_mem_of_dist_le (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', hJPrimeSpec, hσ⟩ := exists_involutive_swap_disjoint (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hJPrimeSpec
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hJPrimeSpec.2.1.symm⟩
    have mem := swap_smul_mem_fixedOutside hQ hσ hA hy
    refine ⟨σ • y, sub J' hJPrimeSpec.2.1 mem, mem g I' q hg hJPrimeSpec.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have hProjEq : ∀ J, Disjoint J A → proj (fixedOutside X Q J) u = proj (closure D) u := fun J hDisjJA =>
    proj_eq_of_subset_of_proj_mem (cc J) hD ((sub J hDisjJA).trans subset_closure) (fixedOutside_mono Q (Finset.empty_subset J) fixed)
  rw [hProjEq J hDisjJA, hProjEq ∅ (Finset.disjoint_empty_left A)]

end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
