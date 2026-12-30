module

public import AbcConjecture.Foundations.JetTheory.IndependentCopies.Renamings
import AbcConjecture.Foundations.JetTheory.IndependentCopies.Mean

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory.FreshCopies
open Hadamard

variable {X : Type} [MulAction Ren X]

def FixOff (X : Type) [MulAction Ren X] (Q : Ren → Finset Name → Prop) (J : Finset Name) : Set X :=
  {y | ∀ (g : Ren) (I' : Finset Name), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem fixOff_mono (Q : Ren → Finset Name → Prop) : Monotone (FixOff X Q) :=
  fun _ _ hJ _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right hJ)

def ConjStable (Q : Ren → Finset Name → Prop) (A : Finset Name) : Prop :=
  ∀ (σ g : Ren) (S I' I'' : Finset Name), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_eq_of_conj {σ g : Ren} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem exchange_smul_mem_fixOff {Q : Ren → Finset Name → Prop} {A J J' : Finset Name} (hQ : ConjStable Q A) {σ : Ren}
    (hσ : ExchangesNames σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ FixOff X Q J) : σ • y ∈ FixOff X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', hJ, hB⟩ := exchange_conj_renaming hσ hg
  exact smul_eq_of_conj (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (hJ hd))

variable [MetricSpace X] [Hadamard X] [IsIsometricSMul Ren X]

theorem cconv_fixOff {o : X} (ho : ∀ g : Ren, g • o = o) (Q : Ren → Finset Name → Prop) (J : Finset Name) :
    IsClosedConvexNonempty (FixOff X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [FixOff, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [smul_geo g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem proj_fixOff {o : X} (ho : ∀ g : Ren, g • o = o) {Q : Ren → Finset Name → Prop} {A : Finset Name}
    (hQ : ConjStable Q A) {u : X}
    (hu : ∀ (g : Ren) (I' : Finset Name), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset Name} (hJ : Disjoint J A) : proj (FixOff X Q J) u = proj (FixOff X Q ∅) u := by
  have cc := cconv_fixOff ho Q
  let D : Set X := ⋃ J : Finset Name, FixOff X Q (J \ A)
  have hD : IsClosedConvexNonempty (closure D) :=
    (tendsto_proj_iUnion (fun J => cc (J \ A))
      (fun _ _ h => fixOff_mono Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → FixOff X Q J ⊆ D := fun J hJ =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint hJ])
  have fixed : proj (closure D) u ∈ FixOff X Q ∅ := fun g I' q hg _ => by
    refine proj_closure_mem (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', fresh, hσ⟩ := exists_exchange_disjoint (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at fresh
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, fresh.2.1.symm⟩
    have mem := exchange_smul_mem_fixOff hQ hσ hA hy
    refine ⟨σ • y, sub J' fresh.2.1 mem, mem g I' q hg fresh.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have same : ∀ J, Disjoint J A → proj (FixOff X Q J) u = proj (closure D) u := fun J hJ =>
    proj_eq_of_subset (cc J) hD ((sub J hJ).trans subset_closure) (fixOff_mono Q (Finset.empty_subset J) fixed)
  rw [same J hJ, same ∅ (Finset.disjoint_empty_left A)]

end AbcFoundations.JetTheory.FreshCopies
