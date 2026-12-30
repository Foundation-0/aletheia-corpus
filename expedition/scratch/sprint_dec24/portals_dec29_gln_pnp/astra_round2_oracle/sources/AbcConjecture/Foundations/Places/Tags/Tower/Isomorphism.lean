module

public import AbcConjecture.Foundations.Places.Tags.Tower.SpanCalculus

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.NormSys.Iso
open PP PP.Sub TagTower
universe u
variable {R : Type} [CommRing R] {N N' : NormSys.{u} R} (e : N.Iso N') {ι κ : Type} [Fintype ι] [Fintype κ]

def FiniteVolumeCorrespondence (A : N.toPP.Sub ι) (A' : N'.toPP.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem corr_pwo_pwo (φ : ℝ) : e.FiniteVolumeCorrespondence (N.shiftedStandardLattice φ ι) (N'.shiftedStandardLattice φ ι) :=
  ⟨piPowO_mem φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.o_mem ι⟩).trans (by rw [e.o]))⟩

theorem finiteVolumeCorrespondence_o : e.FiniteVolumeCorrespondence (N.o.pow ι) (N'.o.pow ι) := ⟨N.o_mem ι, congrArg Subtype.val (e.o ι)⟩

namespace FiniteVolumeCorrespondence
variable {e} {A B : N.toPP.Sub ι} {A' B' : N'.toPP.Sub ι} {C : N.toPP.Sub κ} {C' : N'.toPP.Sub κ}

theorem mem (h : e.FiniteVolumeCorrespondence A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem unique (h : e.FiniteVolumeCorrespondence A A') (h' : e.FiniteVolumeCorrespondence A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.FiniteVolumeCorrespondence A A') (hB : e.FiniteVolumeCorrespondence B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem vol (hA : e.FiniteVolumeCorrespondence A A') : N'.vol A' = N.vol A := by
  rw [NormSys.vol, NormSys.vol, hA.rel e.finiteVolumeCorrespondence_o, e.finiteVolumeCorrespondence_o.rel hA]

theorem mono (hA : e.FiniteVolumeCorrespondence A A') (hB : e.FiniteVolumeCorrespondence B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.rel_of_le h))

theorem sup (hA : e.FiniteVolumeCorrespondence A A') (hB : e.FiniteVolumeCorrespondence B B') : e.FiniteVolumeCorrespondence (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem inf_comap (t : Matrix κ ι R) (hA : e.FiniteVolumeCorrespondence A A') (hC : e.FiniteVolumeCorrespondence C C') :
    e.FiniteVolumeCorrespondence (A ⊓ C.comap t) (A' ⊓ C'.comap t) :=
  ⟨N.inf_comap_mem t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.inf_comap t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem oplus (hA : e.FiniteVolumeCorrespondence A A') (hC : e.FiniteVolumeCorrespondence C C') : e.FiniteVolumeCorrespondence (A.oplus C) (A'.oplus C') :=
  ⟨N.oplus_mem' _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.oplus ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : Onto t) (hA : e.FiniteVolumeCorrespondence A A') : e.FiniteVolumeCorrespondence (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := onto_iff.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem map_sup (t : Matrix κ ι R) (hA : e.FiniteVolumeCorrespondence A A') (hC : e.FiniteVolumeCorrespondence C C') :
    e.FiniteVolumeCorrespondence (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [map_fromCols, Sub.map_one] using (hA.oplus hC).map (onto_fromCols_one t)

theorem span_sup (v : Matrix ι κ R) {U : κ → N.toPP.Sub Unit} {U' : κ → N'.toPP.Sub Unit}
    (hU : ∀ i, e.FiniteVolumeCorrespondence (U i) (U' i)) (hA : e.FiniteVolumeCorrespondence A A') : e.FiniteVolumeCorrespondence (span v U ⊔ A) (span v U' ⊔ A') := by
  classical
  unfold span
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).map_sup _ ih

theorem shift (s : ℝ) (hA : e.FiniteVolumeCorrespondence A A') :
    e.FiniteVolumeCorrespondence (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.mem⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toPP.Sub Unit} {U' : T → N'.toPP.Sub Unit} (hU : ∀ a, e.FiniteVolumeCorrespondence (U a) (U' a))
    (x : FormalExpr R T ι) : e.FiniteVolumeCorrespondence (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | oplus _ _ h h' => exact h.oplus h'
  | map _ ht _ h => exact h.map ht
  | infComap t _ _ h h' => exact h.inf_comap t h'
end FiniteVolumeCorrespondence

theorem gen {T : Type} {U : T → N.toPP.Sub Unit} {U' : T → N'.toPP.Sub Unit} (hU : ∀ a, e.FiniteVolumeCorrespondence (U a) (U' a))
    (h : N.Gen U) : N'.Gen U' := by
  refine ⟨fun a => (hU a).mem, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.FiniteVolumeCorrespondence S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (FiniteVolumeCorrespondence.eval hU x), (FiniteVolumeCorrespondence.eval hU x).rel hS]⟩

end AbcFoundations.NormSys.Iso
