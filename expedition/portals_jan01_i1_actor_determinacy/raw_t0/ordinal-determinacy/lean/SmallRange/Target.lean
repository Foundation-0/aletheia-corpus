import SmallRange.Los

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

namespace Frame
variable (w : Frame M I K U)
include w

theorem ordinal (d : x ∈ M) (h : x.IsOrdinal) : (w.up x).IsOrdinal := by
  have r : Expressible fun _ (v : Fin 1 → Z) => Listing.OrdinalTest (v 0) := by
    unfold Listing.OrdinalTest
    firstOrder
  exact Listing.ordinal_iff.mp ((r.transfer w.elem w.model.trans w.trans
    (fun _ => x) (fun _ => d)).mp (Listing.ordinal_iff.mpr h))

theorem grows (d : x ∈ M) (h : x.IsOrdinal) : x ⊆ w.up x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro y e
    have v := w.model.trans _ d e
    have l := w.ordinal v (h.mem e)
    rcases Arena.compare (h.mem e) l with i|i|i
    · exact (w.ordinal d h).isTransitive _ ((w.elem.mem v d).mp e) i
    · exact i.symm ▸ (w.elem.mem v d).mp e
    exact (ZFSet.mem_irrefl _ (ih _ e v (h.mem e) i)).elim

theorem height (h : x.IsOrdinal) : x ∈ w.target ↔ x ∈ M := by
  refine ⟨fun h => (mem_sep.mp h).1,fun d => ?_⟩
  have s := w.grows d h
  have u := w.elem.maps d
  rcases Arena.compare h (w.ordinal d h) with a|a|a
  · exact w.trans _ u a
  · exact a.symm ▸ u
  exact (ZFSet.mem_irrefl _ (s a)).elim

theorem world : ModelsZFC w.target := by
  have o : omegaZ ∈ w.target :=
    (w.height (isOrdinal_toZFSet Ordinal.omega0)).mpr w.model.omega_mem
  have m := w.elem.zf_up w.model w.trans o
  exact ⟨m,(w.elem.choice w.model m).mp w.zfc.2⟩

theorem full : Frame M I ∅ U := ⟨w.zfc,w.law,.inl rfl⟩

omit w in
theorem lift (f : Rep M I K F) : Rep M I ∅ F :=
  ⟨f.old,f.fn,.inl rfl⟩

theorem belongs (f : Rep M I K F) (a : X ∈ M) :
    w.valueOf F ∈ w.up X ↔ AE U fun i => ev F i ∈ X :=
  ((w.node f).mem w (w.node (w.constant a))).trans
    (AE.congr w.law fun _ h => by rw [at_con h])

theorem member (a : X ∈ M) :
    y ∈ w.up X ↔ ∃ F ∈ rows M I K X, w.valueOf F = y := by
  constructor
  · intro l
    obtain ⟨F,f,rfl⟩ := w.target_iff.mp (w.trans _ (w.elem.maps a) l)
    obtain ⟨_,_,i⟩ := ((w.belongs f a).mp l).get w.law
    obtain ⟨G,g,h⟩ := w.pad f a i ((w.belongs f a).mp l)
    exact ⟨G,g,(w.node (row_rep w.model a g)).agree w (w.node f) (h.symm w)⟩
  rintro ⟨F,f,rfl⟩
  exact (w.belongs (row_rep w.model a f) a).mpr (.of_all w.law (fun _ h => row_at f h))

theorem preserves_sub (a : X ∈ M) (b : Y ∈ M) (s : X ⊆ Y) : w.up X ⊆ w.up Y := by
  intro z t
  obtain ⟨F,f,rfl⟩ := (w.member a).mp t
  exact (w.member b).mpr ⟨_,as_row (row_rep w.model a f) (fun _ l => s (row_at f l)),rfl⟩
end Frame

end
end VerificationMaster.SmallRange
