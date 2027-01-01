import VerificationMaster.Law

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

open Limit

/-- Pull back the **particular** height, bound and tested subset to the
same elementary hull. The forcing and tower constructors themselves
are used only on the countable side. -/
theorem test (m : ModelsZFC M) (u : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (hy : Y ∈ M) (o : Y.IsOrdinal) (a : A ∈ M) (q : A ⊆ Y) :
    Decision M δ.toZFSet Y A ↔ GHCode.Canonical M A := by
  have hd := sc.2.1.1
  have sub : ({δ.toZFSet,Y,A} : Set Z) ⊆ (M : Set Z) := by
    rintro z (rfl|rfl|rfl)
    · exact hd
    · exact hy
    · exact a
  obtain ⟨W,π,e,f,_⟩ := map_in m.1.trans m.1.omega_mem sub
    (by exact (((Set.countable_singleton A).insert Y).insert δ.toZFSet)) (fun _ _ => False)
  obtain ⟨x,xw,z⟩ := f δ.toZFSet (by simp)
  obtain ⟨y,yw,rfl⟩ := f Y (by simp)
  obtain ⟨b,bw,rfl⟩ := f A (by simp)
  have w := Down.model e.elem e.left m.1 e.omega
  have wz : ModelsZFC W := ⟨w,(e.elem.choice w m.1).mpr m.2⟩
  have l := (CardinalCode.unbounded w m.1 e.elem).mpr u
  have xo := (e.ordinal xw).mpr (z.symm ▸ isOrdinal_toZFSet δ)
  obtain ⟨κ,rfl⟩ : ∃ κ : Ord, κ.toZFSet = x := ⟨_,xo.toZFSet_rank_eq⟩
  have ss := (CardinalCode.map w m.1 e.elem l xw).mpr (by rw [z,Ordinal.rank_toZFSet]; exact sc)
  have yo := (e.ordinal yw).mpr o
  have sr : b ⊆ y := fun _ h => (e.elem.mem (e.left _ bw h) yw).mpr
    (q ((e.elem.mem (e.left _ bw h) bw).mp h))
  have vals : InModel W ![omegaZ,κ.toZFSet,y,b] := by
    intro i; fin_cases i; exact w.omega_mem; exact xw; exact yw; exact bw
  have r : Code.Law W omegaZ κ.toZFSet y b ↔ Code.Law M (π omegaZ) (π κ.toZFSet) (π y) (π b) :=
    (Code.law_code 0 1 2 3).transfer e.elem e.left e.right _ vals
  rw [e.fix,z,Code.law_iff w xw,Code.law_iff m.1 hd,countable_test wz e.count l ss yw yo bw sr] at r
  exact r.symm.trans ((GHCode.canonical_code (0 : Fin 1)).transfer e.elem e.left e.right
    (fun _ => b) (fun _ => bw))

end
end VerificationMaster.GH
