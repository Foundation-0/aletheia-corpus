import Foundations.CardinalTruth

/-! Uniformity through elementary maps. The target only has to
satisfy ZF. Unbounded supercompacts in it follow by transfer. -/
namespace UniversalDet.Foundations.CardinalCode
noncomputable section
open ZFSet Search.Code.Listing
variable {M N : Z} {δ : Ord} {j : Z → Z} {S : Z → Prop}

def Many (M : Z) : Prop :=
  ∀ a ∈ M, OrdinalTest a → ∃ d ∈ M, a ∈ d ∧ Test M d

theorem many_code : Expressible (fun W (_ : Fin 0 → Z) => Many W) := by
  unfold Many
  apply Expressible.univ
  apply Expressible.impl
  · unfold OrdinalTest; firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply code

theorem many (m : ModelsZF M) : Many M ↔ UnboundedSupercompacts M := by
  constructor
  · intro h a ha
    obtain ⟨d,hd,k,t⟩ := h _ ha (ordinal_iff.mpr (isOrdinal_toZFSet a))
    obtain ⟨δ,rfl⟩ : ∃ δ : Ord, δ.toZFSet = d := ⟨_,(ordinal_iff.mp t.1).toZFSet_rank_eq⟩
    exact ⟨δ,Ordinal.toZFSet_mem_toZFSet_iff.mp k,sound m hd t⟩
  intro sc a ha o
  have eq := (ordinal_iff.mp o).toZFSet_rank_eq
  obtain ⟨δ,h,k⟩ := sc a.rank (eq.symm ▸ ha)
  exact ⟨_,k.2.1.1,eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h,complete m sc k⟩

theorem unbounded (m : ModelsZF M) (n : ModelsZF N) (e : Elementary S M N j) :
    UnboundedSupercompacts M ↔ UnboundedSupercompacts N :=
  (many m).symm.trans ((many_code.transfer e m.trans n.trans Fin.elim0
    (fun i => i.elim0)).trans (many n))

theorem map (m : ModelsZF M) (n : ModelsZF N) (e : Elementary S M N j)
    (sc : UnboundedSupercompacts M) (hd : δ.toZFSet ∈ M) :
    SupercompactIn M δ ↔ SupercompactIn N (j δ.toZFSet).rank := by
  have ord := Iteration.maps_ordinal e m.trans n.trans hd (isOrdinal_toZFSet δ)
  have k : Test M δ.toZFSet ↔ Test N (j δ.toZFSet) :=
    (code (0 : Fin 1)).transfer e m.trans n.trans (fun _ => _) (fun _ => hd)
  have h := iff_supercompact n ((unbounded m n e).mp sc)
    (δ := (j δ.toZFSet).rank) (ord.toZFSet_rank_eq.symm ▸ e.maps hd)
  rw [ord.toZFSet_rank_eq] at h
  exact (iff_supercompact m sc hd).symm.trans (k.trans h)

end
end UniversalDet.Foundations.CardinalCode
