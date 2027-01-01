import Foundations.TowerReconstruct

/-! Code a given sequence of target elements by a sequence of
representatives chosen inside the extension, all on a single roster. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Foundation
namespace Founded
variable (w : Founded M κ g) {v : ℕ → Z}

theorem bounds_sequence (hv : seqZ v ∈ extension M g) (k : ∀ i, v i ∈ w.target) :
    ∃ B ∈ M, B.IsTransitive ∧ B.Nonempty ∧ ∀ i, v i ∈ w.map B := by
  have m := w.model.1
  have h := old_ordinal w.forcing ((w.forcing.zf w.gen).rankOrdinal hv)
  have le : (seqZ v).rank ≤ (w.map (seqZ v).rank.toZFSet).rank := Sealing.floor m w.image h
  have l (i) : (v i).rank < (seqZ v).rank := by
    have p := (seqZ_apply v i (v i)).mpr rfl
    have q : ({natZ i,v i} : Z) ∈ pair (natZ i) (v i) := by simp [pair]
    exact ((rank_lt_of_mem (show v i ∈ ({natZ i,v i} : Z) by simp)).trans
      (rank_lt_of_mem q)).trans (rank_lt_of_mem p)
  refine ⟨_,m.rank_mem h,rankIn_trans m.trans _,?_,?_⟩
  · exact ⟨_,rankIn_iff.mpr ⟨m.empty,by
      simpa only [rank_empty] using (show (0 : Ord) ≤ (v 0).rank from bot_le).trans_lt (l 0)⟩⟩
  intro i
  rw [map_rankIn w.elem m w.trans h]
  exact rankIn_iff.mpr ⟨k i,(l i).trans_le le⟩

theorem from_bound (hb : B ∈ M) (n : B.Nonempty) (hx : x ∈ w.map B) :
    ∃ f : Rep M κ, f.Into B ∧ w.value f = x := by
  have m := w.model.1
  rw [w.map_eq hb] at hx
  obtain ⟨l,k,rfl⟩ := w.value_iff.mp hx
  obtain ⟨f,r,h⟩ := l.bounded m hb n
  refine ⟨_,r,w.same (Event.mono k ?_)⟩
  intro a ha t
  rw [Rep.get_const _ _ _ ha] at t
  exact h _ ha t

def numbering (W S R F : Z) :=
  filterPairs (prod omegaZ S) fun i p => ∃ x ∈ W, pair i x ∈ F ∧ Label W S R p x

theorem numbering_mem (m : ModelsZF W) (hs : S ∈ W) (hr : R ∈ W) (hf : F ∈ W) :
    numbering W S R F ∈ W := by
  have h : InModel W ![S,R,F] := by intro i; fin_cases i; exact hs; exact hr; exact hf
  let j := fun i : Fin 3 => some (some (some i))
  apply table_mem m (m.product m.omega_mem hs) _ h _
    (fun V u => ∃ x ∈ V, pair (u (some none)) x ∈ u (j 2) ∧ Label V (u (j 0)) (u (j 1)) (u none) x)
  · unfold Foundation.Label Foundation.Labels
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem pick_codes (hv : seqZ v ∈ extension M g)
    (hb : B ∈ M) (t : B.IsTransitive) (n : B.Nonempty) (l : ∀ i, v i ∈ w.map B) :
    ∃ F ∈ extension M g, IsFunc omegaZ (roster M κ B) F ∧
      ∀ i : ℕ, ∃ f : Rep M κ, f.Into B ∧ pair (natZ i) f.code ∈ F ∧ w.value f = v i := by
  have m := w.model.1
  have d := w.forcing.zfc w.gen w.model.2
  have s := w.forcing.ground w.gen (roster_mem m w.card hb)
  have r := numbering_mem d.1 s (w.toRun.diagram_mem hb) hv
  obtain ⟨F,hf,fn,z⟩ := Omega.select d d.1.omega_mem s r (by
    intro i hi
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    obtain ⟨f,q,e⟩ := w.from_bound hb n (l i)
    obtain ⟨a,b⟩ := w.label hb t n q
    have h := q.mem m w.card
    exact ⟨_,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,h⟩,_,a,
      (seqZ_apply _ _ _).mpr e.symm,b⟩⟩)
  refine ⟨_,hf,fn,?_⟩
  intro i
  obtain ⟨x,hx,_⟩ := fn.2 _ (natZ_in_omega i)
  have h := (pair_mem_prod.mp (fn.1 hx)).2
  obtain ⟨f,rfl,q⟩ := roster_rep m h
  obtain ⟨_,y,hy,e,b⟩ := pair_filterPairs.mp (z hx)
  obtain ⟨a,c⟩ := w.label hb t n q
  exact ⟨_,q,hx,(Label.unique d.1 h a hy c b).trans ((seqZ_apply v i y).mp e).symm⟩

end Founded
end
end UniversalDet.Foundations.Tower
