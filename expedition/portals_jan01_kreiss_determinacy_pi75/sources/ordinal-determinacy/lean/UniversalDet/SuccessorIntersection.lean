import UniversalDet.SuccessorProduct

/-!
# Ground intersection for two restorations

The key lemma is local. If g is generic for the same bounded order
over both M ⊆ W and τ is an M-name for a subset of a fixed M-set T,
then val g τ ∈ W implies val g τ ∈ M. Decide in W whether a point
outside the true value can be forced in. The negative decision gives
a definition over M from a single condition and the ground table.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {D U G H P R A S t W T g n X : Z} {s : Presentation}
local notation "P₂" => ZFSet.pair

theorem intersection (b : Base D A S) (ht : IsTop A S t)
    (m : ModelsZF W) (sub : D ⊆ W) (gen : Generic W A S g)
    (hn : n ∈ D) (hT : T ∈ D) (inside : val g n ⊆ T)
    (mem : val g n ∈ W) : val g n ∈ D := by
  let Y := Rows D A S t T n
  have hy : Y ∈ D := rows_mem b ht hT hn
  let E := A.sep fun q => ∃ x ∈ T, x ∉ val g n ∧ P₂ q x ∈ Y
  have he : E ∈ W := by
    have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
        ∃ x ∈ v (some 0), x ∉ v (some 1) ∧ P₂ (v none) x ∈ v (some 2)) := by firstOrder
    exact code.sep m (sub b.order.conditions) ![T,val g n,Y] (by
      intro i; fin_cases i; exact sub hT; exact mem; exact sub hy)
  have k := generic_restrict sub gen
  rcases (base_up b m sub).decide gen he with ⟨q,hq,e⟩|⟨p,hp,d⟩
  · obtain ⟨x,hx,no,row⟩ := (mem_sep.mp e).2
    exact (no ((read_rows b ht hT hn k hx).mpr ⟨q,hq,row⟩)).elim
  have eq : val g n = T.sep fun x => ∃ q ∈ A, relates S q p ∧ P₂ q x ∈ Y := by
    ext x
    rw [mem_sep]
    constructor
    · intro hx
      have l := inside hx
      obtain ⟨r,hr,row⟩ := (read_rows b ht hT hn k l).mp hx
      obtain ⟨q,hq,qp,qr⟩ := gen.directed _ hp _ hr
      have force := b.monotone qr ((row_iff b ht hT (k.cond _ hr) l).mp row)
      exact ⟨l,_,k.cond _ hq,qp,(row_iff b ht hT (k.cond _ hq) l).mpr force⟩
    rintro ⟨hx,q,hq,qp,row⟩
    by_contra no
    exact d ⟨q,mem_sep.mpr ⟨hq,x,hx,no,row⟩,qp⟩
  rw [eq]
  have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ q ∈ v (some 0), relates (v (some 2)) q (v (some 1)) ∧
        P₂ q (v none) ∈ v (some 3)) := by unfold relates; firstOrder
  exact code.sep b.model hT ![A,p,S,Y] (by
    intro i; fin_cases i
    · exact b.order.conditions
    · exact b.point (k.cond _ hp)
    · exact b.order.order
    · exact hy)

theorem shared (u : Presented s U D G P R) (v : Presented s U D H P R)
    (c : CofinalCuts s D G P R) (d : CofinalCuts s D H P R)
    (across : Across s D P R G H) (hT : T ∈ D) (inside : X ⊆ T)
    (left : X ∈ extension D G) (right : X ∈ extension D H) : X ∈ D := by
  obtain ⟨b,A,S,t,h,hx⟩ := bounded_name v d right
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  exact intersection ⟨u.union.model,h.base⟩ h.top (u.model c).1 u.sub
    (across _ _ _ _ h) hn hT inside left

theorem shared_ord (u : Presented s U D G P R) (v : Presented s U D H P R)
    (c : CofinalCuts s D G P R) (d : CofinalCuts s D H P R)
    (across : Across s D P R G H) (left : Small.OrdSet (extension D G) X)
    (right : X ∈ extension D H) : X ∈ D := by
  refine shared u v c d across (u.ordinals ((u.model c).1.rankOrdinal left.1)) ?_ left.1 right
  intro x hx
  exact (left.2 x hx).toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem hx)

end
end UniversalDet.Successor
