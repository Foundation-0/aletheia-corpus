import UniversalDet.MeasureSurjection

/-!
# §8. Equality of the diagonal and its successor from ordinal agreement

The only ordinal agreement assumed is the forward inclusion in (8.2).
The reverse inclusion follows from the descending tower. The argument
also covers empty alphabets and the degenerate algebra on ordinal zero.
-/
namespace UniversalDet.Measure
noncomputable section
open ZFSet Search.Code Order
variable {K W A Y : Z} {S : Ord → Z} {g : Ord → Ord} {θ κ : Ord}
    {N : Z → Expanded} {L : Language}

theorem next_sub (d : DiagonalStage K S g θ κ W) : S (κ+1) ⊆ S κ := by
  obtain ⟨_,_,_,hζ,_,_,e,_⟩ := d.embeddings _ d.bound
  have k := (rankIn_iff.mp (e.elem.maps (e.ordinal e.src))).2
  exact (d.stages _ (k.trans hζ)).descend (lt_succ κ).le
    (succ_le_iff.mpr (e.src.trans e.moves))

theorem subsets (d : DiagonalStage K S g θ κ W) (b : Small.Canonical W N L)
    (idn : (N W).carrier = S (κ+1)) (lit : Measures W (N W).carrier)
    (eq : OrdinalEquality (S κ) (N W).carrier)
    (hy : Y ∈ (N W).carrier) (ha : A ∈ S κ) (s : A ⊆ Y) : A ∈ (N W).carrier := by
  by_cases ne : Y.Nonempty
  case neg =>
    have zero : A = ∅ := by
      ext x
      exact ⟨fun a => (ne ⟨x,s a⟩).elim,fun h => (notMem_empty x h).elim⟩
    rw [zero]
    exact b.zf.empty
  obtain ⟨C,hc,⟨α,hα,alg⟩,V,hv,v⟩ := b.surj Y hy ne
  have sub : (N W).carrier ⊆ S κ := idn.symm ▸ next_sub d
  have m := (d.stages κ d.bound).model _ le_rfl
  have dk := (d.stages κ d.bound).subset le_rfl
  obtain ⟨η,hη,ζ,hζ,E,q,e,hq⟩ := d.embeddings _
    (max_lt (max_lt (d.ranks (sub hc)) (d.ranks (sub hv)))
      (max_lt (d.ranks (sub hy)) (d.ranks ha)))
  obtain ⟨l,r⟩ := max_lt_iff.mp hη
  obtain ⟨padC,padV⟩ := max_lt_iff.mp l
  obtain ⟨padY,padA⟩ := max_lt_iff.mp r
  have k := (rankIn_iff.mp (e.elem.maps (e.ordinal e.src))).2
  have st := d.stages _ (k.trans hζ)
  have move {X : Z} (hx : X ∈ S κ) (hr : X.rank < η) : q X ∈ (N W).carrier :=
    idn.symm ▸ st.moving e le_rfl hx hr
  have cg := st.diagonalGraph e d.limit hq d.closed (e.src.trans e.moves).le (sub hc) padC
  have gC := recovered_graph e m b.zf sub d.inclusion dk d.old eq lit hα hc alg padC
    (move (sub hc) padC) cg
  have gY := forward_mem b.zf hy (move (sub hy) padY) hc (move (sub hc) padC) hv
    (move (sub hv) padV) gC
  have ax := rankIn_iff.mpr ⟨dk ha,padA⟩
  have yx := rankIn_iff.mpr ⟨dk (sub hy),padY⟩
  have cx := rankIn_iff.mpr ⟨dk (sub hc),padC⟩
  have vx := rankIn_iff.mpr ⟨dk (sub hv),padV⟩
  rw [forward_eq e.elem e.source e.target cx yx vx v] at gY
  exact preimage e.elem e.source b.zf yx ax s hy (move ha padA) gY

/-- Higher-type equality, conditional on (8.2) and the separately
listed Berkeley manuscript inputs. -/
theorem equal (d : DiagonalStage K S g θ κ W) (b : Small.Canonical W N L)
    (idn : (N W).carrier = S (κ+1)) (lit : Measures W (N W).carrier)
    (eq : OrdinalEquality (S κ) (N W).carrier) : S κ = (N W).carrier := by
  have m := (d.stages κ d.bound).model _ le_rfl
  ext x
  constructor
  · intro hx
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      have hr := b.zf.rank_mem (b.ordinals _ (d.inclusion (m.rankOrdinal hx))
        (isOrdinal_toZFSet _))
      exact subsets d b idn lit eq hr hx fun y hy =>
        rankIn_iff.mpr ⟨ih _ hy (m.trans _ hx hy),rank_lt_of_mem hy⟩
  · exact fun hx => next_sub d (idn ▸ hx)

end
end UniversalDet.Measure
