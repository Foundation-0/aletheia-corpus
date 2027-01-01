import Foundations.OrdinaryLift

/-! The graph of the lifted map on a rank cut belongs to the
extension of the original ambient ground. -/
namespace UniversalDet.Foundations.Preserve
noncomputable section
open ZFSet Forcing Iteration
variable {M P R g : Z} {j : Z → Z} {η ζ α : Ord}

theorem lift_internal (b : Base M P R) (gen : Generic M P R g)
    (hη : η.toZFSet ∈ M) (hζ : ζ.toZFSet ∈ M)
    (s : SameOrder (rankIn M η) (rankIn M ζ) P R g j)
    (hj : graphOn (rankIn M η) j ∈ M) :
    ∃ l : Z → Z, graphOn (rankIn (extension M g) η) l ∈ extension M g ∧
      Elementary (fun _ => False) (rankIn (extension M g) η) (rankIn (extension M g) ζ) l ∧
      (∀ t ∈ rankIn M η, l (val g t) = val g (j t)) ∧
      (∀ a : Ord, a.toZFSet ∈ rankIn M η → l a.toZFSet = j a.toZFSet) := by
  have v := b.zf gen
  have left := ext_cut b gen s.src.model s.src.order.conditions s.src.order.order
  have right := ext_cut b gen s.dst.model s.dst.order.conditions s.dst.order.order
  have hs := b.ground gen (b.model.rank_mem hη)
  have ht := b.ground gen (b.model.rank_mem hζ)
  have hv : extension (rankIn M η) g ∈ extension M g := by
    rw [left]; exact v.rank_mem (b.ground gen hη)
  have hu : extension (rankIn M ζ) g ∈ extension M g := by
    rw [right]; exact v.rank_mem (b.ground gen hζ)
  have hg := b.generic_mem gen
  have gr := valuation_graph v s.src.model.trans (s.src.transitive g) hs hv hg
    (fun t k => (eval_extension _ _ _).mpr ⟨t,k,rfl⟩)
  have gr' := valuation_graph v s.dst.model.trans (s.dst.transitive g) ht hu hg
    (fun t k => (eval_extension _ _ _).mpr ⟨t,k,rfl⟩)
  obtain ⟨l,e,com,ord⟩ := s.lift
  rw [← left,← right]
  exact ⟨l,descend_graph v hs ht hv hu (b.ground gen hj) gr gr'
    (eval_extension _ _) e s.elem.1 com,e,com,ord⟩

theorem fixes (d : ModelsZF (rankIn M η)) (w : ModelsZF (rankIn M ζ))
    (e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j)
    (lt : α < η) (fix : ∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) :
    ∀ x ∈ M, x.rank < α → j x = x := by
  intro x
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    intro hx xr
    have xs := rankIn_iff.mpr ⟨hx,xr.trans lt⟩
    have r : (j x).rank = x.rank :=
      Ordinal.toZFSet_injective ((map_rank e d w xs).symm.trans (fix _ xr))
    ext z
    constructor
    · intro hz
      have l := (rank_lt_of_mem hz).trans_eq r
      have zm := low (w.trans _ (e.maps xs) hz)
      have zs := rankIn_iff.mpr ⟨zm,l.trans (xr.trans lt)⟩
      exact (e.mem zs xs).mpr (by rwa [ih z l zm (l.trans xr)])
    intro hz
    have zs := d.trans _ xs hz
    have l := rank_lt_of_mem hz
    have k := (e.mem zs xs).mp hz
    rwa [ih z l (low zs) (l.trans xr)] at k

end
end UniversalDet.Foundations.Preserve
