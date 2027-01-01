import Foundations.MasterExistence
import UniversalDet.NoNewPlays

/-! The countable dense-list and total master properties used in
the preservation proof. Both follow from literal countable closure.
A second derivation from the club presentation is given separately. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

structure Total (M P R : Z) : Prop where
  lists : ∀ g, Generic M P R g → ∀ D ∈ M, ListDense P R D → ∃ q ∈ g, MeetsList P R D q
  masters : ∀ δ, IsSuccLimit δ → P.rank < δ →
    ∀ (s : OrdinaryTower M δ) (k : s.Index), ∀ p ∈ P, ∃ q, Master M P R (s.images k) q ∧
      relates ((s.images k).map R) q ((s.images k).map p)

theorem Total.closed (m : ModelsZFC M) (b : Base M P R) (cl : LiteralClosed M P R) :
    Total M P R :=
  ⟨fun _ gen _ => meet_list b (dc_zfc m) cl gen,
    fun _ lim lt s k _ => total_master m b cl lim lt s k⟩

theorem Total.old (h : Total M P R) (b : Base M P R) (gen : Generic M P R g) :
    OldPlays M (extension M g) := by
  intro X hx f hf
  obtain ⟨τ,hτ,eq⟩ := (eval_extension M g _).mp hf
  obtain ⟨t,ht⟩ := gen.nonempty
  have bound := b.model.product b.model.omega_mem hx
  have a := reads b gen ht hτ bound
  have hu := table_mem b (b.point (gen.cond _ ht)) hτ bound
  obtain ⟨r,hr,k⟩ := h.lists g gen _ (scan_mem b hx hu) (scan_dense b)
  let T := table M P R t τ (prod omegaZ X)
  have he : playZ f = (prod omegaZ X).sep (fun z => pair z r ∈ T) := by
    ext z
    rw [mem_sep]
    constructor
    · intro l
      refine ⟨(play_isFunc f).1 l,?_⟩
      obtain ⟨i,rfl⟩ := mem_range.mp l
      exact a.decision b gen hx f eq hr k i
    · rintro ⟨hz,l⟩
      rw [← eq]
      exact (a.truth _ hz).mpr ⟨r,hr,l⟩
  rw [he]
  exact (Expressible.link (α := Option (Fin 2)) none (some 0) (some 1)).sep b.model
    bound ![r,T] (by intro i; fin_cases i; exact b.point (gen.cond _ hr); exact hu)

end
end UniversalDet.Foundations.Persist
