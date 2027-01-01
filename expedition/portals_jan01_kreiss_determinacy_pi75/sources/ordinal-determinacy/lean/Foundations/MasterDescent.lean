import Foundations.DescentValues

/-! Recover any subset whose membership is decided below one
condition. Apply this in a tower target to rule out new sets with a
common image. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {S T H : Z} {α : Ord}

theorem fixed_value (b : Base M P R) (cnt : (M : Set Z).Countable)
    (ht : IsTop P R t) (hx : X ∈ M) (hs : S ∈ M) (hp : p ∈ P)
    (w : ∀ g, Generic M P R g → p ∈ g → val g S = X ∩ T) : X ∩ T ∈ M := by
  obtain ⟨E,hE,e⟩ := table_exists b ht hs hx
  have eq : X ∩ T = X.sep (fun z => pair p z ∈ E) := by
    ext x
    rw [mem_sep]
    constructor
    · intro h
      have k := (mem_inter.mp h).1
      refine ⟨k,e.complete b cnt ht hs hx hp k ?_⟩
      intro g gen ph
      rwa [w g gen ph]
    rintro ⟨k,l⟩
    obtain ⟨g,gen,ph⟩ := b.through cnt hp
    rw [← w g gen ph]
    exact e.sound b ht hs hx gen ph k l
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  rw [eq]
  exact c.sep b.model hx ![p,E] (by intro i; fin_cases i; exact b.point hp; exact hE)

theorem contradiction (b : Board M Y δ M) (k : b.tower.Index)
    (a : Base M P R) (ht : IsTop P R t) (cl : Total M P R)
    (small : P.rank < δ) (hp : p ∈ P)
    (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (hx : X ∈ M) (o : X.IsOrdinal) (e : (b.tower.images k).map X = α.toZFSet)
    (ha : α.toZFSet ∈ M) (cat : Catalog b α H)
    (ub : ∀ i, α.toZFSet ∈ (b.tower.images i).map Y)
    (hs : S ∈ M)
    (w : ∀ g, Generic M P R g → p ∈ g →
      Novel (extension M g) (val g S) (val g T) ![X,X.powerset ∩ M,omegaZ,Y,H]) :
    False := by
  let j := b.tower.images k
  have n := target_model b.model j
  have base := map_base a j n.1
  have cnt : (j.target : Set Z).Countable :=
    (extension_countable b.count (b.tower.filters k)).mono (fun _ h => b.tower.target k h)
  obtain ⟨q,mq,r⟩ := cl.masters δ b.limit small b.tower k _ hp
  let G := pull P R j q
  have gg := ground_generic a n.1 mq
  have report := w G gg (mem_sep.mpr ⟨hp,r⟩)
  have mem := (eval_extension M G _).mpr ⟨_,hs,rfl⟩
  have forced : ∀ h, Generic j.target (j.map P) (j.map R) h → q ∈ h →
      val h (j.map S) = j.map X ∩ val G T ∧ val h (j.map S) ∉ j.target := by
    intro h gen qh
    obtain ⟨l,d,_,ev⟩ := master_image b.model a cl b.limit b.tower k mq gen qh
    obtain ⟨sub,fresh⟩ := d.novel hx mem (fun _ h => report.1 _ h) report.2.1
    rw [show val h (j.map S) = l.map (val G S) from (ev _ hs).symm]
    refine ⟨?_,fresh⟩
    ext x
    rw [mem_inter]
    have read (h : x ∈ j.map X) : x ∈ l.map (val G S) ↔ x ∈ val G T := by
      have ox := (maps_ordinal j.elem b.ground.trans j.trans hx o).mem h
      change j.map X = α.toZFSet at e
      rw [e,← ox.toZFSet_rank_eq] at h
      rw [← ox.toZFSet_rank_eq]
      exact d.agree b hd reps ha cat ub mem report.2.2 (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
    exact ⟨fun h => ⟨sub h,(read (sub h)).mp h⟩,fun h => (read h.1).mpr h.2⟩
  have old := fixed_value (T := val G T) base cnt (transfer_top a j ht) (j.elem.maps hx)
    (j.elem.maps hs) mq.1 (fun h gen qh => (forced h gen qh).1)
  obtain ⟨h,gen,qh⟩ := base.through cnt mq.1
  exact (forced h gen qh).2 ((forced h gen qh).1.symm ▸ old)

end
end UniversalDet.Foundations.Persist
