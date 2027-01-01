import Foundations.DescentReports

/-! A named value satisfying the club tests has the same image in
every target generic extending one master. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {S T H : Z} {α β : Ord} {s : OrdinaryTower M δ} {k : s.Index} {l : Image V}
  {f : Probe M Y δ}

theorem Lift.chosen (d : Lift s k l) (hy : Y ∈ M) (hf : f.Visible M) (hs : S ∈ V)
    (e : Represents s f.support f.graph β.toZFSet) (yes : Bool)
    (h : Chosen yes V omegaZ Y (label f) S) : sign yes β.toZFSet (l.map S) := by
  obtain ⟨U,_,F,_,eq,C,hc,c,w⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  have seed := d.club f.inside f.small ((ClubCode.club d.model (d.sub f.inside) hc).mp c)
  have code : Expressible (fun _ (v : Fin 4 → Z) => ∀ a ∈ v 0,
      ∃ x ∈ v 1, pair a x ∈ v 2 ∧ sign yes x (v 3)) := by
    cases yes <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  obtain ⟨x,_,t,z⟩ := (code.transfer l.elem d.model.trans l.trans ![C,Y,f.graph,S] (by
    intro i; fin_cases i; exact hc; exact d.sub hy; exact d.sub hf; exact hs)).mp w _ seed
  have fn := d.fn f.inside hy (d.sub hf) f.fn
  obtain rfl := (fn.2 _ (d.domain f.inside f.small)).unique (d.entry hf e) t
  exact z

theorem Lift.agree (b : Board M Y δ M) {k : b.tower.Index} (d : Lift b.tower k l)
    (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower) (ha : α.toZFSet ∈ M)
    (cat : Catalog b α H) (ub : ∀ i, α.toZFSet ∈ (b.tower.images i).map Y)
    (hs : S ∈ V) (r : Reports V omegaZ Y H S T)
    (lt : β < α) : β.toZFSet ∈ l.map S ↔ β.toZFSet ∈ T := by
  have bound : ∀ i, β.toZFSet ∈ (b.tower.images i).map Y := by
    intro i
    let j := b.tower.images i
    have o := maps_ordinal j.elem b.ground.trans j.trans b.bound b.ordinal
    exact o.isTransitive _ (ub i) (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨u,hu,e,z⟩ := cat.covers b hd reps ha lt bound
  have a := d.sub (b.ground.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  have w := r _ a _ (d.sub (b.ground.ordered u.inside hu)) z
  have h := d.chosen b.bound hu hs ((b.rep_iff hu).mp e)
  exact ⟨fun k => Classical.byContradiction (fun n =>
    (show β.toZFSet ∉ l.map S from h false (w.2 n)) k),fun k => h true (w.1 k)⟩

theorem map_power (m : ModelsZF M) (j : Image M) (hx : X ∈ M) :
    j.map (X.powerset ∩ M) = (j.map X).powerset ∩ j.target := by
  have code : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ a ∈ W, a ∈ v 1 ↔ ∀ x ∈ a, x ∈ v 0) := by firstOrder
  have w : ∀ a ∈ M, a ∈ X.powerset ∩ M ↔ ∀ x ∈ a, x ∈ X :=
    fun a ha => ⟨fun h _ e => mem_powerset.mp (mem_inter.mp h).1 e,
      fun h => mem_inter.mpr ⟨mem_powerset.mpr (fun {_} => h _),ha⟩⟩
  have hp := m.power _ hx
  have e := (code.transfer j.elem m.trans j.trans ![X,X.powerset ∩ M] (by
    intro i; fin_cases i; exact hx; exact hp)).mp w
  ext a
  rw [mem_inter,mem_powerset]
  constructor
  · intro h
    have t := j.trans _ (j.elem.maps hp) h
    exact ⟨fun _ u => (e a t).mp h _ u,t⟩
  exact fun h => (e a h.2).mpr (fun _ k => h.1 k)

theorem Lift.novel (d : Lift s k l) (hx : X ∈ M)
    (hs : S ∈ V) (u : S ⊆ X) (h : S ∉ X.powerset ∩ M) :
    l.map S ⊆ (s.images k).map X ∧ l.map S ∉ (s.images k).target := by
  have a := map_subset d.model l hs (d.sub hx) u
  rw [d.fix _ hx] at a
  refine ⟨a,fun k => h ((l.elem.mem hs (d.sub (s.base.model.power _ hx))).mpr ?_)⟩
  rw [d.fix _ (s.base.model.power _ hx),map_power s.base.model _ hx]
  exact mem_inter.mpr ⟨mem_powerset.mpr a,k⟩

end
end UniversalDet.Foundations.Persist
