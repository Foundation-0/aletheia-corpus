import UniversalDet.LimitHierarchy

/-!
# Collecting the true earlier values by Replacement

One fixed formula collects their graph. A second collects their
internal power sets. This suffices for arbitrary set-sized ordinals in M.
-/
namespace UniversalDet
open ZFSet
noncomputable section
variable {M : Z} {i j : Ord}

namespace Limit.Hierarchy

def Built (M : Z) (i : Ord) : Prop :=
  rankIn M i ∈ M ∧ Value M i.toZFSet (rankIn M i)

theorem collect (m : ModelsZF M) (hi : i.toZFSet ∈ M)
    {P : Z → Z → Z → Prop} (form : Expressible
      (fun W (v : Option (Option (Fin 0)) → Z) => P W (v (some none)) (v none)))
    (f : Ord → Z)
    (h : ∀ j < i, f j ∈ M ∧ ∀ u ∈ M, P M j.toZFSet u ↔ u = f j) :
    ∃ A ∈ M, ∀ u, u ∈ A ↔ ∃ j < i, u = f j := by
  let v : Fin 0 → Z := Fin.elim0
  have tot : ∀ x ∈ i.toZFSet, ∃! u, u ∈ M ∧ P M x u := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨hf,hp⟩ := h j hj
    exact ⟨_,⟨hf,(hp _ hf).mpr rfl⟩,fun u hu => (hp u hu.1).mp hu.2⟩
  obtain ⟨A,hA,e⟩ := form.repl m hi v (fun k => Fin.elim0 k) tot
  change ∀ u, u ∈ A ↔ u ∈ M ∧ ∃ x ∈ i.toZFSet, P M x u at e
  refine ⟨A,hA,fun u => (e u).trans ?_⟩
  constructor
  · rintro ⟨hu,x,hx,hp⟩
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨j,hj,((h j hj).2 u hu).mp hp⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hf,hp⟩ := h j hj
    exact ⟨hf,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj,(hp _ hf).mpr rfl⟩

theorem entries (m : ModelsZF M) (hi : i.toZFSet ∈ M) (ih : ∀ j < i, Built M j) :
    ∃ G ∈ M, Correct M G i := by
  have h (j : Ord) (hj : j < i) : pair j.toZFSet (rankIn M j) ∈ M ∧
      ∀ u ∈ M, Entry M j.toZFSet u ↔ u = pair j.toZFSet (rankIn M j) := by
    obtain ⟨hr,hv⟩ := ih j hj
    have ht := m.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
    refine ⟨m.ordered ht hr, ?_⟩
    intro u _
    constructor
    · rintro ⟨x,hx,val,rfl⟩
      rw [value_eq m.trans hx val]
    · exact fun e => ⟨_,hr,hv,e⟩
  obtain ⟨G,hG,e⟩ := collect m hi (P := Entry) (code_entry _ _)
    (fun j => pair j.toZFSet (rankIn M j)) h
  refine ⟨G,hG,?_⟩
  intro j hj
  refine ⟨(ih j hj).1, ?_⟩
  intro z _
  rw [e]
  constructor
  · rintro ⟨k,_,hk⟩
    obtain ⟨he,hz⟩ := pair_inj.mp hk
    rw [Ordinal.toZFSet_injective he]
    exact hz
  · exact fun hz => ⟨j,hj,congrArg _ hz⟩

theorem powers (m : ModelsZF M) (hi : i.toZFSet ∈ M) (ih : ∀ j < i, Built M j) :
    rankIn M i ∈ M := by
  let f (j : Ord) := (rankIn M j).powerset ∩ M
  have h (j : Ord) (hj : j < i) : f j ∈ M ∧
      ∀ u ∈ M, Power M j.toZFSet u ↔ u = f j := by
    obtain ⟨hr,hv⟩ := ih j hj
    refine ⟨m.power _ hr, ?_⟩
    intro u hu
    constructor
    · rintro ⟨x,hx,val,pow⟩
      obtain rfl := value_eq m.trans hx val
      ext y
      rw [show f j = (rankIn M j).powerset ∩ M from rfl, mem_inter,mem_powerset]
      exact ⟨fun hy => ⟨fun _ hw => (pow y (m.trans _ hu hy)).mp hy _ hw,m.trans _ hu hy⟩,
        fun hy => (pow y hy.2).mpr (fun _ hw => hy.1 hw)⟩
    · rintro rfl
      refine ⟨_,hr,hv,?_⟩
      intro y hy
      rw [show f j = (rankIn M j).powerset ∩ M from rfl,mem_inter,mem_powerset,and_iff_left hy]
      exact ⟨fun k _ hw => k hw,fun k _ hw => k _ hw⟩
  obtain ⟨A,hA,e⟩ := collect m hi (P := Power) (code_power _ _) f h
  have eq : rankIn M i = ⋃₀ A := by
    ext y
    rw [rankIn_iff,mem_sUnion]
    constructor
    · rintro ⟨hy,lt⟩
      refine ⟨f y.rank,(e _).mpr ⟨_,lt,rfl⟩,mem_inter.mpr ⟨mem_powerset.mpr ?_,hy⟩⟩
      exact fun _ hw => (subset_rank m.trans hy).mpr le_rfl _ hw
    · rintro ⟨u,hu,hy⟩
      obtain ⟨j,hj,rfl⟩ := (e u).mp hu
      obtain ⟨sub,hm⟩ := mem_inter.mp hy
      exact ⟨hm,((subset_rank m.trans hm).mp (fun _ hw => mem_powerset.mp sub hw)).trans_lt hj⟩
  rw [eq]
  exact m.union _ hA

theorem built (m : ModelsZF M) (hi : i.toZFSet ∈ M) : Built M i := by
  induction i using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)) with
  | h i ih =>
    have earlier (j : Ord) (hj : j < i) :=
      ih j hj (m.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj))
    obtain ⟨G,hG,corr⟩ := entries m hi earlier
    have hr := powers m hi earlier
    exact ⟨hr,G,hG,history m.trans corr,(row_iff m.trans corr hr).mpr rfl⟩

theorem value_iff (m : ModelsZF M) (hi : i.toZFSet ∈ M) {x : Z} (hx : x ∈ M) :
    Value M i.toZFSet x ↔ x = rankIn M i :=
  ⟨value_eq m.trans hx,fun e => e.symm ▸ (built m hi).2⟩

end Limit.Hierarchy

theorem ModelsZF.rank_mem (m : ModelsZF M) (hi : i.toZFSet ∈ M) : rankIn M i ∈ M :=
  (Limit.Hierarchy.built m hi).1

end
end UniversalDet
