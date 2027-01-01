import UniversalDet.IterationAction
import UniversalDet.TransitiveBound

/-!
A recursion internal to the ground on relations on a bounded poset.
At cut i a pair survives just if it meets the indicated test at every
k < i, using the entire relation already constructed at k. Only one
ground set of tests is needed. The construction uses Separation.
-/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section
variable {D J U E B H L x y z : Z} {i : Ord}

def Passes (B E H i t : Z) : Prop :=
  ∀ k ∈ i, ∃ r ∈ B, pair k r ∈ H ∧ pair (pair k r) t ∈ E

def DirectedTest (M B E H i t : Z) : Prop :=
  ∀ k ∈ i, ∃ r ∈ B, pair k r ∈ H ∧ ∃ s ∈ M, s = pair k r ∧ pair s t ∈ E

theorem directedTest_iff (m : D.IsTransitive) (he : E ∈ D) {a t : Z} :
    DirectedTest D B E H a t ↔ Passes B E H a t := by
  constructor
  · intro h k hk
    obtain ⟨r,hr,hkr,_,_,rfl,hp⟩ := h k hk
    exact ⟨r,hr,hkr,hp⟩
  · intro h k hk
    obtain ⟨r,hr,hkr,hp⟩ := h k hk
    exact ⟨r,hr,hkr,_,fst_in m (m _ he hp),rfl,hp⟩

def ValidTesting (M J U B E H : Z) : Prop :=
  ∀ a ∈ J, ∀ t ∈ B, pair a t ∈ H →
    (∀ k ∈ a, ∃ r ∈ B, pair k r ∈ H) ∧
    (∀ e ∈ U, e ∈ t ↔ DirectedTest M B E H a e)

def ledger (D J U B E : Z) :=
  (prod J B).sep fun z => ∃ h ∈ D, z ∈ h ∧ ValidTesting D J U B E h

def collectTest (U B E H i : Z) := U.sep (Passes B E H i)

theorem collectTest_mem (m : ModelsZF D) (hu : U ∈ D) (hb : B ∈ D) (he : E ∈ D)
    (hh : H ∈ D) (hx : x ∈ D) : collectTest U B E H x ∈ D := by
  let v := ![B,E,H,x]
  have hv : InModel D v := by
    intro k
    fin_cases k
    · exact hb
    · exact he
    · exact hh
    · exact hx
  have h : Expressible (fun M (u : Option (Fin 4) → Z) =>
      DirectedTest M (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3)) (u none)) := by
    unfold DirectedTest
    firstOrder
  have eq : collectTest U B E H x = U.sep (DirectedTest D B E H x) := by
    ext t
    rw [collectTest,mem_sep,mem_sep,directedTest_iff m.trans he]
  rw [eq]
  exact h.sep m hu v hv

theorem ledger_mem (m : ModelsZF D) (hj : J ∈ D) (hu : U ∈ D) (hb : B ∈ D)
    (he : E ∈ D) : ledger D J U B E ∈ D := by
  let v := ![J,U,B,E]
  have hv : InModel D v := by
    intro k
    fin_cases k
    · exact hj
    · exact hu
    · exact hb
    · exact he
  have h : Expressible (fun M (u : Option (Fin 4) → Z) =>
      ∃ f ∈ M, u none ∈ f ∧
        ValidTesting M (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3)) f) := by
    unfold ValidTesting DirectedTest
    firstOrder
  exact h.sep m (m.product hj hb) v hv

theorem ledger_unique (hj : J.IsTransitive) (hb : ∀ t ∈ B, t ⊆ U)
    (v : ValidTesting D J U B E H) (v' : ValidTesting D J U B E L)
    (hx : x ∈ J) (hy : y ∈ B) (hz : z ∈ B) (hxy : pair x y ∈ H) (hxz : pair x z ∈ L) :
    y = z := by
  induction x using ZFSet.inductionOn generalizing y z with
  | _ x ih =>
    obtain ⟨first,second⟩ := v _ hx _ hy hxy
    obtain ⟨one,two⟩ := v' _ hx _ hz hxz
    ext t
    by_cases ht : t ∈ U
    · rw [second t ht,two t ht]
      constructor
      · intro h k hk
        obtain ⟨r,hr,hkr,he⟩ := h k hk
        obtain ⟨s,hs,hks⟩ := one k hk
        obtain rfl := ih k hk (hj _ hx hk) hr hs hkr hks
        exact ⟨r,hr,hks,he⟩
      · intro h k hk
        obtain ⟨r,hr,hkr,he⟩ := h k hk
        obtain ⟨s,hs,hks⟩ := first k hk
        obtain rfl := ih k hk (hj _ hx hk) hs hr hks hkr
        exact ⟨_,hs,hks,he⟩
    · exact iff_of_false (fun h => ht (hb _ hy h)) (fun h => ht (hb _ hz h))

theorem ledger_valid (hj : J.IsTransitive) (hb : ∀ t ∈ B, t ⊆ U) :
    ValidTesting D J U B E (ledger D J U B E) := by
  intro a ha t ht hat
  obtain ⟨_,f,hf,he,v⟩ := mem_sep.mp hat
  obtain ⟨has,test⟩ := v a ha t ht he
  have transfer : ∀ k ∈ a, ∀ r ∈ B, pair k r ∈ f ↔ pair k r ∈ ledger D J U B E := by
    intro k hk r hr
    have hk' := hj _ ha hk
    constructor
    · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hk',hr⟩,f,hf,h,v⟩
    · intro h
      obtain ⟨_,g,_,heg,vg⟩ := mem_sep.mp h
      obtain ⟨s,hs,hes⟩ := has k hk
      rwa [ledger_unique hj hb vg v hk' hr hs heg hes]
  constructor
  · intro k hk
    obtain ⟨r,hr,hkr⟩ := has k hk
    exact ⟨r,hr,(transfer k hk r hr).mp hkr⟩
  · intro e ht'
    rw [test e ht']
    unfold DirectedTest
    exact forall_congr' fun k => forall_congr' fun hk => exists_congr fun r =>
      and_congr_right fun hr => and_congr (transfer k hk r hr) Iff.rfl

/-- Adding the new pair at x leaves the predecessor rows unchanged.
The induction is on membership, so limits require no extra closure. -/
theorem ledger_row (m : ModelsZF D) (tr : J.IsTransitive) (hj : J ∈ D)
    (hu : U ∈ D) (he : E ∈ D) (hx : x ∈ J) :
    let B := U.powerset ∩ D
    let Y := ledger D J U B E
    pair x (collectTest U B E Y x) ∈ Y := by
  let B := U.powerset ∩ D
  let Y := ledger D J U B E
  have hb := m.power _ hu
  have sub : ∀ t ∈ B, t ⊆ U := fun _ h => mem_powerset.mp (mem_inter.mp h).1
  have hy := ledger_mem m hj hu hb he
  have v : ValidTesting D J U B E Y := ledger_valid tr sub
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    let X := collectTest U B E Y x
    have xm := m.trans _ hj hx
    have hxM : X ∈ D := collectTest_mem m hu hb he hy xm
    have hxB : X ∈ B := mem_inter.mpr ⟨mem_powerset.mpr sep_subset,hxM⟩
    let r := pair x X
    let f := insert r Y
    have subf : Y ⊆ f := fun _ h => mem_insert_of_mem _ h
    have hf : f ∈ D := m.adjoin (m.ordered xm hxM) hy
    have total : ∀ k ∈ x, ∃ t ∈ B, pair k t ∈ Y := by
      intro k hk
      have h := ih k hk (tr _ hx hk)
      exact ⟨_,(pair_mem_prod.mp (mem_sep.mp h).1).2,h⟩
    by_cases existsRow : ∃ t ∈ B, pair x t ∈ Y
    · obtain ⟨t,ht,hxt⟩ := existsRow
      have eq : X = t := by
        ext e
        rw [show X = U.sep (Passes B E Y x) from rfl,mem_sep,← directedTest_iff m.trans he]
        exact ⟨fun h => ((v x hx t ht hxt).2 e h.1).mpr h.2,
          fun h => ⟨sub _ ht h,((v x hx t ht hxt).2 e (sub _ ht h)).mp h⟩⟩
      exact (show pair x X ∈ Y from eq.symm ▸ hxt)
    refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hxB⟩,f,hf,mem_insert _ _,?_⟩
    intro a ha t ht hat
    have keep : ∀ k ∈ a, ∀ u ∈ B, pair k u ∈ f ↔ pair k u ∈ Y := by
      intro k hk u _hu
      refine ⟨?_,fun h => subf h⟩
      intro h
      rcases mem_insert_iff.mp h with h|h
      · obtain ⟨rfl,_⟩ := pair_inj.mp h
        rcases mem_insert_iff.mp hat with h|h
        · have e := (pair_inj.mp h).1
          exact False.elim ((rank_lt_of_mem hk).ne (congrArg rank e.symm))
        · exact False.elim (existsRow ((v a ha t ht h).1 k hk))
      · exact h
    have same : ∀ e, DirectedTest D B E f a e ↔ DirectedTest D B E Y a e := by
      intro e
      unfold DirectedTest
      exact forall_congr' fun k => forall_congr' fun hk => exists_congr fun z =>
        and_congr_right fun hz => and_congr (keep k hk z hz) Iff.rfl
    rcases mem_insert_iff.mp hat with h|h
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp h
      constructor
      · intro k hk
        obtain ⟨u,hu,hku⟩ := total k hk
        exact ⟨u,hu,subf hku⟩
      · intro e hE
        rw [same,directedTest_iff m.trans he]
        exact mem_sep.trans (and_iff_right hE)
    · constructor
      · intro k hk
        obtain ⟨u,hu,hku⟩ := (v a ha t ht h).1 k hk
        exact ⟨u,hu,subf hku⟩
      · intro e hE
        rw [same]
        exact (v a ha t ht h).2 e hE

end
end UniversalDet.Iteration
