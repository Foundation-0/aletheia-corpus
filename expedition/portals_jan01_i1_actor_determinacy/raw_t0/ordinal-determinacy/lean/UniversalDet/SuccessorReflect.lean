import UniversalDet.SuccessorDecisions

/-!
# Stationary preservation in the models needed for the comparison

This proves the implication dual to preservation of stationary sets
(see Jech, Set Theory, Lemma 31.3). Here the ground has arbitrarily high
stationary towers and a top condition is available. Neither the existence
of a club in the ground nor absoluteness of a negative test is assumed.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M P R t g X A : Z}

def Towers (M : Z) :=
  ∀ α : Ord, α.toZFSet ∈ M → ∃ δ > α, Nonempty (OrdinaryTower M δ)

def OnClub (M X A : Z) := ∃ C, ClosedUnbounded M X C ∧ C ⊆ A

theorem singleton_club (m : ModelsZF M) (hx : X ∈ CountableIn M X) :
    ClosedUnbounded M X {X} := by
  have hm := (countable_parts hx).1
  refine ⟨m.sing hm,fun _ k => (mem_singleton.mp k) ▸ hx,
    fun _ k => ⟨_,mem_singleton.mpr rfl,(countable_parts k).2⟩,?_⟩
  intro f _ k _
  apply mem_singleton.mpr
  ext z
  rw [mem_sUnion]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨i,rfl⟩ := mem_range.mp hy
    exact mem_singleton.mp (k i) ▸ h
  exact fun h => ⟨_,mem_range.mpr ⟨0,rfl⟩,mem_singleton.mp (k 0) ▸ h⟩

theorem reflect_club (m : ModelsZFC M) (count : (M : Set Z).Countable) (high : Towers M)
    (b : Base M P R) (ht : IsTop P R t) (cl : LiteralClosed M P R) (gen : Generic M P R g)
    (hx : X ∈ M) (ha : A ∈ M) (sub : A ⊆ CountableIn M X)
    (h : OnClub (extension M g) X A) : OnClub M X A := by
  obtain ⟨C,c,k⟩ := h
  have same := same_countable m.1 (b.ground gen)
    (b.old (dc_zfc m) cl gen (eval_extension _ _)) hx
  by_cases ne : X.Nonempty
  · have hy := countable_in m.1 hx
    obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp c.member
    have truth := Promise.of_club c k
    rw [same] at truth
    obtain ⟨p,hp,all⟩ := promise_decided b ht gen hn hy ha truth
    have d : Deciding M P R X A p t n := ⟨count,b,ht,cl,hx,ha,gen.cond _ hp,hn,all⟩
    have hr : (max X.rank (decisions M P R X p t n).rank).toZFSet ∈ M := by
      rcases le_total X.rank (decisions M P R X p t n).rank with le|le
      · rw [max_eq_right le]
        exact m.1.rankOrdinal d.box.points
      rw [max_eq_left le]
      exact m.1.rankOrdinal hx
    obtain ⟨δ,lt,⟨s⟩⟩ := high _ hr
    obtain ⟨a,e⟩ := max_lt_iff.mp lt
    apply reads_club m d.box.order d.inhabited hx ne ha sub d.box.outputs_in _ d.cofinal
      d.reads s a e
    intro z hz
    let v := d.box.second ⟨z,hz⟩
    exact ⟨_,v.property,fun x h' => (d.box.listed ⟨z,hz⟩ h').mp⟩
  have hX : X ∈ CountableIn M X :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ e => e),hx⟩,
      .inl (fun ⟨_,e,_⟩ => ne ⟨_,e⟩)⟩
  obtain ⟨y,hy,i⟩ := c.cofinal X (same ▸ hX)
  have e : y = X := ZFSet.ext fun _ => ⟨fun l => (countable_parts (c.domain hy)).2 l,fun l => i l⟩
  exact ⟨_,singleton_club m.1 hX,fun _ l => (mem_singleton.mp l) ▸ e ▸ k hy⟩

end
end UniversalDet.Successor
