import UniversalDet.ClubDecisions
import UniversalDet.FixedTest

/-! Project a larger support at a fresh tower height. No relationship
between this height and the one defining the original representation
is used. The test and the two clubs must belong to the same model. -/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion
variable {D W X Y Z' C T S F A : Z} {δ : Ord}

theorem project (m : ModelsZFC W) (high : Abundant W) (hx : X ∈ W) (hz : Z' ∈ W)
    (sub : X ⊆ Z') (ha : A ∈ W) (size : A ⊆ CountableIn W X)
    (u : ClosedUnbounded W Z' C) (v : ClosedUnbounded W Z' T)
    (hit : ∀ a ∈ C, a ∈ T → ∀ x ∈ CountableIn W X, Restricts X a x → x ∈ A) :
    OnClub W X A := by
  obtain ⟨θ,lt,lim,⟨t⟩⟩ := high _ (m.1.rankOrdinal hz)
  have low := (rank_mono sub).trans_lt lt
  apply (seed_iff m hx lim low t ha size).mpr
  intro k
  let j := t.images k
  have test : Expressible (fun _ (w : Fin 5 → Z) =>
      ∀ a ∈ w 0, a ∈ w 1 → ∀ x ∈ w 2, Restricts (w 3) a x → x ∈ w 4) := by
    unfold Restricts; firstOrder
  have hv : InModel W ![C,T,CountableIn W X,X,A] := by
    intro i; fin_cases i
    · exact u.member
    · exact v.member
    · exact countable_in m.1 hx
    · exact hx
    · exact ha
  exact (test.transfer j.elem m.1.trans j.trans _ hv).mp hit _
    (seed_club m hz lim lt t k u) (seed_club m hz lim lt t k v)
    _ (t.domain X hx low k) (restrict_seed m.1 j hx hz sub)

theorem decided (b : Board D Y δ W) (high : Abundant W) (dec : Decisions D W)
    {f : Probe D Y δ} (hf : f.Visible W) (hs : S ∈ D)
    (hz : Z' ∈ D) (sub : f.support ⊆ Z') (ht : T ∈ D)
    (agree : OnClub W Z' (Fixed.agreement D f.support Y f.graph S Z' T)) :
    ∃ yes, Tests yes W f S := by
  obtain ⟨yes,C,cl,col⟩ := dec _ hz _ ht
  obtain ⟨E,club,eq⟩ := agree
  have dom : preimage yes f S ⊆ CountableIn W f.support := by
    rw [b.same f.inside]
    exact sep_subset
  refine ⟨yes,project b.model high (b.sub f.inside) (b.sub hz) sub
    (b.preimage_in yes hf (b.sub hs)) dom cl club ?_⟩
  intro a ha h x hx r
  rw [b.same f.inside] at hx
  obtain ⟨y,k,_⟩ := f.fn.2 _ hx
  have e := (mem_sep.mp (eq h)).2.trans (Fixed.test_iff f.fn hx r k)
  refine mem_sep.mpr ⟨hx,_,(pair_mem_prod.mp (f.fn.1 k)).2,k,?_⟩
  have sign' := col _ ha
  cases yes
  · exact fun z => sign' (e.mpr z)
  exact e.mp sign'

end
end UniversalDet.ClubGame
