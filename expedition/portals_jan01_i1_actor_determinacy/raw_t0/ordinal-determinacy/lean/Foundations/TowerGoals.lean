import Foundations.TowerStable

/-! Binary witness requirements on a sample. On a higher rank we
can maintain the requirements on a stable club. On the smaller domain
only ordinary closed unboundedness is needed. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
variable {γ : Type} {P : Z → Prop} {T : Rule3 γ} {v : γ → Z}

def Answers (M : Z) (T : Rule3 γ) (v : γ → Z) (a : Z) :=
  ∀ x ∈ a, ∀ y ∈ a, ∃ z ∈ a, T M v x y z

def HoldsClub (M W : Z) (P : Z → Prop) :=
  ∃ C, ClosedUnbounded M W C ∧ ∀ a ∈ C, P a

theorem HoldsClub.mono {Q : Z → Prop} (h : HoldsClub M W P)
    (k : ∀ a ∈ CountableIn M W, P a → Q a) : HoldsClub M W Q := by
  obtain ⟨C,c,u⟩ := h
  exact ⟨_,c,fun _ e => k _ (c.domain e) (u _ e)⟩

theorem HoldsClub.and {Q : Z → Prop} (m : ModelsZFC M) (hw : W ∈ M)
    (h : HoldsClub M W P) (l : HoldsClub M W Q) :
    HoldsClub M W (fun a => P a ∧ Q a) := by
  obtain ⟨C,c,u⟩ := h
  obtain ⟨D,d,v⟩ := l
  obtain ⟨B,b,k,t⟩ := club_both m hw c d
  exact ⟨_,b,fun _ e => ⟨u _ (k e),v _ (t e)⟩⟩

theorem closed_answers (hf : F ∈ ops M W)
    (q : ∀ x ∈ W, ∀ y ∈ W, ∀ z, Link F x y z → T M v x y z)
    (ha : a ∈ CountableIn M W) (h : Closed W F a) : Answers M T v a := by
  intro x hx y hy
  have k := (countable_parts ha).2
  have u := (book_iff.mp hf).2
  obtain ⟨z,r,_⟩ := u.2 _ (pair_mem_prod.mpr ⟨k hx,k hy⟩)
  exact ⟨_,h _ hx _ hy _ (pair_mem_prod.mp (u.1 r)).2 r,q _ (k hx) _ (k hy) _ r⟩

theorem answer_club [Fintype γ] (m : ModelsZFC M) (hw : W ∈ M)
    (c : Described3 T) (hv : InModel M v) (t : ∀ x ∈ W, ∀ y ∈ W, ∃ z ∈ W, T M v x y z) :
    HoldsClub M W (Answers M T v) := by
  obtain ⟨F,hf,q⟩ := binary m hw hw c hv t
  exact ⟨_,closures_club m hw hf,fun _ k =>
    closed_answers hf q (mem_sep.mp k).1 (mem_sep.mp k).2⟩

theorem Stage.answers [Fintype γ] (s : Stage M K W)
    (c : Described3 T) (hv : InModel M v) (t : ∀ x ∈ W, ∀ y ∈ W, ∃ z ∈ W, T M v x y z) :
    Sustains M K W (Answers M T v) := by
  obtain ⟨F,hf,q⟩ := binary s.model s.member s.member c hv t
  exact (s.closed hf).mono (fun _ h => closed_answers hf q h)

theorem Stage.includes (s : Stage M K W) (hx : x ∈ W) :
    Sustains M K W (fun a => x ∈ a) :=
  (s.contains (adjoin_countable s.model.1 s.member (Fixed.empty_count s.model.1) hx)).mono
    (fun _ _ l => l (mem_insert _ _))

theorem contains_on (m : ModelsZFC M) (hw : W ∈ M) (hx : x ∈ W) :
    HoldsClub M W (fun a => x ∈ a) := by
  obtain ⟨C,c,k⟩ := closed_on m hw hx m.1.empty
    (fun {_ _ _} e => (notMem_empty _ e).elim)
  exact ⟨_,c,fun _ e => (k _ e).1⟩

end
end UniversalDet.Foundations.Tower
