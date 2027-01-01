import UniversalDet.SuccessorExchange

/-!
# Bounded alternation and the descent of ordinal sets

Fix a single common height above the set being tested. A failure of
constancy gives a new failure on the other side. After two steps the
ordinal represented in the original base has strictly decreased. This
argument works even when the exterior cofinality of the height is ω.
-/
namespace UniversalDet.Successor.Side
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {s : Presentation} {D U G H P R Y S : Z} {δ : Ord} {N : Z → Expanded} {L : Language}
    (a : Side s U D P R G H Y δ N L) (b : Side s U D P R H G Y δ N L)

theorem cover (i : LocalIndex s D P R δ) (k : (a.view i).tower.Index)
    {x : Z} (hx : x ∈ ((a.view i).tower.images k).map Y) :
    ∃ f : Probe D Y δ, f.Visible (extension D G) ∧ a.base.RepresentsAt f x.rank ∧
      x.rank.toZFSet = x := by
  let j := (a.view i).tower.images k
  have hy := a.joint.ground i.val a.base.bound
  have eq := ((maps_ordinal j.elem (a.view i).model.1.trans j.trans hy a.base.ordinal).mem hx).toZFSet_rank_eq
  have old : x.rank.toZFSet ∈ i.val.stage G H :=
    old_ordinal (a.view i).tower.base ((a.view i).tower.target k
      (by rw [eq]; exact j.trans _ (j.elem.maps hy) hx))
  have mem := old_ordinal (a.joint.base i.val) old
  have cap (l) : x.rank.toZFSet ∈ (a.base.tower.images l).map Y := by
    have ord := a.base.ordinal
    have h := a.inner.ordinals _ (a.base.sub a.base.bound) ord
    have image := (a.preservation i).image _ ⟨h,fun _ z => ord.mem z⟩ k l
    rw [← image,eq]
    exact hx
  obtain ⟨f,hf,u⟩ := a.cap mem cap
  exact ⟨f,hf,u,eq⟩

include a b

theorem constant_across {α : Ord} {f : Probe D Y δ} (hf : f.Visible (extension D G))
    (rep : a.base.RepresentsAt f α)
    (i : LocalIndex s D P R δ) (fi : f.Visible (i.val.stage H G)) :
    (b.view i).Constant f := by
  induction α using WellFoundedLT.induction generalizing i f with
  | ind α ih =>
    by_contra fail
    obtain ⟨g,β,hg,gβ,_,j,gj,bad,k,lt⟩ := b.shift a i hf rep fi fail
    obtain ⟨p,γ,hp,pγ,least,l,pl,fails,_⟩ := a.shift b j hg gβ gj bad
    exact fails (ih γ ((least k).trans_lt lt) hp pγ l pl)

theorem fixed (i : LocalIndex s D P R δ)
    (hs : OrdSet (N (extension D G)).carrier S)
    (sub : S ⊆ Y) (si : S ∈ i.val.stage H G) : Fixed (b.view i).tower S := by
  have incl (k l : (b.view i).tower.Index) :
      ((b.view i).tower.images k).map S ⊆ ((b.view i).tower.images l).map S := by
    let j := (b.view i).tower.images k
    have code : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
    have hv : InModel (i.val.stage H G) ![S,Y] :=
      by intro r; fin_cases r; exact si; exact b.joint.ground i.val b.base.bound
    intro x hx
    have e : x ∈ j.map Y :=
      (code.transfer j.elem (b.view i).model.1.trans j.trans _ hv).mp (fun _ h => sub h) _ hx
    obtain ⟨f,hf,rep,eq⟩ := b.cover i k e
    have fi : f.Visible (i.val.stage H G) := b.joint.sub i.val hf
    have ci := b.persist i hf rep
    obtain ⟨d,fd⟩ := a.appears hf
    obtain ⟨γ,c⟩ := b.constant_across a hf rep d fd
    have sd := a.joint.sub d.val (a.inner.describes.sub hs.1)
    have hit := a.test b d i true fd sd fi si
    have miss := a.test b d i false fd sd fi si
    have constant := a.images d hs
    obtain ⟨u⟩ := (a.view d).some_index
    by_cases yes : γ.toZFSet ∈ ((a.view d).tower.images u).map S
    · have left : Tests true (d.val.stage G H) f S := by
        apply ((a.view d).tests_iff true fd sd).mpr
        intro z
        rw [c z,constant z u]
        exact yes
      have right : ((b.view i).score f l).toZFSet ∈ ((b.view i).tower.images l).map S :=
        ((b.view i).tests_iff true fi si).mp (hit.mp left) l
      rwa [ci l,eq] at right
    have left : Tests false (d.val.stage G H) f S := by
      apply ((a.view d).tests_iff false fd sd).mpr
      intro z
      rw [c z,constant z u]
      exact yes
    have right : ((b.view i).score f k).toZFSet ∉ ((b.view i).tower.images k).map S :=
      ((b.view i).tests_iff false fi si).mp (miss.mp left) k
    rw [ci k,eq] at right
    exact (right hx).elim
  intro k l
  exact ZFSet.ext fun _ => ⟨fun h => incl k l h,fun h => incl l k h⟩

theorem capture (hs : OrdSet (N (extension D G)).carrier S)
    (sub : S ⊆ Y) (lt : S.rank < δ) : S ∈ D := by
  have left := a.inner.describes.sub hs.1
  obtain ⟨i,si⟩ := b.appear left lt
  have right := b.old_of_fixed i ⟨si,hs.2⟩ (a.fixed b i hs sub si)
  exact shared a.joint.left a.joint.right a.joint.cuts a.joint.swap.cuts
    a.joint.across a.base.bound sub left right

end
end UniversalDet.Successor.Side
