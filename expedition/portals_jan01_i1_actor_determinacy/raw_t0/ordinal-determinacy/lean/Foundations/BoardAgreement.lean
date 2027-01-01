import Foundations.BoardCompleteness

/-! A full rank segment has all the functions for a bounded test,
and the comparison relations and signs are absolute. -/
namespace UniversalDet.Foundations.Agreement
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {D M V X Y S A : Z} {δ θ α : Ord}

def ClosedUnderSubsets (D M : Z) := ∀ X ∈ D, ∀ A ∈ M, A ⊆ X → A ∈ D

theorem closed : ClosedUnderSubsets (rankIn M θ) M :=
  fun _ hx _ ha k => rankIn_iff.mpr ⟨ha,(rank_mono k).trans_lt (rankIn_iff.mp hx).2⟩

theorem old (m : ModelsZF D) (h : ClosedUnderSubsets D M) : OldPlays D M :=
  fun _ hx p hp => h _ (m.product m.omega_mem hx) _ hp (play_isFunc p).1

theorem club_iff (m : ModelsZF D) (sub : D ⊆ M) (h : ClosedUnderSubsets D M)
    (hx : X ∈ D) : OnClub D X A ↔ OnClub M X A := by
  refine ⟨Persist.club_up m sub (old m h) hx,?_⟩
  rintro ⟨C,c,k⟩
  have d := c.domain
  rw [same_countable m sub (old m h) hx] at d
  exact ⟨C,same_club m sub (fun _ w => w) (old m h) (fun _ _ _ w => w) hx c
    (h _ (countable_in m hx) _ c.member d),k⟩

theorem seen (m : ModelsZF D) (h : ClosedUnderSubsets D M) (hy : Y ∈ D)
    (f : Probe D Y δ) (v : f.Visible M) : f.Visible D :=
  h _ (m.product (countable_in m f.inside) hy) _ v f.fn.1

theorem compare (b : Board D Y δ D) (c : Board D Y δ M) (h : ClosedUnderSubsets D M)
    (strict : Bool) (f g : Seen D Y δ) :
    (∀ i, compares strict (scores b f i) (scores b g i)) ↔
      ∀ j, compares strict (scores c f j) (scores c g j) :=
  (b.gh_iff strict f.property g.property).symm.trans
    ((club_iff b.ground c.sub h (b.ground.un f.val.inside g.val.inside)).trans
      (c.gh_iff strict (f := f.val) (g := g.val) (c.sub f.property) (c.sub g.property)))

theorem constants (b : Board D Y δ D) (c : Board D Y δ M)
    (h : ClosedUnderSubsets D M) (one : Full b) (two : Full c)
    {f : Probe D Y δ} (hf : f.Visible D) : b.Constant f ↔ c.Constant f :=
  ScoreOrder.iff_constant (a := scores b) (b := scores c)
    (compare b c h false) (compare b c h true) (approximates b one (fun _ x => x))
    (approximates c two (seen b.ground h b.bound)) ⟨f,hf⟩

theorem fixed (b : Board D Y δ D) (c : Board D Y δ M)
    (h : ClosedUnderSubsets D M) (one : Full b) (two : Full c)
    (x : Fixed b.tower Y) (y : Fixed c.tower Y)
    (hs : OrdSet D S) (sub : S ⊆ Y) : Fixed b.tower S ↔ Fixed c.tower S := by
  rw [← signed_iff b one x hs sub,← signed_iff c two y ⟨c.sub hs.1,hs.2⟩ sub]
  have e (f : Probe D Y δ) : (Tests true D f S ∨ Tests false D f S) ↔
      Tests true M f S ∨ Tests false M f S :=
    or_congr (club_iff b.ground c.sub h f.inside) (club_iff b.ground c.sub h f.inside)
  constructor
  · intro a f hf r
    have k := seen b.ground h b.bound f hf
    exact (e f).mp (a f k ((constants b c h one two k).mpr r))
  exact fun a f hf r => (e f).mpr (a f (c.sub hf) ((constants b c h one two hf).mp r))

end
end UniversalDet.Foundations.Agreement
