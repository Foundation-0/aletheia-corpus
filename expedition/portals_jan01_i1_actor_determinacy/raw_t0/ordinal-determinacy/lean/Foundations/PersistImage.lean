import Foundations.Reduction

/-! Upward preservation of tests and of images, conditional on preservation
of probe values over arbitrary ordinal codomains. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {D M X A Y S P R g : Z} {δ α : Ord}

theorem club_up (m : ModelsZF D) (sub : D ⊆ M) (old : OldPlays D M)
    (hx : X ∈ D) (h : OnClub D X A) : OnClub M X A := by
  obtain ⟨C,c,k⟩ := h
  exact ⟨C,same_club m (fun _ v => v) sub (fun _ _ _ v => v) old hx c (sub c.member),k⟩

def Stable (s : OrdinaryTower D δ) (u : OrdinaryTower M δ) :=
  ∀ Y ∈ D, Y.IsOrdinal → Y.Nonempty → ∀ f : Probe D Y δ, f.Visible D →
  ∀ ξ : Ord, ξ.toZFSet ∈ D → Represents s f.support f.graph ξ.toZFSet →
    Represents u f.support f.graph ξ.toZFSet

variable {s : OrdinaryTower D δ} {u : OrdinaryTower M δ}

theorem transfer_sign (b : Board D Y δ D) (c : Board D Y δ M)
    {f : Probe D Y δ} (hf : f.Visible D) (hs : S ∈ D) (yes : Bool)
    (t : Tests yes D f S) (r : Represents c.tower f.support f.graph α.toZFSet)
    (k : c.tower.Index) : sign yes α.toZFSet ((c.tower.images k).map S) := by
  have h := (c.tests_iff yes (f := f) (c.sub hf) (c.sub hs)).mp
    (club_up b.ground c.sub c.old f.inside t) k
  rwa [(c.rep_iff (f := f) (c.sub hf)).mpr r k] at h

theorem image (m : ModelsZFC D) (cnt : (D : Set Z).Countable)
    (v : ModelsZFC M) (cnt' : (M : Set Z).Countable)
    (sub : D ⊆ M) (old : OldPlays D M) (ord : ∀ ξ : Ord, ξ.toZFSet ∈ M → ξ.toZFSet ∈ D)
    (lim : IsSuccLimit δ) (hd : δ.toZFSet ∈ D) (reps : RepresentsAll s)
    (stable : Stable s u) (hs : OrdSet D S) (fixed : Fixed s S)
    (k : u.Index) (l : s.Index) : (u.images k).map S = (s.images l).map S := by
  have point : ∀ ξ : Ord, ξ.toZFSet ∈ D →
      (ξ.toZFSet ∈ (u.images k).map S ↔ ξ.toZFSet ∈ (s.images l).map S) := by
    intro ξ hξ
    obtain ⟨Y,hy,o,ne,lt⟩ := GHCode.bound_for s m.1 reps l hξ
    let b := GHCode.board s m cnt lim hy o ne
    let c : Board D Y δ M := ⟨m.1,v,cnt',sub,old,lim,hy,o,ne,u⟩
    obtain ⟨f,hf,e⟩ := GHCode.represent b hd reps hξ lt
    have r := stable _ hy o ne f hf ξ hξ ((b.rep_iff hf).mp e)
    have lift : ∀ yes, sign yes ξ.toZFSet ((s.images l).map S) →
        sign yes ξ.toZFSet ((u.images k).map S) := by
      intro yes a
      apply transfer_sign b c hf hs.1 yes _ r k
      apply (b.tests_iff yes hf hs.1).mpr
      intro i
      rw [e i]
      change sign yes ξ.toZFSet ((s.images i).map S)
      rwa [fixed i l]
    exact ⟨fun h => Classical.byContradiction (fun n => (show ξ.toZFSet ∉ (u.images k).map S
      from lift false n) h),lift true⟩
  ext x
  constructor
  · intro hx
    have o := GHCode.image_ordinal u v.1 ⟨sub hs.1,hs.2⟩ k hx
    rw [← o.toZFSet_rank_eq] at hx ⊢
    exact (point _ (ord _ (old_ordinal u.base (u.target k
      ((u.images k).trans _ ((u.images k).elem.maps (sub hs.1)) hx))))).mp hx
  intro hx
  have o := GHCode.image_ordinal s m.1 hs l hx
  rw [← o.toZFSet_rank_eq] at hx ⊢
  exact (point _ (old_ordinal s.base (s.target l
    ((s.images l).trans _ ((s.images l).elem.maps hs.1) hx)))).mpr hx

end
end UniversalDet.Foundations.Persist
