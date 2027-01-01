import HarnessLisp.DataCriterion
import HarnessLisp.TreeSeek
import HarnessLisp.FlowEqual

/-! Padding without any assumed recovery, freshness or size property of
    the specializer. A proposed name that is too small would have to
    implement its own distinct constant behaviour. -/
namespace HarnessLisp.DataFresh
open RichTree RichTree.X DataFlow DataCriterion TreeBound TreeOrder TreeSeek
noncomputable section

theorem unique_output {H} (h : Program H) {x y z} (a : H x y) (b : H x z) : y = z := by
  induction h generalizing x y z with
  | base => exact FlowEqual.det a b
  | total => exact a.symm.trans b
  | comp _ _ f g =>
    obtain ⟨_,l,r⟩ := a
    obtain ⟨_,m,n⟩ := b
    cases f l m
    exact g r n
  | branch _ _ _ f g =>
    split at a <;> rename_i h
    · rw [if_pos h] at b; exact f a b
    · rw [if_neg h] at b; exact g a b
  | pair _ _ f g =>
    obtain ⟨_,_,l,r,rfl⟩ := a
    obtain ⟨_,_,m,n,rfl⟩ := b
    rw [f l m,g r n]

variable {R : Run} {u : X → X}

theorem deterministic (e : Effective R) {s p x y v t w} (a : R s p x y t) (b : R s p x v w) :
    y = v := by
  obtain ⟨_,h,k⟩ := e
  exact (X.cell.inj (unique_output h ((k ..).mp a) ((k ..).mp b))).1

def candidate (u : X → X) (h a i : X) := u (cell h (cell h (cell a i)))

/-- z = ((header, (size bound, salt)), (state, argument)).
    The left child of the bound is the code request to implement. -/
def test (u : X → X) (z : X) :=
  bigger (cell (l (r (l z))) (u (cell (l (l z)) (l z))))

def request (u : X → X) (z : X) :=
  cell (u (l (l (r (l z))))) (r z)

def salt (z : X) := cell (r (r (l z))) nil

theorem build {H} (h : Program H) (t : Total u) :
    Program (fun z y => if test u z = nil then (∃ w, request u z = w ∧ H w y) else salt z = y) := by
  have a := Total.fst.comp .snd
  have b := (Total.pair (.comp .fst .fst) .fst).comp t
  have check : Total (test u) := (Total.pair (a.comp .fst) b).comp bigger_total
  have prepare : Total (request u) := .pair (((a.comp .fst).comp .fst).comp t) .snd
  exact .branch check (.comp (.total prepare) h) (.total (.pair (a.comp .snd) (.lit nil)))

theorem header (e : Effective R) (t : Total u) (supply : Specializes R u) :
    ∃ h, ∀ a i s x y v, R s (candidate u h a i) x y v ↔
      if sizeOf a < sizeOf (candidate u h a i) then R s (u (l a)) x y v else i = y ∧ nil = v := by
  obtain ⟨F,k,eq⟩ := e
  obtain ⟨h,m⟩ := supply _ (build k t)
  refine ⟨h,fun a i s x y v => ?_⟩
  rw [candidate,m,eq]
  by_cases g : sizeOf a < sizeOf (u (cell h (cell h (cell a i)))) <;>
    simp [Action,test,bigger,request,salt,l,r,g]

def Good (R : Run) (u : X → X) (h : X) :=
  ∀ a i s x y v, R s (candidate u h a i) x y v ↔
    if sizeOf a < sizeOf (candidate u h a i) then R s (u (l a)) x y v else i = y ∧ nil = v

def search (u : X → X) (h z : X) :=
  bigger (cell (l z) (candidate u h (l z) (r z)))

theorem many (e : Effective R) {h : X} (g : Good R u h) : Often (search u h) := by
  intro a n
  apply Classical.byContradiction
  intro none
  have small (i : Nat) : ¬ sizeOf a < sizeOf (candidate u h a (enum (n+i))) := by
    intro k
    exact none ⟨n+i,by omega,by simp [search,bigger,l,r,k]⟩
  let f i := candidate u h a (enum (n+i))
  have saltRun (i) : R nil (f i) nil (enum (n+i)) nil :=
    (g ..).mpr (by rw [if_neg (small i)]; exact ⟨rfl,rfl⟩)
  have inj : Function.Injective f := by
    intro i j k
    have m := saltRun i
    rw [k] at m
    exact Nat.add_left_cancel (injective (deterministic e m (saltRun j)))
  obtain ⟨i,k⟩ := unbounded f inj (sizeOf a)
  exact small i k

theorem fresh (e : Effective R) (t : Total u) (supply : Specializes R u) :
    ∃ f, Total f ∧ ∀ a, sizeOf a < sizeOf (f a) ∧
      ∀ s x y v, R s (f a) x y v ↔ R s (u (l a)) x y v := by
  obtain ⟨h,g⟩ := header e t supply
  have c : Total (fun z => candidate u h (l z) (r z)) :=
    (Total.pair (.lit h) (.pair (.lit h) (.pair .fst .snd))).comp t
  have q : Total (search u h) := (Total.pair .fst c).comp bigger_total
  obtain ⟨f,k,j⟩ := seek _ q (many e g)
  refine ⟨_,(Total.pair .copy k).comp c,fun a => ?_⟩
  obtain ⟨_,_,w,_⟩ := j a
  have big : sizeOf a < sizeOf (candidate u h a (f a)) := by
    simpa [search,bigger,l,r] using w
  refine ⟨big,fun s x y v => ?_⟩
  exact (g a (f a) s x y v).trans (by rw [if_pos big])

end
end HarnessLisp.DataFresh
