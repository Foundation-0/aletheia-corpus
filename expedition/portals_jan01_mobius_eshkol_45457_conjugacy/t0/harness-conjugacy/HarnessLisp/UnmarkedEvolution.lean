import HarnessLisp.Unmarked

/-! Positive result without canonical names. A caller and its input remain
    fixed forever. At each step the newly produced value is the next running
    definition. Every two definitions differ even on a common test input. -/
namespace HarnessLisp.Unmarked.System

variable (M : System)

def SameAction (p q : M.X) : Prop :=
  ∀ s x y t, M.run s p x y t ↔ M.run s q x y t

/-- An operational property that mentions no log, code constructors or labels. -/
def Evolves : Prop :=
  ∃ (caller x : M.X) (s : Nat → M.S) (p : Nat → M.X),
    M.Reachable (s 0) ∧
    (∀ n, M.run (s n) caller x (p (n+1)) (s (n+1)) ∧
      ∀ a y t, M.run (s n) caller a y t ↔ M.run (s n) (p n) a y t) ∧
    (∀ i j, M.SameAction (p i) (p j) → i = j)

namespace Evolution
variable {M} (L : M.Image) (w : M.X)

/-- Behavior at stage n. Its next definition appends the writer to the
    active program. A run performs exactly n+1 installations. -/
def Stage (n : Nat) (p : M.X) : Prop :=
  ∀ s a, (L.log s)[0]? = some a →
    ∃ y t, M.run s p w y t ∧ (L.log t)[0]? = some y ∧
      (L.log t).length = (L.log s).length + (n+1) ∧ M.Serial a w y

def Writes : Prop := ∀ s x, ∃ t, M.run s w x x t ∧ L.log t = x :: L.log s

theorem first (closed : M.Closed) (writes : Writes L w)
    (build : ∃ d, ∀ s a, (L.log s)[0]? = some a → ∀ q,
      ∃ r, M.run s d q r s ∧ M.Serial a q r) : ∃ p, Stage L w 0 p := by
  obtain ⟨d,make⟩ := build
  obtain ⟨p,link⟩ := closed d w
  refine ⟨p, ?_⟩
  intro s a h
  obtain ⟨y,r,comp⟩ := make s a h w
  obtain ⟨t,put,log⟩ := writes s y
  exact ⟨y,t,(link _ _ _ _).mpr ⟨_,_,r,put⟩,by rw [log]; rfl,
    by rw [log]; rfl,comp⟩

theorem advance (writes : Writes L w) {n p q}
    (now : Stage L w n p) (link : M.Serial p w q) : Stage L w (n+1) q := by
  intro s a h
  obtain ⟨y,t,r,_,len,comp⟩ := now s a h
  obtain ⟨u,put,log⟩ := writes t y
  exact ⟨y,u,(link _ _ _ _).mpr ⟨_,_,r,put⟩,by rw [log]; rfl,
    by rw [log,List.length_cons,len,Nat.add_assoc],comp⟩

structure Point (n : Nat) where
  s : M.S
  p : M.X
  head : (L.log s)[0]? = some p
  stage : Stage L w n p

theorem next (writes : Writes L w) {n} (a : Point L w n) :
    ∃ b : Point L w (n+1), M.run a.s a.p w b.p b.s := by
  obtain ⟨y,u,r,hy,_,serial⟩ := a.stage _ _ a.head
  exact ⟨⟨u,y,hy,advance L w writes a.stage serial⟩,r⟩

theorem separate {i j} (a : Point L w i) (b : Point L w j)
    (same : M.SameAction a.p b.p) : i = j := by
  obtain ⟨_,_,r,_,l,_⟩ := a.stage _ _ a.head
  obtain ⟨_,_,g,_,k,_⟩ := b.stage _ _ a.head
  obtain ⟨rfl,rfl⟩ := M.det ((same _ _ _ _).mp r) g
  exact Nat.succ.inj (Nat.add_left_cancel (l.symm.trans k))

end Evolution
open Evolution

theorem evolves_of_strong (closed : M.Closed) (strong : M.Strong) : M.Evolves := by
  let L := strong.image
  obtain ⟨w,write⟩ := strong.install
  obtain ⟨p,hp⟩ := first L w closed write strong.build
  obtain ⟨s,r,log⟩ := write M.start p
  let a : Point L w 0 := ⟨s,p,by change (strong.image.log s)[0]? = _; rw [log]; rfl,hp⟩
  let path : (n : Nat) → Point L w n :=
    Nat.rec a (fun _ u => Classical.choose (next L w write u))
  obtain ⟨caller,call⟩ := L.invoke 0
  refine ⟨caller,w,fun n => (path n).s,fun n => (path n).p,?_,?_,?_⟩
  · exact fun _ start step => step start r
  · intro n
    have step : M.run (path n).s (path n).p w (path (n+1)).p (path (n+1)).s :=
      Classical.choose_spec (next L w write (path n))
    exact ⟨(call _ _ (path n).head _ _ _).mpr step,call _ _ (path n).head⟩
  · exact fun i j => separate L w (path i) (path j)

end HarnessLisp.Unmarked.System
