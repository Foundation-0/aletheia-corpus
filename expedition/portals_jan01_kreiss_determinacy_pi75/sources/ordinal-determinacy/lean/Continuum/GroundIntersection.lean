import Continuum.GroundCodes
namespace CanonicalContinuum.Geology
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Definition
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q W N L U F H D E S J : Z}
variable {α β κ ι δ : UniversalDet.Ord} {T : Z → Prop}

def sectionAt (V : Z) (φ : Form (Fin 2)) (r : Z) :=
  V.sep fun x => Holds V φ ![r,x]

/-- Surjective indexing of actual set grounds. Every index is valid. -/
def Uniform (V : Z) :=
  ∃ φ : Form (Fin 2), ∀ W, Ground W V ↔ ∃ r ∈ V, W = sectionAt V φ r

def Minimum (M V : Z) :=
  Ground M V ∧ ∀ W, Ground W V → M ⊆ W

def AllContaining (V X x : Z) :=
  ∀ W, Ground W V → X ∈ W → x ∈ W

theorem recovery_iff (a : Ground A V) (l : ∀ W, Ground W V → M ⊆ W)
    (h : GeneratesFrom M A β) (k : β.toZFSet ∈ A) :
    AllContaining V (space A β.toZFSet) x ↔ x ∈ A := by
  refine ⟨fun e => e A a (a.1.1.power _ k),?_⟩
  obtain ⟨_,y,i,j⟩ := h
  intro e W u v
  exact j W u.1.1 (l _ u) (u.1.1.trans _ v i) e

theorem class_self (V : Z) (T : Z → Prop) : Class V T V := by
  have a : Pred V T (fun w : Env Unit => w () = w ()) := Pred.pure (.eq () ())
  exact a.change (fun _ i => ⟨fun _ => i (),fun _ => rfl⟩)

theorem intersection (s : V ⊆ C) (v : Class C T V) (f : Uniform V)
    (a : A ⊆ V) (k : X ∈ V) (b : Def C T X) (e : ∀ x, AllContaining V X x ↔ x ∈ A) :
    Class C T A := by
  obtain ⟨φ,w⟩ := f
  let I := Option (Option Unit)
  have t := relativize s v φ
  have test (i j : I) : Pred C T (fun u : Env I => Holds V φ ![u i,u j]) := by
    apply (t.relabel ![i,j]).change
    intro u _
    have d : u ∘ ![i,j] = ![u i,u j] := by funext p; fin_cases p <;> rfl
    rw [d]
  have r := Pred.inClass v (none : I)
  have q := test none (some none)
  have z := test none (some (some ()))
  apply (v.conj ((r.conj (q.conj z.neg)).bind.neg.fix b)).change
  intro u _
  change (u () ∈ V ∧ ¬ ∃ i ∈ C, i ∈ V ∧ Holds V φ ![i,X] ∧ ¬ Holds V φ ![i,u ()]) ↔ _
  rw [← e]
  constructor
  · rintro ⟨y,p⟩ W h x
    obtain ⟨i,l,rfl⟩ := (w W).mp h
    refine mem_sep.mpr ⟨y,?_⟩
    exact Classical.byContradiction fun n => p ⟨i,s l,l,(mem_sep.mp x).2,n⟩
  intro h
  refine ⟨a ((e _).mp h),?_⟩
  rintro ⟨i,_,l,y,n⟩
  exact n (mem_sep.mp (h _ ((w _).mpr ⟨i,l,rfl⟩) (mem_sep.mpr ⟨k,y⟩))).2

theorem recovered (s : V ⊆ C) (v : Class C T V) (f : Uniform V)
    (a : Ground A V) (l : ∀ W, Ground W V → M ⊆ W)
    (h : GeneratesFrom M A β) (k : β.toZFSet ∈ A) (b : Def C T (space A β.toZFSet)) :
    Class C T A := by
  exact intersection s v f a.sub (a.sub (a.1.1.power _ k)) b
    (fun _ => recovery_iff a l h k)
end
end CanonicalContinuum.Geology
