import Foundations.LiftTuple

/-! Truth at one seed commutes with the logical operations. Truth
at a joint seed can be projected to the second coordinate. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def TrueAt (j : Z → Z) (a : Z) (p : Form ι) (v : ι → Term Q I) :=
  Large I j a (fun x => Holds Q p (Lift.eval v x))

def more (f : Term Q I) (v : ι → Term Q I) : Option ι → Term Q I
  | none => f
  | some i => v i

theorem eval_more (f : Term Q I) (v : ι → Term Q I) (x) :
    Lift.eval (more f v) x = bindVar (f.get x) (Lift.eval v x) :=
  funext fun i => by cases i <;> rfl

namespace Scale
variable (d : Scale Q I R J j)
include d

theorem mono {P T : Z → Prop} (h : a ∈ J) (p : I.sep P ∈ Q) (t : I.sep T ∈ Q)
    (e : ∀ x ∈ I, P x → T x) : Large I j a P → Large I j a T := by
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
    ∀ x ∈ v 0, x ∈ v 1 → x ∈ v 2) := by firstOrder
  have r := d.lift (v := ![I,I.sep P,I.sep T]) c (by
    intro i; fin_cases i; exact d.small; exact small_mem p sep_subset; exact small_mem t sep_subset)
  exact r.mp (fun x i g => mem_sep.mpr ⟨i,e _ i (mem_sep.mp g).2⟩) _ (d.at_target h)

theorem drop {P T : Z → Prop} (h : a ∈ J) (k : b ∈ J) (p : I.sep P ∈ Q) (t : I.sep T ∈ Q)
    (e : ∀ x ∈ I, ∀ y ∈ I, P (pair x y) → T y) : Large I j (pair a b) P → Large I j b T := by
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, pair x y ∈ v 1 → y ∈ v 2) := by firstOrder
  have r := d.lift (v := ![I,I.sep P,I.sep T]) c (by
    intro i; fin_cases i; exact d.small; exact small_mem p sep_subset; exact small_mem t sep_subset)
  exact r.mp (fun _ i _ l g => mem_sep.mpr ⟨l,e _ i _ l (mem_sep.mp g).2⟩)
    _ (d.at_target h) _ (d.at_target k)

variable [Fintype ι]

theorem neg (h : a ∈ J) (p : Form ι) (v : ι → Term Q I) :
    TrueAt j a p.neg v ↔ ¬ TrueAt j a p v :=
  d.large_not h (Lift.point_mem d.source.1 d.lo p v)

theorem conj (h : a ∈ J) (p q : Form ι) (v : ι → Term Q I) :
    TrueAt j a (p.conj q) v ↔ TrueAt j a p v ∧ TrueAt j a q v :=
  d.large_and h (Lift.point_mem d.source.1 d.lo p v) (Lift.point_mem d.source.1 d.lo q v)

theorem exists_term (h : a ∈ J) (p : Form (Option ι)) (v : ι → Term Q I) :
    TrueAt j a p.ex v ↔ ∃ f, TrueAt j a p (more f v) := by
  constructor
  · intro u
    obtain ⟨f,y⟩ := Lift.select d.source d.lo p v
    exact ⟨f,d.mono h (Lift.point_mem d.source.1 d.lo p.ex v)
      (Lift.point_mem d.source.1 d.lo p (more f v))
      (by intro x i t; rw [eval_more]; exact y _ i t) u⟩
  rintro ⟨f,t⟩
  apply d.mono h (Lift.point_mem d.source.1 d.lo p (more f v))
    (Lift.point_mem d.source.1 d.lo p.ex v) _ t
  intro x i u
  rw [eval_more] at u
  exact ⟨_,f.maps i,u⟩

end Scale
end
end UniversalDet.Foundations.Lift
