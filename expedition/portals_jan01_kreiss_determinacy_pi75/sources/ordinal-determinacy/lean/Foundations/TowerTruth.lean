import Foundations.TowerChoose

/-! The truth rules of the uncollapsed generic ultrapower. In
particular, a single representative witnesses the existential case,
without any completeness assumption on the generic filter. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {α : Type}

def Witness (p : Form (Option α)) (W : Z) (v : α → Z) (z : Unit → Z) :=
  Holds W p (bindVar (z ()) v)

theorem witness_code (p : Form (Option α)) : Block.Code (Witness p) := by
  intro β f g
  exact Levy.witness_code p (fun i => i.elim0) f (g ())

def test (p : Form (Option α)) : Forcing.Binary α :=
  fun W v a y => At (Witness p) W v a (fun _ => y)

theorem test_code [Fintype α] (p : Form (Option α)) : Definable (test p) :=
  fun f x y => at_code (witness_code p) f x (fun _ => y)

theorem test_iff [Fintype α] (m : ModelsZF M) (p : Form (Option α)) (v : α → Rep M κ)
    (ha : a ∈ CountableIn M X) :
    test p M (tags v) a y ↔ Holds M p (bindVar y (interpret v a)) :=
  at_iff (R := Witness p) m v ha (fun _ => y)

theorem point_mem [Fintype α] (m : ModelsZF M) (hx : X ∈ M)
    (p : Form α) (v : α → Rep M κ) :
    (CountableIn M X).sep (fun a => Holds M p (interpret v a)) ∈ M := by
  let R := fun W (w : α → Z) (_ : Empty → Z) => Holds W p w
  have r : Block.Code R := fun f _ => Forcing.pure_expr p f
  let S := fun a => At R M (tags v) a Empty.elim
  have e : (CountableIn M X).sep (fun a => Holds M p (interpret v a)) =
      (CountableIn M X).sep S := by
    ext a
    simp only [mem_sep]
    exact and_congr_right fun h => (at_iff (R := R) m v h Empty.elim).symm
  rw [e]
  exact AtSeed.sep (at_code r some none Empty.elim) m (countable_in m hx) (tags_mem m v)

def Truth (M : Z) (κ : Ord) (g : Z) (p : Form α) (v : α → Rep M κ) :=
  Event M κ g fun a => Holds M p (interpret v a)

def cons (f : Rep M κ) (v : α → Rep M κ) : Option α → Rep M κ
  | none => f
  | some i => v i

theorem interpret_cons (f : Rep M κ) (v : α → Rep M κ) (a : Z) :
    interpret (cons f v) a = bindVar (f.get a) (interpret v a) :=
  funext fun i => by cases i <;> rfl

namespace Run
variable (u : Run M κ g)
include u

theorem neg [Fintype α] (p : Form α) (v : α → Rep M κ) :
    Truth M κ g (.neg p) v ↔ ¬ Truth M κ g p v := by
  obtain ⟨X,hx,k⟩ := common u.model.1 u.card v
  exact u.dichotomy hx (fun _ _ => by rw [k]) (point_mem u.model.1 (low hx) p v)

theorem conj (p q : Form α) (v : α → Rep M κ) :
    Truth M κ g (.conj p q) v ↔ Truth M κ g p v ∧ Truth M κ g q v :=
  ⟨fun h => ⟨Event.mono h (fun _ _ t => t.1),Event.mono h (fun _ _ t => t.2)⟩,
    fun h => Event.conj u h.1 h.2⟩

theorem exists_rep [Fintype α] (p : Form (Option α)) (v : α → Rep M κ) :
    Truth M κ g (.ex p) v ↔ ∃ f, Truth M κ g p (cons f v) := by
  have m := u.model.1
  constructor
  · intro h
    obtain ⟨X,hx,k⟩ := common m u.card v
    obtain ⟨f,e,w⟩ := representative u.model (test_code p) (tags_mem m v) hx
    refine ⟨f,Event.mono h ?_⟩
    intro a ha z
    have b := trace_count m ha (low hx)
    have l := test_iff (y := f.get (a ∩ X)) m p v b
    have j : f.get (a ∩ X) = f.get a := f.restrict (by rw [e]) a
    rw [k,j] at l
    rw [interpret_cons]
    apply l.mp
    rw [← j]
    apply w _ b
    obtain ⟨y,hy,r⟩ := z
    exact ⟨_,hy,(test_iff m p v b).mpr (by rwa [k])⟩
  rintro ⟨f,h⟩
  refine Event.mono h (fun a ha r => ?_)
  rw [interpret_cons] at r
  exact ⟨_,f.get_mem m ha,r⟩

end Run
end
end UniversalDet.Foundations.Tower
