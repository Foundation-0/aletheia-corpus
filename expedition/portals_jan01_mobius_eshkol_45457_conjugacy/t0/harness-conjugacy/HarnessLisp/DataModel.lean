import HarnessLisp.DataIso
import HarnessLisp.UniversalHarness
import HarnessLisp.Isomorphism

/-! Single-machine completeness. A format is a lossless numbering of
    data and snapshots by finite strings of binary structure. Only the
    empty snapshot is fixed. The two numberings are independent. -/
namespace HarnessLisp.DataModel
open DataFlow RichTree RichTree.X Unmarked Recovery

variable {M N : System}

/-- No reference machine, target placement, instruction roles,
    translation, external test predicate or behavioral quotient. -/
def Sufficient (M : System) := ∃ a : Format M, Complete a.run

theorem Format.recover (a : Format M) (s p x y t) :
    a.run (a.put s) (a.val p) (a.val x) (a.val y) (a.put t) ↔ M.run s p x y t := by
  simp only [Format.run,a.get_put,a.obj_val]

def toIso (a : Format M) (b : Format N) (q : DataIso.Match a.run b.run) : Iso M N where
  toHom := {
    code x := b.obj (q.code (a.val x))
    state s := b.get (a.put s)
    start := by rw [a.empty,← b.empty,b.get_put]
    run := by
      intro s p x y t h
      exact (q.calls ..).mp ((a.recover ..).mpr h)
  }
  invHom := {
    code y := a.obj (q.undo (b.val y))
    state t := a.get (b.put t)
    start := by rw [b.empty,← a.empty,a.get_put]
    run := by
      intro s p x y t h
      apply (q.calls (b.put s) (q.undo (b.val p)) (q.undo (b.val x))
        (q.undo (b.val y)) (b.put t)).mpr
      rw [q.right,q.right,q.right,b.recover]
      exact h
  }
  leftX x := by simp only [b.val_obj,q.left,a.obj_val]
  rightX y := by simp only [a.val_obj,q.right,b.obj_val]
  leftS s := by simp only [b.put_get,a.get_put]
  rightS t := by simp only [a.put_get,b.get_put]

theorem categorical (m : Sufficient M) (n : Sufficient N) : Nonempty (Iso M N) := by
  obtain ⟨a,h⟩ := m
  obtain ⟨b,k⟩ := n
  obtain ⟨q⟩ := DataIso.unique h k
  exact ⟨toIso a b q⟩

def pull (f : Iso M N) (b : Format N) : Format M where
  val x := b.val (f.toHom.code x)
  obj y := f.invHom.code (b.obj y)
  put s := b.put (f.toHom.state s)
  get t := f.invHom.state (b.get t)
  obj_val x := by rw [b.obj_val,f.leftX]
  val_obj y := by rw [f.rightX,b.val_obj]
  get_put s := by rw [b.get_put,f.leftS]
  put_get t := by rw [f.rightS,b.put_get]
  empty := by rw [f.toHom.start,b.empty]

/-- Pulling a numbering back along an isomorphism preserves its serialized calls. -/
theorem pull_run (f : Iso M N) (b : Format N) : (pull f b).run = b.run := by
  funext s p x y t
  apply propext
  constructor
  · intro r
    simpa only [pull,f.rightS,f.rightX] using f.toHom.run r
  · intro r
    exact f.invHom.run r

theorem invariant (f : Iso M N) (n : Sufficient N) : Sufficient M := by
  obtain ⟨b,h⟩ := n
  exact ⟨pull f b,(pull_run f b).symm ▸ h⟩

theorem iff_iso (n : Sufficient N) : Sufficient M ↔ Nonempty (Iso M N) :=
  ⟨fun m => categorical m n,fun ⟨f⟩ => invariant f n⟩

end HarnessLisp.DataModel
