import HarnessLisp.UniversalIso

/-! The isomorphism class is unique. Even when the state map is
    fixed pointwise, a complete system admits an automorphism with
    no fixed program value. -/
namespace HarnessLisp.UniversalSymmetry
open DataRoute DataModel Unmarked Recovery RichTree RichTree.X

theorem moved (A B : DataFlow.Field) (d x : X) :
    sizeOf (go A B d x) ≠ sizeOf x := by
  rcases edge A B d x with f|g
  · rw [f]
    exact (Nat.ne_of_lt (larger B (DataFlow.r d) d x)).symm
  · have h := larger A (DataFlow.l d) d (go A B d x)
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_eq h (congrArg sizeOf g.symm))

theorem free {M : System} (h : UniversalHarness.Complete M) :
    ∃ u : Aut M, (∀ s, u.toHom.state s = s) ∧ ∀ x, u.toHom.code x ≠ x := by
  obtain ⟨a,e,A,k⟩ := UniversalIso.strengthen h
  obtain ⟨d,rule⟩ := DataIso.direct (A := A) (B := A) e e k k
  let q : DataIso.Match a.run a.run :=
    ⟨_,_,DataIso.fixed (uniform_go A A) d,DataIso.fixed (uniform_back A A) d,
      DataRoute.left A A d,DataRoute.right A A d,rule⟩
  refine ⟨toIso a a q,a.get_put,?_⟩
  intro x eq
  have h := congrArg a.val eq
  change a.val (a.obj (go A A d (a.val x))) = a.val x at h
  rw [a.val_obj] at h
  exact moved A A d (a.val x) (congrArg sizeOf h)

theorem no_fixed_value {M : System} (h : UniversalHarness.Complete M) (x : M.X) :
    ¬ FixX M x := by
  obtain ⟨u,_,k⟩ := free h
  exact fun e => k x (e u)

theorem nonunique :
    ∃ f g : Aut T, (∀ s, f.toHom.state s = g.toHom.state s) ∧
      (∀ x, f.toHom.code x ≠ g.toHom.code x) ∧ f ≠ g := by
  obtain ⟨u,s,m⟩ := free UniversalIso.reference
  let i : Aut T := ⟨Hom.id T,Hom.id T,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨u,i,s,m,ne_of_apply_ne (fun a : Aut T => a.toHom.code nil) (m nil)⟩

end HarnessLisp.UniversalSymmetry
