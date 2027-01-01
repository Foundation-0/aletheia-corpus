import Continuum.Downward
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
namespace Def

theorem by_members {n : ℕ} {S : Z → Env (Option (Fin n)) → Prop}
    (m : ModelsZF M) (k : A ∈ M) (e : Expressible S) (v : Env (Fin n))
    (h : ∀ i, Def M T (v i)) (a : ∀ y ∈ M, S M (bindVar y v) ↔ y ∈ A) : Def M T A := by
  have c : Class M T A := ((Pred.of_code m e).constants h).change fun _ b => a _ (b ())
  exact c.define m k

theorem product (h : Def M T X) (b : Def M T Y) (m : ModelsZF M) : Def M T (prod X Y) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair x y) := by firstOrder
  exact by_members m (m.product h.1 b.1) e ![X,Y]
    (by intro i; fin_cases i; exact h; exact b) (fun _ _ => mem_prod.symm)

theorem power (h : Def M T X) (m : ModelsZF M) : Def M T (space M X) := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ x ∈ v none, x ∈ v (some 0)) := by firstOrder
  apply by_members m (m.power _ h.1) e (fun _ => X) (fun _ => h)
  intro y a
  rw [mem_inter,mem_powerset,and_iff_left a]
  exact ⟨fun k _ b => k _ b,fun k _ b => k b⟩

theorem union (h : Def M T X) (b : Def M T Y) (m : ModelsZF M) : Def M T (X ∪ Y) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none ∈ v (some 0) ∨ v none ∈ v (some 1)) := by firstOrder
  exact by_members m (m.un h.1 b.1) e ![X,Y]
    (by intro i; fin_cases i; exact h; exact b) (fun _ _ => mem_union.symm)

theorem singleton (h : Def M T X) (m : ModelsZF M) : Def M T ({X} : Z) :=
  by
    have e : Expressible (fun _ (v : Option (Fin 1) → Z) => v none = v (some 0)) := by firstOrder
    exact by_members m (m.sing h.1) e (fun _ => X) (fun _ => h) (fun _ _ => mem_singleton.symm)

theorem empty (m : ModelsZF M) : Def M T ∅ := by
  have e : Expressible (fun _ (v : Option (Fin 0) → Z) =>
      ∀ x ∈ v none, x ∈ x) := by firstOrder
  refine ⟨m.empty,((Pred.of_code m e).constants (f := Fin.elim0) (fun i => i.elim0)).change ?_⟩
  intro v _
  change (∀ x ∈ v (), x ∈ x) ↔ v () = ∅
  constructor
  · intro h
    ext x
    exact iff_of_false (fun k => mem_irrefl _ (h _ k)) (notMem_empty _)
  intro a x h
  rw [a] at h
  exact (notMem_empty _ h).elim

end Def
end
end CanonicalContinuum.Definition
