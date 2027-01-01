import Continuum.Parameters
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}

theorem Pred.iff {S : Env α → Prop} (h : Pred M T Q) (k : Pred M T S) :
    Pred M T (fun v => Q v ↔ S v) := by
  apply ((h.conj k.neg).neg.conj (k.conj h.neg).neg).change
  intro v _
  exact ⟨fun i => ⟨fun a => Classical.byContradiction fun b => i.1 ⟨a,b⟩,
    fun a => Classical.byContradiction fun b => i.2 ⟨a,b⟩⟩,fun i =>
      ⟨fun j => j.2 (i.mp j.1),fun j => j.2 (i.mpr j.1)⟩⟩

theorem Pred.all {S : Env (Option α) → Prop} (h : Pred M T S) :
    Pred M T (fun v => ∀ x ∈ M, S (bindVar x v)) := by
  apply h.neg.bind.neg.change
  intro v _
  exact ⟨fun k x a => Classical.byContradiction fun n => k ⟨x,a,n⟩,
    fun k ⟨x,a,n⟩ => n (k _ a)⟩

theorem Def.members (d : Def M T A) : Class M T A := by
  have h : Pred M T (fun v : Env (Option Unit) => v (some ()) ∈ v none) :=
    Pred.pure (.mem (some ()) none)
  exact h.fix d

theorem Class.define (m : ModelsZF M) (h : Class M T A) (k : A ∈ M) : Def M T A := by
  have a : Pred M T (fun v : Env (Option Unit) => v none ∈ v (some ())) :=
    Pred.pure (.mem none (some ()))
  have b : Pred M T (fun v : Env (Option Unit) => v none ∈ A) := h.relabel (fun _ => none)
  refine ⟨k,(a.iff b).all.change ?_⟩
  intro v hv
  change (∀ x ∈ M, x ∈ v () ↔ x ∈ A) ↔ v () = A
  refine ⟨fun r => ?_,fun e x _ => by rw [e]⟩
  ext x
  exact ⟨fun p => (r _ (m.trans _ (hv ()) p)).mp p,fun p => (r _ (m.trans _ k p)).mpr p⟩

theorem Class.capture (m : ModelsZF M) (h : Class M T A) (k : Y ∈ M) (u : A ⊆ Y) :
    Def M T A := by
  obtain ⟨n,φ,v,w,_,l⟩ := Pred.unpack (S := fun y => y ∈ A) h
  apply h.define m
  have e : A = Y.sep (fun x => Holds M φ (bindVar x v)) := by
    ext x
    rw [mem_sep]
    exact ⟨fun a => ⟨u a,(l _ (m.trans _ k (u a))).mpr a⟩,
      fun a => (l _ (m.trans _ k a.1)).mp a.2⟩
  rw [e]
  exact m.sep n φ v w _ k

theorem Def.check_name (m : ModelsZF M) (a : Def M T t) (b : Def M T x) :
    Def M T (check t x) := by
  have e := Pred.of_code (T := T) m (trace_code collects_code (α := Option (Option Unit))
    none (some none) (some (some ())))
  exact ⟨check_mem m a.1 b.1,((e.fix a).fix b).change fun _ h => check_iff m a.1 b.1 (h ())⟩

end
end CanonicalContinuum.Definition
