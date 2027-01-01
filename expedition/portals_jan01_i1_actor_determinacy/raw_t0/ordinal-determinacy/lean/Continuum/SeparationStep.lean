import Continuum.Quantifiers
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q : Z}
variable {α β : Type} {T : Z → Prop} {Q : Env α → Prop}

abbrev Query (β : Type) := Z → Env β → Z → Prop
def Bounded (e : Query β) :=
  Expressible (fun _ (v : Env (Option (Option β))) =>
    e (v (some none)) (fun j => v (some (some j))) (v none))

def Direct (M : Z) (e : Query β) (x y : Z) :=
  ∃ A ∈ M, ∃ w, InModel M w ∧ y = A.sep (e x w)

variable {e : Query β} [Finite β]

theorem Bounded.separate (b : Bounded e) (m : ModelsZF M) (a : A ∈ M)
    (h : x ∈ M) {w : Env β} (u : InModel M w) : A.sep (e x w) ∈ M := by
  have k := u.cons h
  have s : Pred M (fun _ => True) (fun v : Env Unit => e x w (v ())) :=
    (Pred.of_code m b).constants (f := bindVar x w) (fun i => parameter (k i) trivial)
  obtain ⟨n,φ,v,g,_,r⟩ := Pred.unpack (S := e x w) s
  have l : A.sep (e x w) = A.sep (fun i => Holds M φ (bindVar i v)) := by
    ext i
    rw [mem_sep,mem_sep]
    exact and_congr_right fun j => (r _ (m.trans _ a j)).symm
  rw [l]
  exact m.sep n φ v g _ a

theorem Direct.generates (h : Direct M e x y) (b : Bounded e) : Generates M x y := by
  obtain ⟨A,a,w,p,rfl⟩ := h
  exact fun _ m s i => b.separate m (s a) i (fun j => s (p j))

theorem Bounded.test (b : Bounded e) (m : ModelsZF V) (f : Class V T M) (u : M ⊆ V)
    (i j : α) : Pred V T (fun v : Env α => Direct M e (v i) (v j)) := by
  let L := (Option α) ⊕ β
  let r : Option (Option β) → Option L :=
    fun a => a.elim none fun d => d.elim (some (Sum.inl (some i))) (fun k => some (Sum.inr k))
  have h := (Pred.of_code (T := T) m b).relabel r
  have s : Pred V T (fun v : Env (Option L) => v none ∈ v (some (Sum.inl none))) :=
    Pred.pure (.mem none (some (Sum.inl none)))
  have t : Pred V T (fun v : Env (Option L) => v none ∈ v (some (Sum.inl (some j)))) :=
    Pred.pure (.mem none (some (Sum.inl (some j))))
  apply (((t.iff (s.conj h)).all.params f u).groundExists f u).change
  intro v hv
  change (∃ A ∈ M, ∃ w, InModel M w ∧ ∀ z ∈ V, z ∈ v j ↔ z ∈ A ∧ e (v i) w z) ↔ _
  constructor
  · rintro ⟨A,a,w,k,l⟩
    refine ⟨A,a,w,k,?_⟩
    ext z
    rw [mem_sep]
    exact ⟨fun p => (l _ (m.trans _ (hv j) p)).mp p,
      fun p => (l _ (m.trans _ (u a) p.1)).mpr p⟩
  rintro ⟨A,a,w,k,l⟩
  exact ⟨A,a,w,k,fun z _ => by rw [l,mem_sep]⟩
end
end CanonicalContinuum.Definition
