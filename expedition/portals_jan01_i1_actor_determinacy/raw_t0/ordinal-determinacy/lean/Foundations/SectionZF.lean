import Foundations.SectionAxioms

/-! Replacement and ZF in each relativized constructible section. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet
variable {M X F : Z} {n : ℕ}

def Request (p : Form (Option (Option (Fin n)))) : Forcing.Binary (Option (Option (Fin n))) :=
  fun M v x y =>
    RelL M (v none) (v (some none)) y ∧
    Holds (sectionL M (v none) (v (some none))) p (bindVar y (bindVar x (v ∘ some ∘ some)))

theorem request_code (p : Form (Option (Option (Fin n)))) : Forcing.Definable (Request p) := by
  intro β f x y
  apply Expressible.conj (rel_code _ _ _)
  let g : Option (Option (Fin n)) → β := fun i => Option.elim i y (fun j =>
    Option.elim j x (f ∘ some ∘ some))
  refine Block.change (truth_code (Forcing.erase p) (f none) (f (some none)) g) ?_
  intro W v
  have eq : v ∘ g = bindVar (v y) (bindVar (v x) ((v ∘ f) ∘ some ∘ some)) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [eq,Forcing.erase_eq]
  rfl

theorem range_code (p : Form (Option (Option (Fin n)))) :
    Expressible (fun W (w : Option (Option (Fin n)) → Z) =>
      ∃ x ∈ w (some none), Holds W p (bindVar (w none) (bindVar x (w ∘ some ∘ some)))) := by
  apply Expressible.bounded
  let g : Option (Option (Fin n)) → Option (Option (Option (Fin n))) :=
    fun i => Option.elim i (some none) (fun j => Option.elim j none (some ∘ some ∘ some))
  refine Block.change (Forcing.pure_expr p g) ?_
  intro W r
  have eq : r ∘ g = bindVar (r (some none)) (bindVar (r none) ((r ∘ some) ∘ some ∘ some)) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [eq]
  rfl

theorem replaces (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (tx : X.IsTransitive) :
    Replaces (sectionL M X F) := by
  intro n p v hv a ha tot
  let J := sectionL M X F
  let B := J.sep fun y => ∃ x ∈ a, Holds J p (bindVar y (bindVar x v))
  have hv' : InModel M (bindVar X (bindVar F v)) := by
    rintro (_|(_|i))
    · exact hx
    · exact hf
    exact subset _ _ _ (hv i)
  obtain ⟨D,hd,w⟩ := Forcing.collection m (subset _ _ _ ha) (T := Request p) (request_code p) hv'
  refine ⟨B,write m hx hf tx hd ?_ (range_code p) (bindVar a v)
    (by rintro (_|i); exact ha; exact hv i) (fun _ => mem_sep),fun _ => mem_sep⟩
  intro y h
  obtain ⟨hy,x,k,u⟩ := mem_sep.mp h
  obtain ⟨z,hz,r,s⟩ := w x k ⟨y,(mem_sep.mp hy).1,(mem_sep.mp hy).2,u⟩
  have eq := (tot x k).unique ⟨hy,u⟩ (show z ∈ J ∧ Holds J p (bindVar z (bindVar x v))
    from ⟨mem_sep.mpr ⟨m.trans _ hd hz,r⟩,s⟩)
  rwa [eq]

theorem model (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (tx : X.IsTransitive) :
    ModelsZF (sectionL M X F) where
  trans := transitive m hx hf tx
  empty := by simpa using ordinal m hx hf tx (α := 0) (by simpa using m.empty)
  pair := fun _ h _ k => pairing m hx hf tx h k
  union := fun _ h => unions m hx hf tx h
  power := fun _ h => power m hx hf tx h
  infinity := omegaZ_eq ▸ (ordinal m hx hf tx (α := Ordinal.omega0) m.omega_mem :
    omegaZ ∈ sectionL M X F)
  sep := separates m hx hf tx
  repl := replaces m hx hf tx

end
end UniversalDet.Foundations.Construct

namespace UniversalDet.Foundations.Berkeley
open Construct
variable {M d : Z}

def component (M d : Z) := sectionL M (base (sets M d)) (filter M d)

theorem component_zf (m : ModelsZF M) (hd : d ∈ M) : ModelsZF (component M d) :=
  model m (base_in m (sets_in m hd)) (filter_in m hd) (base_trans M d)

theorem component_filter (m : ModelsZF M) (hd : d ∈ M) {a : Z} (ha : a ∈ component M d) :
    a ∩ filter M d ∈ component M d :=
  amenable m (base_in m (sets_in m hd)) (filter_in m hd) (base_trans M d) ha

end UniversalDet.Foundations.Berkeley
