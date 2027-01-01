import Foundations.OrderEvent

/-! Definability and truth for the ordinal test, checking ground
parameters at the condition under consideration. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

def States (M P R N p a X : Z) :=
  ∃ x ∈ M, ∃ y ∈ M, Trace Collects M p a x ∧ Trace Collects M p X y ∧
    forces M P R p sentence ![N,x,y]

theorem states_code (p r n q a x : ι) :
    Expressible (fun W v => States W (v p) (v r) (v n) (v q) (v a) (v x)) := by
  unfold States
  iterate 2 apply Expressible.bound
  iterate 2 apply Expressible.conj (trace_code collects_code _ _ _)
  let k := fun i : ι => some (some i)
  have h := forces_code sentence (k p) (k r) (k q) ![k n,some none,none]
  have eq (v : Env (Option (Option ι))) :
      v ∘ ![k n,some none,none] = ![v (k n),v (some none),v none] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at h
  exact h

def Guard (M P R p a X : Z) :=
  ∀ H, Generic M P R H → p ∈ H → Event (extension M H) H a X

def names (P t a X : Z) : Fin 3 → Z := ![filterName P,check t a,check t X]

theorem names_in (b : Base M P R) (i : t ∈ P) (l : a ∈ M) (x : X ∈ M) :
    InModel M (names P t a X) := by
  intro j
  fin_cases j
  · exact filterName_mem b.model b.order.conditions
  · exact check_mem b.model (b.point i) l
  exact check_mem b.model (b.point i) x

theorem eval_names (b : Base M P R) (h : Generic M P R H) (i : t ∈ H)
    (l : a ∈ M) (x : X ∈ M) : UniversalDet.Holds (extension M H) sentence
      (val H ∘ names P t a X) ↔ Event (extension M H) H a X := by
  have w := names_in b (h.cond _ i) l x
  have e := Classical.choose_spec event_code _ (b.transitive H) (fun _ => False)
    (val H ∘ names P t a X) (fun j => (eval_extension M H _).mpr ⟨_,w j,rfl⟩)
  change _ ↔ Event _ (val H (filterName P)) (val H (check t a)) (val H (check t X)) at e
  rwa [val_filterName (fun _ k => h.cond _ k : H ⊆ P),val_check i,val_check i] at e

theorem states_iff (b : Base M P R) (cnt : (M : Set Z).Countable) (i : p ∈ P)
    (l : a ∈ M) (x : X ∈ M) :
    States M P R (filterName P) p a X ↔ Guard M P R p a X := by
  have u := b.point i
  have ht := check_mem b.model u l
  have hx := check_mem b.model u x
  have r := b.semantics cnt i sentence _ (names_in b i l x)
  constructor
  · rintro ⟨_,j,_,k,f,g,o⟩
    rw [(check_iff b.model u l j).mp f,(check_iff b.model u x k).mp g] at o
    exact fun _ h v => (eval_names b h v l x).mp (r.mp o _ h v)
  intro q
  exact ⟨_,ht,_,hx,(check_iff b.model u l ht).mpr rfl,(check_iff b.model u x hx).mpr rfl,
    r.mpr (fun _ h v => (eval_names b h v l x).mpr (q _ h v))⟩

theorem truth (b : Base M P R) (h : Generic M P R H) (l : a ∈ M) (x : X ∈ M)
    (e : Event (extension M H) H a X) : ∃ p ∈ H, Guard M P R p a X := by
  obtain ⟨t,i⟩ := h.nonempty
  have w := names_in b (h.cond _ i) l x
  obtain ⟨_,j,g⟩ := (b.truth h sentence _ w).mp ((eval_names b h i l x).mpr e)
  obtain ⟨p,k,u,v⟩ := h.directed _ i _ j
  refine ⟨_,k,?_⟩
  intro G f r
  have y := f.upward _ r _ (h.cond _ i) u
  exact (eval_names b f y l x).mp (b.sound f (f.upward _ r _ (h.cond _ j) v) _ _ w g)

end
end UniversalDet.Foundations.OrderTest
