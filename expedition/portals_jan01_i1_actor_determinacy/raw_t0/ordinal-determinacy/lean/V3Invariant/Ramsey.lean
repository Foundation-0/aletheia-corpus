import V3Invariant.Run
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
namespace Ramsey
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

theorem Arity.bounded (h : Arity n X) (s : X ⊆ i) (o : i.IsOrdinal) (q : i.Nonempty) :
    ∃ b ∈ i, X ⊆ insert b b := by
  cases n with
  | zero =>
    obtain ⟨b,t⟩ := q
    exact ⟨b,t,h.zero.symm ▸ empty_subset _⟩
  | succ n =>
    obtain ⟨b,t,r⟩ := h.top s o
    exact ⟨b,s t,fun _ e=>mem_insert_iff.mpr (r _ e)⟩

theorem lower (m : ModelsZF M) (k : Λ ∈ M) (z : H ⊆ Λ)
    (r : ∀ i ∈ H, ∃ b ∈ i, i ∈ diagonal M Λ U F)
    (v : X ⊆ H) (h : Arity (n+1) X) :
    ∃ Y, Y ⊆ H ∧ Arity n Y ∧ (X ∈ F ↔ Y ∈ reduce M Λ U F) := by
  have s : X ⊆ Λ := fun _ t=>z (v t)
  have o := isOrdinal_toZFSet κ
  obtain ⟨i,a,p⟩ := h.top s o
  let Y := X \ {i}
  have y := h.erase a
  have yi : Y ⊆ i := by
    intro x t
    obtain ⟨b,d⟩ := mem_sdiff.mp t
    exact (p _ b).resolve_left (fun e=>d (mem_singleton.mpr e))
  have yl : Y ⊆ Λ := fun _ t=>o.mem_trans (yi t) (s a)
  have ym : Y ∈ M := Forcing.finite_mem m y.finite (fun _ t=>m.trans _ k (yl t))
  obtain ⟨b,t,q⟩ := r _ (v a)
  obtain ⟨c,j,l⟩ := y.bounded yi (o.mem (s a)) ⟨_,t⟩
  have row := (mem_sep.mp q).2 _ j
  have g := (mem_sep.mp row).2 _ (TA.mem_powers.mpr ⟨ym,l⟩)
  have e : insert i Y = X := by
    ext x
    rw [mem_insert_iff,mem_sdiff,mem_singleton]
    refine ⟨fun d=>d.elim (fun k=>k.symm ▸ a) And.left,fun d=>?_⟩
    exact or_iff_not_imp_left.mpr fun n=>⟨d,n⟩
  refine ⟨Y,fun _ j=>v (mem_sdiff.mp j).1,y,?_⟩
  have d := (mem_sep.mp g).2
  rw [show insert i (X \ {i}) = X from e] at d
  rw [reduce,mem_sep,and_iff_right (TA.mem_powers.mpr ⟨ym,yl⟩)]
  exact d

def Homogeneous (H F : Z) := ∀ n : ℕ, ∀ X Y : Z,
  X ⊆ H → Y ⊆ H → Arity n X → Arity n Y → (X ∈ F ↔ Y ∈ F)

theorem homogeneous (m : ModelsZFC M) (k : Application.Inaccessible M κ)
    (u : OrdNormal M Λ U) (f : F ∈ M) : ∃ H ∈ U, Homogeneous H F := by
  obtain ⟨H,h,G,_,t,v,r⟩ := simultaneous m k u f
  refine ⟨H,h,?_⟩
  intro n
  suffices p : ∀ j : ℕ, ∀ X Y : Z, X ⊆ H → Y ⊆ H → Arity n X → Arity n Y →
      (X ∈ G j ↔ Y ∈ G j) by rw [← t]; exact p 0
  induction n with
  | zero => intro j X Y _ _ a b; rw [a.zero,b.zero]
  | succ n ih =>
    intro j X Y x y a b
    obtain ⟨P,p,l,d⟩ := lower m.1 k.cardinal.1 (u.parts h).2 (r j) x a
    obtain ⟨Q,q,e,g⟩ := lower m.1 k.cardinal.1 (u.parts h).2 (r j) y b
    rw [d,g,← v]
    exact ih _ P Q p q l e

theorem increasing (m : ModelsZF M) (k : Omega.Big M κ)
    (x : H ∈ M) (s : H ⊆ Λ) (l : Omega.Unbounded Λ H) :
    Cutoffs.OrderType M H Λ := by
  obtain ⟨B,⟨b,o,F,f,g,t,r⟩,_⟩ := Cutoffs.enumeration m k.card.1 (isOrdinal_toZFSet _) x s
  have h : B ⊆ Λ := by
    have a : ∀ i ∈ B, i ⊆ ev F i := by
      intro i
      induction i using ZFSet.inductionOn with
      | _ i ih =>
        intro u j d
        have v := o.mem_trans d u
        have z := (r j v i u).mp d
        have a := (isOrdinal_toZFSet κ).mem (s (value g u))
        rcases ((o.mem v).subset_iff_eq_or_mem (a.mem z)).mp (ih j d v) with e|e
        · rwa [e]
        exact a.mem_trans e z
    intro i u
    have v := s (value g u)
    rcases ((o.mem u).subset_iff_eq_or_mem ((isOrdinal_toZFSet κ).mem v)).mp (a i u) with t|t
    · rwa [t]
    exact (isOrdinal_toZFSet κ).mem_trans t v
  rcases (o.subset_iff_eq_or_mem (isOrdinal_toZFSet κ)).mp h with e|e
  · rw [← e]
    exact ⟨b,o,F,f,g,t,r⟩
  obtain ⟨β,a,rfl⟩ := Ordinal.mem_toZFSet_iff.mp e
  obtain ⟨δ,i,q⟩ := k.reg β a F f (Companion.widen s g)
  obtain ⟨y,_,c,z⟩ := l _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr i)
  obtain ⟨j,p,rfl⟩ := t y z
  exact (mem_irrefl _ (q _ p _ (entry g p) c)).elim

theorem measure_enumeration (m : ModelsZF M) (k : Omega.Big M κ)
    (u : OrdNormal M Λ U) (h : H ∈ U) : Cutoffs.OrderType M H Λ := by
  apply increasing m k (u.parts h).1 (u.parts h).2
  intro x a
  obtain ⟨y,b,c,d⟩ := u.somewhere h (u.tails _ a)
  exact ⟨_,b,(mem_sep.mp d).2,c⟩

end Ramsey
end
end V3Invariant
