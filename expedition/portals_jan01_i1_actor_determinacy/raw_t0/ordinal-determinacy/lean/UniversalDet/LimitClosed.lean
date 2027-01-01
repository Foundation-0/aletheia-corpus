import UniversalDet.LimitPresented
import UniversalDet.ClosedOrder

/-!
# Countable closure and dependent choice after collapse

LiteralClosed concerns just lists whose graphs belong to the named
ground D. P and R are exterior set parameters and need not lie in D.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code Forcing
variable {M N P R D : Z} {π : Z → Z}

def Path (B E f w o a : Z) : Prop :=
  IsFunc w B f ∧ pair o a ∈ f ∧
    ∀ i ∈ w, ∀ k ∈ w, Succ i k → ∀ x ∈ B, ∀ y ∈ B,
      pair i x ∈ f → pair k y ∈ f → pair x y ∈ E

def Paths (D w o : Z) : Prop :=
  ∀ B ∈ D, ∀ E ∈ D, (∀ x ∈ B, ∃ y ∈ B, pair x y ∈ E) →
    ∀ a ∈ B, ∃ f ∈ D, Path B E f w o a

theorem path_code :
    Expressible (fun _ (v : Fin 3 → Z) => Paths (v 0) (v 1) (v 2)) := by
  unfold Paths Path Succ
  firstOrder

theorem paths_iff : Paths D omegaZ (natZ 0) ↔ DC D := by
  constructor
  · intro h B hb E he total a
    obtain ⟨f,hf,hfun,start,step⟩ := h B hb E he total a.val a.property
    obtain ⟨p,rfl⟩ := isFunc_iff_play.mp hfun
    exact ⟨p,hf,Subtype.ext ((seqZ_apply _ _ _).mp start),
      fun i => step _ (natZ_in_omega i) _ (natZ_in_omega (i+1)) ((succ_iff _ _).mpr rfl)
        _ (p i).property _ (p (i+1)).property ((seqZ_apply _ _ _).mpr rfl)
        ((seqZ_apply _ _ _).mpr rfl)⟩
  · intro h B hb E he total a ha
    obtain ⟨f,hf,start,step⟩ := h B hb E he total ⟨a,ha⟩
    refine ⟨_,hf,play_isFunc f,(seqZ_apply _ _ _).mpr (congrArg Subtype.val start),?_⟩
    intro i hi k _ hik x _ y _ hix hky
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (succ_iff _ _).mp hik
    obtain rfl := (seqZ_apply _ _ _).mp hix
    obtain rfl := (seqZ_apply _ _ _).mp hky
    exact step n

theorem Stage.dependent {Ω : Cardinal.{0}} (s : Stage Ω D) : DC D := by
  intro B hb E _ total a
  obtain ⟨f,hf,funct,start,step⟩ :=
    s.dc hb (fun x y => pair x y ∈ E) total a.property
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp funct
  exact ⟨p,hf,Subtype.ext ((seqZ_apply _ _ _).mp start),
    fun n => step _ _ _ ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl)⟩

def Lists (D P R w : Z) : Prop :=
  ∀ f ∈ D, IsFunc w P f →
    (∀ i ∈ w, ∀ k ∈ w, Succ i k → ∀ x ∈ P, ∀ y ∈ P,
      pair i x ∈ f → pair k y ∈ f → pair y x ∈ R) →
    ∃ r ∈ P, ∀ i ∈ w, ∀ x ∈ P, pair i x ∈ f → pair r x ∈ R

theorem lists_code :
    Expressible (fun _ (v : Fin 4 → Z) => Lists (v 0) (v 1) (v 2) (v 3)) := by
  unfold Lists Succ
  firstOrder

theorem lists_iff : Lists D P R omegaZ ↔ LiteralClosed D P R := by
  constructor
  · intro h f hf step
    have desc : ∀ i ∈ omegaZ, ∀ k ∈ omegaZ, Succ i k → ∀ x ∈ P, ∀ y ∈ P,
        pair i x ∈ playZ f → pair k y ∈ playZ f → pair y x ∈ R := by
      intro i hi k _ hik x _ y _ hix hky
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (succ_iff _ _).mp hik
      obtain rfl := (seqZ_apply _ _ _).mp hix
      obtain rfl := (seqZ_apply _ _ _).mp hky
      exact step n
    obtain ⟨r,hr,below⟩ := h _ hf (play_isFunc f) desc
    exact ⟨r,hr,fun n => below _ (natZ_in_omega n) _ (f n).property ((seqZ_apply _ _ _).mpr rfl)⟩
  · intro h f hf funct step
    obtain ⟨p,rfl⟩ := isFunc_iff_play.mp funct
    obtain ⟨r,hr,below⟩ := h p hf (fun i => step _ (natZ_in_omega i)
      _ (natZ_in_omega (i+1)) ((succ_iff _ _).mpr rfl)
      _ (p i).property _ (p (i+1)).property ((seqZ_apply _ _ _).mpr rfl)
      ((seqZ_apply _ _ _).mpr rfl))
    refine ⟨r,hr,?_⟩
    intro i hi x _ hix
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (seqZ_apply _ _ _).mp hix
    exact below n

namespace Map
variable (e : Map M N π)
include e

theorem dependent (hd : D ∈ M) : DC D ↔ DC (π D) := by
  let v := ![D,omegaZ,natZ 0]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact hd
    · exact e.omega
    · exact e.left _ e.omega (natZ_in_omega 0)
  have he : Paths D omegaZ (natZ 0) ↔ Paths (π D) (π omegaZ) (π (natZ 0)) :=
    path_code.transfer e.elem e.left e.right v hv
  rwa [e.fix,e.nat,paths_iff,paths_iff] at he

theorem literal (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M) :
    LiteralClosed D P R ↔ LiteralClosed (π D) (π P) (π R) := by
  let v := ![D,P,R,omegaZ]
  have hv : InModel M v := by
    intro k
    fin_cases k
    · exact hd
    · exact hp
    · exact hr
    · exact e.omega
  have he : Lists D P R omegaZ ↔ Lists (π D) (π P) (π R) (π omegaZ) :=
    lists_code.transfer e.elem e.left e.right v hv
  rwa [e.fix,lists_iff,lists_iff] at he

end Map

namespace PresentedFrame
variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord}
    (c : PresentedFrame s E g Θ K P R)

theorem dependent (h : DC (E K)) : DC (c.D c.κ) := by
  apply (c.collapse.dependent c.presented.ground).mpr
  rwa [c.stage]

theorem literal (h : LiteralClosed (E K) P R) : LiteralClosed (c.D c.κ) c.carrier c.relation := by
  apply (c.collapse.literal c.presented.ground c.presented.order.conditions c.presented.order.order).mpr
  rwa [c.stage,c.carrier_eq,c.relation_eq]

end PresentedFrame
end
end UniversalDet.Limit
