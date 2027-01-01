import Continuum.RefineClub
namespace CanonicalContinuum.Stationary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

def Keeps (M V : Z) :=
  ∀ a ∈ V, a.IsOrdinal → Omega.Count V omegaZ a → Omega.Count M omegaZ a

theorem keeps_of_plays (o : ∀ α : UniversalDet.Ord, α.toZFSet ∈ V → α.toZFSet ∈ M)
    (u : OldPlays M V) : Keeps M V := by
  rintro a h z ⟨j,f,v,t,w⟩
  have k : a ∈ M := by rw [← z.toZFSet_rank_eq] at h ⊢; exact o _ h
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp t
  exact ⟨j,_,u _ k x v,t,w⟩

theorem count_up (s' : M ⊆ V) (u : Omega.Count M omegaZ a) : Omega.Count V omegaZ a := by
  obtain ⟨j,f,h,p⟩ := u
  exact ⟨j,f,s' h,p⟩

theorem often_agree (l : Tall M K μ) (r : Minor M V μ) (e : Keeps M V) :
    Often M omegaZ K R y ↔ Often V omegaZ K R y := by
  have s := r.ground.sub
  constructor
  · intro t C h c
    obtain ⟨D,f',d,z⟩ := l.refine r h c
    obtain ⟨a,j,p,q,v⟩ := t D f' d
    exact ⟨a,j,z p,count_up s q,v⟩
  intro t C h c
  obtain ⟨a,j,p,q,v⟩ := t C (s h) c
  exact ⟨a,j,p,e _ (s (r.1.1.trans _ l.mem j)) (l.ord.mem j) q,v⟩

theorem often_same (l : Tall M K μ) (r : Minor M V μ) (e : Keeps M V)
    (w : Minor N V μ) (z : Keeps N V) (k : μ.toZFSet ∈ M) :
    Often M omegaZ K R y ↔ Often N omegaZ K R y := by
  have t : K ∈ N := by
    have q := l.ord.toZFSet_rank_eq
    rw [← q]
    exact w.ground.ordinal (r.ground.sub (by rw [q]; exact l.mem))
  exact (often_agree l r e).trans (often_agree ((l.up r k).down w.ground.sub t) w z).symm

theorem colors_same (l : Tall M K μ) (r : Minor M V μ) (e : Keeps M V)
    (w : Minor N V μ) (z : Keeps N V) (k : μ.toZFSet ∈ M) (h : R ∈ N) :
    colors M K R ∈ N := by
  have p : K ∈ N := by
    have q := l.ord.toZFSet_rank_eq
    rw [← q]
    exact w.ground.ordinal (r.ground.sub (by rw [q]; exact l.mem))
  have eq : colors M K R = colors N K R := by
    ext x
    rw [colors,colors,mem_sep,mem_sep, often_same l r e w z k]
  exact eq.symm ▸ colors_mem w.1.1 p h
end
end CanonicalContinuum.Stationary
