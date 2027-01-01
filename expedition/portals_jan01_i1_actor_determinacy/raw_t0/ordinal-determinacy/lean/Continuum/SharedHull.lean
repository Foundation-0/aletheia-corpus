import Continuum.DoubleTables
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

structure Hull (Ω : Cardinal.{0}) (K : Z) (κ : UniversalDet.Ord) where
  M : Z
  N : Z
  pi : Z → Z
  top : UniversalDet.Ord
  D : UniversalDet.Ord → Z
  d : UniversalDet.Ord → UniversalDet.Ord
  T : Z
  point : UniversalDet.Ord
  collapse : Limit.Collapse M N pi top Ω.ord D (fun _ => K) d (fun _ => 0) T
  eq : Limit.up pi point = κ
  frame : Limit.Frame top D d point
  sep : Separates M

namespace Hull
variable (u₀ : Hull Ω K κ)

def ground := u₀.D u₀.point

theorem member : u₀.ground ∈ u₀.M :=
  u₀.collapse.inside _ u₀.frame.bound

theorem image : u₀.pi u₀.ground = K := u₀.collapse.stage _ u₀.frame.bound

def names (a : Set Z) := ∀ x ∈ a, Limit.Named u₀.M u₀.pi x

def wrap (p : u₀.pi P = X) (r : u₀.pi R = Y) (h : Presented s₀ u₀.M u₀.ground G P R) :
    Package Ω K κ s₀ X Y :=
  ⟨u₀.M,u₀.N,u₀.pi,u₀.top,u₀.D,u₀.d,u₀.T,u₀.point,P,R,G,
    u₀.collapse,u₀.eq,u₀.frame,p,r,h⟩

theorem choose (f : Flat Ω K κ) {a : Set Z} (c : a.Countable) :
    ∃ u : Hull Ω K κ, u.names a := by
  obtain ⟨M,N,π,θ,D,d,T,k,h,q,t,l,y,_⟩ := separating_frame f c (fun _ _ => False)
  exact ⟨⟨M,N,π,θ,D,d,T,k,h,q,t,l⟩,y⟩

def seen (s : Presentation) (X Y : Z) (B : UniversalDet.Ord → Prop) :=
  ∃ (P R G : Z) (p : u₀.pi P = X) (r : u₀.pi R = Y)
    (w : Presented s u₀.M u₀.ground G P R),
    (u₀.wrap p r w).Supported (B ∘ Limit.up u₀.pi)

theorem prepare (u : UnionOrder s₀ K X Y) (l : Laws X Y) (z : ∅ ∈ X)
    (t : Supports Ω K s₀ X Y B₀) :
    ∃ a : Set Z, a.Countable ∧ ∀ u : Hull Ω K κ, u.names a → u.seen s₀ X Y B₀ := by
  obtain ⟨a,c,q⟩ := t
  refine ⟨_,((c.insert Y).insert X).insert ∅,?_⟩
  intro w h
  obtain ⟨r,b,e⟩ := h _ (Or.inl rfl)
  obtain ⟨P,p,g⟩ := h _ (Or.inr (Or.inl rfl))
  obtain ⟨R,j,i⟩ := h _ (Or.inr (Or.inr (Or.inl rfl)))
  have k : r ∈ P := by rw [w.collapse.elem.mem b p,e,g]; exact z
  obtain ⟨G,d,_⟩ := w.collapse.toMap.through w.sep w.member p j
    (by rw [g,i]; exact l) (s := s₀) (by rw [w.image,g,i]; exact u) k
  exact ⟨P,R,G,g,i,d,q _ (w.wrap g i d) (fun _ x => h _ (.inr (.inr (.inr x))))⟩

end Hull
end
end CanonicalContinuum.Long
