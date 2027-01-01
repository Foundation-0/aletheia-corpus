import Continuum.CrossGeneric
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

open UniversalDet.Successor
variable {Q T₁ : Z} {a₀ : Set Z}

theorem from_links {c : Package Ω K κ s₀ P R}
    (h : c.Supported B₀) (a : CriticalLinks c.θ (c.D c.κ) B₀ δ) :
    Successor.Tag s₀ c.M (c.D c.κ) c.carrier c.relation δ := by
  obtain ⟨X,Y,t,k⟩ := h.links.2 _ a.1 a.2.1
  exact ⟨h.small _ a.1 a.2.1,X,Y,t,k.toCutOrder,fun _ g =>
    ⟨(c.restore g).extendible h.links h.structured a,
      (c.restore g).structure_estimates k (h.structured _ a.1 a.2.1 _ _ _ k) a.2.1⟩⟩

structure Restores (s : Presentation) (U D G P R : Z) : Prop where
  exterior : (U : Set Z).Countable
  basis : Basis D
  present : Presented s U D G P R
  common : CommonCuts s U D P R
  cuts : CofinalCuts s D G P R
  closed : LiteralClosed D P R
  joins : Splices s D P R

namespace Restores
variable {s : Presentation} (w₀ : Restores s U D G P R)
include w₀
theorem count : (D : Set Z).Countable :=
  w₀.exterior.mono fun _ h => w₀.present.trans _ w₀.present.ground h

theorem zfc : ModelsZFC (extension D G) := w₀.present.model w₀.cuts

theorem large : UnboundedExtendibles (extension D G) := large_of_common w₀.present w₀.common

theorem old : OldPlays D (extension D G) := w₀.present.old w₀.basis.dc w₀.cuts

theorem prefixes : Referee.Prefixes D (extension D G) :=
  Referee.prefixes w₀.present w₀.cuts w₀.basis.dc w₀.count

end Restores

structure Linked (s t : Presentation) (U D G P R H Q T : Z) : Prop where
  left : Restores s U D G P R
  right : Restores t U D H Q T
  across : Across t D Q T G H
  back : Across s D P R H G
  simultaneous : ∀ i : UniversalDet.Ord, i.toZFSet ∈ D →
    ∃ δ > i, Successor.Tag s U D P R δ ∧ Successor.Tag t U D Q T δ

theorem Linked.symm (h : Linked s₀ s₁ U D G P R H Q T) :
    Linked s₁ s₀ U D H Q T G P R := by
  refine ⟨h.right,h.left,h.back,h.across,?_⟩
  intro i x
  obtain ⟨δ,t,a,b⟩ := h.simultaneous i x
  exact ⟨δ,t,b,a⟩

theorem restores {c : Package Ω K κ (presentation (iteration_code φ)) X Y}
    (h : c.Supported B₀) : Restores (presentation (iteration_code φ)) c.M
        (c.D c.κ) c.G c.carrier c.relation := by
  have z := (complete φ).structural (iteration_code φ) h.basis c.presented.union
    (Limit.laws c.presented.order)
  exact ⟨c.collapse.count,h.basis,c.presented,h.common,h.cuts,z.1,z.2⟩

abbrev pres (φ : Form (Fin 1)) := presentation (iteration_code φ)

theorem Hull.linked {u : Hull Ω K κ}
    (a : u.seen (pres φ) X Y B₀) (b : u.seen (pres ψ) A B B₀) :
    ∃ G P R H Q T, Linked (pres φ) (pres ψ) u.M u.ground G P R H Q T ∧
      u.pi P = X ∧ u.pi R = Y ∧ u.pi Q = A ∧ u.pi T = B := by
  obtain ⟨P,R,G,p,r,w,h⟩ := a
  obtain ⟨Q,T,I,q,t,z,l⟩ := b
  obtain ⟨H,g,across⟩ := across_generic z u.collapse.count G
  have k := l.restore g
  have back := across_reverse w (u.wrap q t z |>.restore g).presented
    h.cuts k.cuts u.collapse.count across
  refine ⟨G,P,R,H,Q,T,⟨restores h,restores k,across,back,?_⟩,p,r,q,t⟩
  intro i v
  obtain ⟨δ,lt,x,y,j⟩ := h.links.1 _ (((u.wrap p r w).point_iff i).mpr v)
  exact ⟨δ,lt,from_links h ⟨x,y,j⟩,from_links k ⟨x,y,j⟩⟩
end
end CanonicalContinuum.Long
