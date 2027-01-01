import Continuum.LinkedRestorations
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

structure Copy (u : Hull Ω K κ) (V : Z) : Prop where
  mem : V ∈ u.M
  eq : u.pi V = V₀
  model : ModelsZFC V
  count : (V : Set Z).Countable
  large : UnboundedExtendibles V
  map : Limit.Map V V₀ u.pi
  ords : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V ↔ i < u.top

theorem copy_tables (v : Vopenka Ω) :
    ∃ a : Set Z, a.Countable ∧ ∀ (K : Z) (κ : UniversalDet.Ord) (u : Hull Ω K κ),
      u.names a → ∃ V, Copy u V := by
  have t := flat_tower (base_stage v.1) (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le)
  obtain ⟨_,h⟩ := Exterior.initial (E := fun _ => V₀) v rfl
  obtain ⟨L,l⟩ := h.ladders t.lim.pos
  let a := Limit.table Ω.ord (fun _ => V₀)
  let b := Limit.table Ω.ord (fun _ => (0 : UniversalDet.Ord).toZFSet)
  refine ⟨_,((ladderNames_countable L).insert b).insert a,?_⟩
  intro K κ u y
  obtain ⟨D,T,h⟩ := tables_exist (E := fun _ => V₀) u.collapse.toHeight (y a (.inl rfl))
  obtain ⟨d,c⟩ := collapse_bounds h t (y b (.inr (.inl rfl)))
  have e := Seed.inner_map c.toMap (c.inside _ c.limit.pos) (by
    rw [c.origin]
    exact base_zf v.1)
  rw [c.origin] at e
  exact ⟨D 0,c.inside _ c.limit.pos,c.origin,Exterior.zfc c v rfl,c.stage_count c.limit.pos,
    Exterior.unbounded c.collapsed (Exterior.descend c L l (fun _ i => y _ (.inr (.inr i)))),
    e,fun i => (c.ords c.limit.pos i).symm⟩

theorem linked_hull (v : Vopenka Ω) (r : GraphStage Ω J K ρ δ)
    (φ ψ : Form (Fin 1)) (cnt : a₀.Countable) :
    ∃ (κ : UniversalDet.Ord) (u : Hull Ω K κ) (V G P R H Q T : Z),
      Copy u V ∧ u.names a₀ ∧ Linked (pres φ) (pres ψ) u.M u.ground G P R H Q T := by
  obtain ⟨b,⟨κ,f⟩,_⟩ := r.basis v
  obtain ⟨S,w⟩ := system φ b
  obtain ⟨S',w'⟩ := system ψ b
  obtain ⟨B,i,j⟩ := r.tables v (complete _) (complete _) w w'
  obtain ⟨a,l,x⟩ := Hull.prepare (κ := κ) w.union w.laws w.zero i
  obtain ⟨d,t,z⟩ := Hull.prepare (κ := κ) w'.union w'.laws w'.zero j
  obtain ⟨e,p,q⟩ := copy_tables v
  obtain ⟨u,n⟩ := Hull.choose f (l.union (t.union (p.union cnt)))
  obtain ⟨V,h⟩ := q _ _ u (fun _ y => n _ (.inr (.inr (.inl y))))
  obtain ⟨G,P,R,H,Q,T,k,_⟩ := Hull.linked (φ := φ) (ψ := ψ)
    (x u (fun _ y => n _ (.inl y))) (z u (fun _ y => n _ (.inr (.inl y))))
  exact ⟨κ,u,V,G,P,R,H,Q,T,h,fun _ y => n _ (.inr (.inr (.inr y))),k⟩
end
end CanonicalContinuum.Long
