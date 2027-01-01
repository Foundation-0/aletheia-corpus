import Continuum.PriorCuts

/- Lift the retained links at the actual cuts and derive the simultaneous comparison tags. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

local notation "P₀" => Family.carrier K σ
local notation "R₀" => Family.relation K σ
local notation "P₁" => Stages.Data.P (σ δ)
local notation "R₁" => Stages.Data.R (σ δ)

local notation "V₂" => extension K G

theorem witness (l : Seed.Link K src (rankIn K d) δ jmp j)
    (h : η < b) (p : b < jmp) (k : η.toZFSet ∈ K) : LiftedWitness K δ η := by
  have a := rankIn_iff.mpr ⟨k,(Ordinal.rank_toZFSet _).trans_lt h⟩
  have e := rank_restrict (combined l) l.critical.source l.outer.trans a
  rw [nested h.le] at e
  exact ⟨_,j,l.outer.rankOrdinal ((combined l).maps a),
    l.outer.restrictGraph l.graph (l.outer.rank_mem k) (fun _ v =>
      rankIn_iff.mpr ⟨(rankIn_iff.mp v).1,(rankIn_iff.mp v).2.trans h⟩),
    e,l.critical.fixed,by rw [l.height]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (h.trans p)⟩

namespace Run
variable (w : Run W K ρ τ φ σ)
include w

theorem small (u : CriticalLinks K.rank K (Adequate W K) δ) :
    SmallCuts (presentation w.sys.code) K P₀ R₀ δ := by
  intro η h
  have a := w.input.toInnerWorld
  obtain ⟨i,k,v,x⟩ := prior a u h
  have e := a.cut u.2.1.1
  have t := e.process_below w.sys.code a.model (z := ∅) (e.model a.model).empty v
  rw [w.sys.record _ x.mem] at t
  have q := (e.model a.model).trans
  have f := fst_in q t
  exact ⟨i,k,v,_,_,_,max_lt (rankIn_iff.mp (fst_in q f)).2
    (rankIn_iff.mp (snd_in q f)).2,w.sys.cut_order x⟩

theorem lifted (v : Presented (presentation w.sys.code) U K G P₀ R₀)
    (u : CriticalLinks K.rank K (Adequate W K) δ) (i : η.toZFSet ∈ V₂) :
    ∃ b > η, ∃ c d, b < c ∧ b.toZFSet ∈ V₂ ∧ d.toZFSet ∈ V₂ ∧
      ∃ j, Seed.Link V₂ (rankIn V₂ b) (rankIn V₂ d) δ c j := by
  obtain ⟨b,l,c,d,z,n,r,_,kb,_,kd,j,f⟩ := u.2.2 _ ((points w.input.model).mpr (v.ordinals i))
  have a := w.cut kb
  have t := w.cut kd
  have m := w.input.toInnerWorld
  obtain ⟨q,h,_⟩ := full_link v (w.cuts v) (m.cut u.2.1.1) (m.cut kb.1) z n r f a t
    (w.estimates kb (v.prefix_generic a)) (w.estimates kd (v.prefix_generic t))
    (w.frames _ (m.cut kd.1)) (fun _ g => w.semantics kd g)
  exact ⟨b,l,c,d,n,v.sub a.high,v.sub t.high,q,h⟩

theorem extendible (v : Presented (presentation w.sys.code) U K G P₀ R₀)
    (u : CriticalLinks K.rank K (Adequate W K) δ) : ExtendibleIn V₂ δ := by
  have high (η : Ord) (i : η.toZFSet ∈ V₂) : LiftedWitness V₂ δ η := by
    obtain ⟨_,l,_,_,n,_,_,_,h⟩ := w.lifted v u i
    exact witness h l n i
  obtain ⟨b,lt,A,S,t,a,k⟩ := w.cuts v δ ((points w.input.model).mp u.1)
  have r := reflected v a k
  have card := (high b r.1).cardinal (v.model (w.cuts v)).1 r.1 lt r.2.1 r.2.2
  exact ⟨card.1,card.2,fun η _ h => high η h⟩

theorem tag (v : Presented (presentation w.sys.code) U K G P₀ R₀)
    (u : CriticalLinks K.rank K (Adequate W K) δ) :
    Successor.Tag (presentation w.sys.code) U K P₀ R₀ δ := by
  have a := w.cut u.2.1
  refine ⟨w.small u,_,_,_,a,?_⟩
  intro H g
  have p : Presented (presentation w.sys.code) U K H P₀ R₀ := {v with generic := g}
  exact ⟨w.extendible p u,w.estimates u.2.1 (p.prefix_generic a)⟩

theorem common (v : Presented (presentation w.sys.code) U K G P₀ R₀) :
    CommonCuts (presentation w.sys.code) U K P₀ R₀ := by
  intro i x
  obtain ⟨δ,h,t⟩ := w.input.ranks _ ((points w.input.model).mpr x)
  have k := w.tag v t
  exact ⟨δ,h,k.small,k.cut⟩

end Run

end
end CanonicalContinuum.Reuse
