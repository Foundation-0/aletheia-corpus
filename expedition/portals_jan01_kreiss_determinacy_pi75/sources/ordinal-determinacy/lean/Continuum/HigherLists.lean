import Continuum.ZeroPrefix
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

local notation "S₀" => stages φ M
local notation "Sκ" => stages φ M κ

local notation "W₀" => extension M G

theorem preserved (w : Restores (pres φ) U M G P R)
    (r : Κ ∈ M) (small : ρ < (S₀ 0).γ) : KeepsLists M W₀ ρ := by
  constructor
  · intro f h p
    obtain ⟨_,i,l,_,gen,x⟩ := prefix_world w h
    exact (bounded_lists w.basis w.count r small i l gen).1 _ x p
  intro B b f h p X k s
  obtain ⟨_,i,l,_,gen,x⟩ := prefix_world w k
  exact (bounded_lists w.basis w.count r small i l gen).2 B b f h p X x s

theorem retained (w : Restores (pres φ) U M G P R) (z : Ω₀ ≤ ρ)
    (r : Κ ∈ M) (small : ρ < (S₀ 0).γ) :
    ListsFrom M W₀ ρ :=
  ⟨w.basis.model,w.zfc,w.present.sub,r,z,(preserved w r small).1⟩

theorem prefix_filter (w : Restores (pres φ) U M G P R) (i : A₀ ∈ M) :
    Forcing.Generic M (S₀ α).P (S₀ α).R (G ∩ (S₀ α).P) ∧ G ∩ (S₀ α).P ∈ W₀ := by
  have s := (Counted.legal φ w.basis w.count).system
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  have u := w.present
  have g := (s.projection i).generic u.trans u.sep u.order
    (show M ⊆ U from fun _ h => u.trans _ u.ground h) u.generic
  obtain ⟨β,l,A,_,_,k,_⟩ := w.cuts _ i
  have x : G ∩ (S₀ α).P = (G ∩ A) ∩ (S₀ α).P := by
    ext p
    simp only [mem_inter]
    exact ⟨fun h => ⟨⟨h.1,s.before k l h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  refine ⟨g,?_⟩
  rw [x]
  exact w.zfc.1.intersection (Successor.filter_in u k)
    (u.sub (s.fields i).1)

theorem first_column (w : Restores (pres φ) U M G P R)
    (x : X ∈ rankIn M (S₀ (0+1)).γ) (n : X.Nonempty) :
    ∃ f ∈ W₀, Approx.Surjects (S₀ 0).γ.toZFSet X f := by
  have z : (0 : UniversalDet.Ord).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_zero]
    exact w.basis.model.empty
  have o : ((0 : UniversalDet.Ord)+1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]
    exact w.basis.model.adjoin z z
  obtain ⟨α,l,_,_,_,v,_⟩ := w.cuts _ o
  have d := Counted.layer φ w.basis w.count v.high
  have y := fun j l => (Counted.old φ w.basis w.count v.high j l).valid
  obtain ⟨C,a,t,p,r,c,_⟩ := Stages.modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M S₀ j := fun _ h => ((c _).mp h).2
  have e := Frame.Levels.of_success cut y
  have gen : Frame.GenericOver a M (G ∩ (S₀ α).P) := by
    change Forcing.Generic M C.poset a.relation _
    rw [p,r]
    exact (prefix_filter w v.high).1
  have k := t.columns e gen (fun i h => (y _ h).adj _ rfl)
    (fun i h => (y _ h).advances_at (y _ ((Order.lt_succ i).trans h)) rfl)
  obtain ⟨f,b,q⟩ := k.covers 0 l X x n
  rw [t.earlier _ l] at b
  obtain ⟨j,h,rfl⟩ := (eval_extension _ _ _).mp b
  exact ⟨_,val_mem w.zfc.1 (w.zfc.1.intersection (prefix_filter w v.high).2
    (w.present.sub ((Counted.process φ w.basis w.count).fields o).1)) (w.present.sub h),q⟩
end
end CanonicalContinuum.Long
