import Continuum.ExteriorClosure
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


theorem exterior_cut (w : Restores (pres φ) U M G P R)
    (l : ListsFrom M V ρ) (a : V ∈ U) (small : ρ < (S₀ 0).γ)
    (c : CutOrder (pres φ) M P R κ A S t) : ListsFrom V (PrefixWorld V G A) ρ := by
  have s := (Counted.legal φ w.basis w.count).system
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  have k := c.high
  have h : A ⊆ (Sκ).P := fun _ i =>
    s.below k (c.proj.sub i) (rankIn_iff.mp (c.union.small i)).2
  have u := w.present
  have g := (s.projection k).generic u.trans u.sep u.order
    (show V ⊆ U from fun _ j => u.trans _ a j) u.generic
  have q := exterior_lists w.basis w.count l small k c.limit.pos g
  have b := base_up (Counted.layer φ w.basis w.count k).base l.outer.1 l.sub
  obtain ⟨j,_,r,_⟩ := Positions.lift_prefix w l a c
  have f : G ∩ A ∈ extension V (G ∩ (Sκ).P) := by
    have eq : G ∩ A = G ∩ (Sκ).P ∩ A := by
      ext z
      simp only [mem_inter]
      exact ⟨fun x => ⟨⟨x.1,h x.2⟩,x.2⟩,fun y => ⟨y.1.1,y.2⟩⟩
    rw [eq]
    exact q.outer.1.intersection (b.generic_mem g) (q.sub (l.sub c.base.conditions))
  have sub := evaluations_subset (eval_extension V (G ∩ A)) q.outer.1 q.sub f
  exact ⟨l.outer.1,j.zfc r l.outer.2,j.ground r,q.width,q.infinite,
    fun _ x => q.closed _ (sub x)⟩

theorem shorter (l : ListsFrom V B ρ) (o : Ω₀ ≤ α) (k : A₀ ∈ V) (r : α ≤ ρ) :
    ListsFrom V B α := by
  have e := (Lists.idle l.outer.1 (l.sub l.width)).adjust (fun _ i => i) (Limit.Packing.sub r)
  exact ⟨l.ground,l.outer,l.sub,k,o,fun _ i p => l.functions k i p e⟩
end
end CanonicalContinuum.Long
