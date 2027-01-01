import Continuum.CopyListModel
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

theorem prefix_world (w : Restores (pres φ) U M G P R) (x : X ∈ extension M G) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ 0 < α ∧
      ∃ H, Forcing.Generic M (S₀ α).P (S₀ α).R H ∧ X ∈ extension M H := by
  have s := (Counted.legal φ w.basis w.count).system
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  obtain ⟨z,y,rfl⟩ := (eval_extension _ _ _).mp x
  obtain ⟨α,l,_,_,_,d,_⟩ := w.cuts _ (w.basis.model.rankOrdinal y)
  have u := w.present
  have g := (s.projection d.high).generic u.trans u.sep u.order
    (show M ⊆ U from fun _ h => u.trans _ u.ground h) u.generic
  have agree (p) (a : p ∈ rankIn M α) : p ∈ G ↔ p ∈ G ∩ (S₀ α).P := by
    rw [mem_inter,and_iff_left_of_imp]
    exact fun h => s.below d.high (u.generic.cond _ h) (rankIn_iff.mp a).2
  exact ⟨α,d.high,d.limit.pos,_,g,(eval_extension _ _ _).mpr
    ⟨z,y,(val_restrict (rankIn_trans w.basis.model.trans α) agree _ (rankIn_iff.mpr ⟨y,l⟩)).symm⟩⟩

theorem empty_prefix (b : Basis M) (cnt : (M : Set Z).Countable)
    (g : Forcing.Generic M (S₀ 0).P (S₀ 0).R G) : extension M G = M := by
  have i : (0 : UniversalDet.Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact b.model.empty
  have d := Counted.layer φ b cnt i
  obtain ⟨C,a,w,p,_,_,_⟩ := Stages.modelsLayer M d fun _ l => (not_lt_of_ge bot_le l).elim
  have h : (S₀ 0).P = {C.code d.top} := p.symm.trans (Frame.empty_stage w.pres a rfl d.top)
  have u := d.base
  rw [h] at g u
  exact one_extension u g

def KeepsLists (M V : Z) (ρ : UniversalDet.Ord) :=
  (∀ f ∈ V, IsFunc ρ.toZFSet M f → f ∈ M) ∧
  ∀ B ∈ M, ∀ f ∈ M, Approx.Surjects ρ.toZFSet B f → ∀ X ∈ V, X ⊆ B → X ∈ M

theorem bounded_lists (b : Basis M) (cnt : (M : Set Z).Countable)
    (r : Κ ∈ M) (small : ρ < (S₀ 0).γ) (k : Λ ∈ M) (z : 0 < κ)
    (g : Forcing.Generic M (Sκ).P (Sκ).R G) : KeepsLists M (extension M G) ρ := by
  have d := Counted.layer φ b cnt k
  have y := fun j l => (Counted.old φ b cnt k j l).valid
  obtain ⟨C,a,w,p,t,c,_⟩ := Stages.modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M S₀ j := fun _ h => ((c _).mp h).2
  have e := Frame.Levels.of_success cut y
  have gen : Frame.GenericOver a M G := by
    change Forcing.Generic M C.poset a.relation G
    rwa [p,t]
  have early := w.early e gen
  have l := Frame.quotient_distributive w.pres b.model (w.realized e) (w.tokens e)
    z gen (w.real gen) r (fun _ h => early.rank _ h _)
    (fun _ h j => small.trans (early.smaller _ h _ j))
    (fun u h => small.trans_eq (early.fixed _ z u h).symm) ((early.level _ z).dc _ small)
  dsimp only at l
  rw [w.earlier _ z,empty_prefix b cnt (w.project z gen)] at l
  exact l
end
end CanonicalContinuum.Long
