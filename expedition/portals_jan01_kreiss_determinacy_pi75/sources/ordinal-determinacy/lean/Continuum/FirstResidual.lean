import Continuum.TestRecovery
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

theorem bounded_closure (b : Basis M) (cnt : (M : Set Z).Countable)
    (r : Κ ∈ M) (small : ρ < (S₀ 0).γ) (k : Λ ∈ M) (z : 0 < κ)
    (g : Forcing.Generic M (Sκ).P (Sκ).R G) : OrdinalClosed M (Sκ).P (sepOrder (Sκ).P (Sκ).R) ρ := by
  have d := Counted.layer φ b cnt k
  have y := fun j l => (Counted.old φ b cnt k j l).valid
  obtain ⟨C,a,w,p,t,c,_⟩ := Stages.modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M S₀ j := fun _ h => ((c _).mp h).2
  have e := Frame.Levels.of_success cut y
  have gen : Frame.GenericOver a M G := by
    change Forcing.Generic M C.poset a.relation G
    rwa [p,t]
  have early := w.early e gen
  have hg := w.real gen
  have l := Frame.residual_forcing w.pres b.model (w.realized e) (w.tokens e)
    z gen hg r (fun _ h => early.rank _ h _)
    (fun _ h j => small.trans (early.smaller _ h _ j))
    (fun u h => small.trans_eq (early.fixed _ z u h).symm)
  dsimp only at l
  have V := (w.tower e).atCut 0 z (Frame.Alphabet.fromWorld G) hg
  have all : Frame.residual a 0 (G ∩ a.earlier 0) = C.poset := by
    rw [← Frame.filter_prefix_eq a z V.generic]
    ext x
    refine ⟨fun h => (mem_sep.mp h).1,?_⟩
    intro x'
    obtain ⟨q,rfl⟩ := C.range _ x'
    apply (Frame.residual_iff w.pres a z hg V q).mpr
    obtain ⟨y,hy⟩ := g.nonempty
    obtain ⟨s,rfl⟩ := C.range _ (show y ∈ C.poset by rw [p]; exact g.cond _ hy)
    have up := (w.pres.filter _ hg).up (show s ∈ Frame.Alphabet.fromWorld G from hy)
      (w.pres.proj_le z.le s)
    have top := fun i hi => w.tail s 0 i bot_le hi
    change _ ∈ Frame.Alphabet.fromWorld G
    rw [Frame.zero_fix w.pres top w.tail q]
    exact up
  have eq : Frame.restricted a C.poset = a.relation := by
    ext x
    rw [Frame.restricted,mem_inter]
    exact and_iff_left_of_imp (fun h => (a.groundOrder b.model).domain h)
  have h := l.2.2.2
  rw [Frame.residualStar,all,eq,w.earlier _ z,empty_prefix b cnt (w.project z gen)] at h
  rw [p,t] at h
  exact h
end
end CanonicalContinuum.Long
