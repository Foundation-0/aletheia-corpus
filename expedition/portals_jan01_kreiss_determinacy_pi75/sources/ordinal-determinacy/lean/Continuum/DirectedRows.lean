import Continuum.DirectedMerge
namespace CanonicalContinuum.Directed
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Forcing
open UniversalDet.Iteration UniversalDet.Iteration.Frame
variable {P : Type*} [Preorder P] {T : Iteration.Frame UniversalDet.Ord P Z Z}
    {M V W H G F A Q S R : Z} {C : Frame.Coding M T} {a : Alphabet C}
    {i j κ η ρ : UniversalDet.Ord} {g : Set P}
    {t : P} {u : Set.Iio ρ → P}
local notation "I" => ρ.toZFSet

theorem closed (A : T.Presentation) (m : ModelsZF M) (a : Alphabet C)
    (worlds : Frame.Tower C) (top : ∀ i < T.endPt, T.read t i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (short : ∀ h ∈ C.cuts, ρ < h)
    (big : ∀ j, ∀ hj : j < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
      ρ < (worlds.atCut j hj g hg).row.κ)
    (r : I ∈ M) : Closed M C.poset a.relation ρ := by
  intro F hf fn linked
  have get (n : Set.Iio ρ) : ∃ p, pair n.val.toZFSet (C.code p) ∈ F := by
    obtain ⟨x,h,_⟩ := fn.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr n.property)
    obtain ⟨p,rfl⟩ := C.range _ (pair_mem_prod.mp (fn.1 h)).2
    exact ⟨p,h⟩
  choose u code using get
  refine literal_list A m a worlds top tail short big r hf fn code ?_
  intro i j
  obtain ⟨k,hk,z,_,e,l,w⟩ := linked _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property)
    _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr j.property)
    _ (a.contains _) _ (a.contains _) (code i) (code j)
  obtain ⟨d,k',rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  let n : Set.Iio ρ := ⟨d,k'⟩
  obtain rfl := isFunc_unique fn e (code n)
  exact ⟨n,(a.relates_code _ _).mp l,(a.relates_code _ _).mp w⟩

theorem lift (l : Referee.ListsFrom M V ρ) (h : Q ∈ M) (c : Closed M Q R ρ) :
    Closed V Q R ρ := by
  intro F hf fn
  have g := l.graphs h l.width hf fn (Limit.Packing.Lists.idle l.outer.1 (l.sub l.width))
  exact c _ g fn

end
end CanonicalContinuum.Directed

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


theorem stage_directed (b : Basis M) (cnt : (M : Set Z).Countable)
    (r : Κ ∈ M) (small : ρ < (S₀ 0).γ) (k : Λ ∈ M)
    (g : Forcing.Generic M (Sκ).P (Sκ).R G) :
    Directed.Closed M (Sκ).P (Sκ).R ρ := by
  have d := Counted.layer φ b cnt k
  have y := fun j l => (Counted.old φ b cnt k j l).valid
  obtain ⟨C,a,w,p,t,c,_⟩ := Stages.modelsLayer M d y
  have cut : ∀ j ∈ C.cuts, Stages.Cut M S₀ j := fun _ h => ((c _).mp h).2
  have e := Frame.Levels.of_success cut y
  have gen : Frame.GenericOver a M G := by
    change Forcing.Generic M C.poset a.relation G
    rwa [p,t]
  have early := w.early e gen
  have sh (h) (k : h ∈ C.cuts) : ρ < h := by
    have pos : 0 < h := bot_lt_iff_ne_bot.mpr
      (Order.isSuccLimit_iff_of_orderBot.mp (C.direct _ k).limit).1
    exact small.trans (early.smaller _ k _ pos)
  have z := Directed.closed w.pres b.model a (w.tower e) (t := d.frame.proj 0 d.top)
    (fun i hi => w.tail _ _ i bot_le hi) w.tail sh
    (fun j hj x u => (small.trans_le (e.increasing 0 j bot_le hj)).trans_eq
      (early.fixed j hj x u).symm) r
  rw [p,t] at z
  exact z

end
end CanonicalContinuum.Long
