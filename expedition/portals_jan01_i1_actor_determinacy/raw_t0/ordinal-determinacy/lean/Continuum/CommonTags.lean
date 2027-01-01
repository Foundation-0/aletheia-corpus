import Continuum.RequestedLevels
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

def together (A C : ℕ → UniversalDet.Ord → Z) : ℕ → UniversalDet.Ord → Z
  | 0 => A 0
  | 1 => A 1
  | 2 => A 2
  | i+3 => C i

theorem second_chain (a : Prefix Ω A₂ (Reflected D₀))
    (s : Limit.Supply Ω Δ (Limit.control R₁ (indexed (together A₁ A₂) π)) κ)
    (h : Reflected D₀ κ) : Limit.OrderTest.Chain κ (A₂ 0 κ) (A₂ 1 κ) := by
  have p := a.carrier κ s.1
  have r := a.order κ s.1
  obtain ⟨η,t,b,ν,z,σ,e,_⟩ := s.2.2.2 _
    (max_lt (mem_vonNeumann.mp p) (mem_vonNeumann.mp r))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp t
  have x := rankIn_iff.mpr ⟨p,h₁⟩
  have y := rankIn_iff.mpr ⟨r,h₂⟩
  apply Limit.OrderTest.chain e b x y (a.low _ s.1 h) (a.refl _ s.1)
  have i : σ (A₂ 0 κ) = A₂ 0 (Limit.up σ κ) := indexed_image e 3 e.src x
  have j : σ (A₂ 1 κ) = A₂ 1 (Limit.up σ κ) := indexed_image e 4 e.src y
  rw [i,j]
  exact a.project _ s.1 h _ (e.src.trans e.moves)
    ((rankIn_iff.mp (e.elem.maps (e.ordinal e.src))).2.trans z)

theorem change_order (h : Good₀ κ) (c : Limit.OrderTest.Chain κ (A₂ 0 κ) (A₂ 1 κ)) :
    Limit.Good Ω Δ 0 A₂ F₁ κ :=
  ⟨h.upper,h.above,h.initial,h.inaccessible,h.closed,h.prior,h.reflect,h.direct,c⟩

theorem extra_good (e : Tagged V₀ Δ
    (Limit.tag Ω Δ 0 A₁ F₁ (mark (Limit.Good Ω Δ 0 A₂ F₁) π) R₁) κ η ν σ)
    (h : α < η) (a : Limit.Good Ω Δ 0 A₂ F₁ α) :
    Limit.Good Ω Δ 0 A₂ F₁ (Limit.up σ α) := by
  have t := (Ordinal.natCast_lt_omega0 0).trans e.big
  have u : natZ 0 ∈ rankIn V₀ η := e.ordinal (t.trans e.src)
  have p := preserve_pred e (e.pair_mem u (e.ordinal h))
  rw [e.ordered u (e.ordinal h),show σ (natZ 0) = natZ 0 from e.jump.1 _ t,
    tagged_ord e h,mark_ord,mark_ord] at p
  exact p.mp a

theorem dual_choice (v : Vopenka Ω) (r : GraphStage Ω (Δ 1) D₀ ρ δ)
    (a : Prefix Ω A₁ (Reflected D₀)) (b : Prefix Ω A₂ (Reflected D₀))
    (Q : Z → Prop) (small : ∀ i < Ω.ord, F₁ i < Ω.ord) (l : α < Ω.ord) :
    ∃ κ > α, Limit.Good Ω Δ 0 (together A₁ A₂) F₁ κ ∧ Limit.Good Ω Δ 0 A₂ F₁ κ ∧
      ∃ R, Limit.Supply Ω Δ (Limit.tag Ω Δ 0 (together A₁ A₂) F₁
        (mark (Limit.Good Ω Δ 0 A₂ F₁) Q) R) κ := by
  have c : Prefix Ω (together A₁ A₂) (Reflected D₀) :=
    ⟨a.carrier,a.order,a.low,a.refl,a.project⟩
  obtain ⟨κ,p,g,R,h⟩ := reflected_choice v (ready_zero r)
    (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le).pos c (mark (Limit.Good Ω Δ 0 A₂ F₁) Q) small l
  exact ⟨κ,p,g,change_order g (second_chain b h g.reflected),R,h⟩
end
end CanonicalContinuum.Long
