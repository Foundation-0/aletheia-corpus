import Continuum.ExteriorLists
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

theorem ready_zero (r : GraphStage Ω (Δ 1) D₀ ρ δ) : Ready Ω Δ 0 := by
  refine ⟨?_,fun _ h => (not_lt_of_ge bot_le h).elim⟩
  intro i h
  rw [show i = 0 from le_bot_iff.mp h]
  exact r.ready

theorem make_link (r : GraphStage Ω (Δ 1) D₀ ρ δ)
    (e : Tagged V₀ Δ (Limit.tag Ω Δ 0 A₁ F₁ π R₁) κ η ν σ)
    (u : η < Ω.ord) (ranks : ∀ i < Ω.ord, A₁ 2 i = rankIn D₀ i)
    (a : Good₀ α) (p : κ < α) (b : α < η) (g : graphOn (rankIn D₀ α) σ ∈ D₀) :
    Seed.Link D₀ (rankIn D₀ α) (rankIn D₀ (Limit.up σ α)) κ (Limit.up σ κ) σ := by
  have j := (preserve_good e b).mp a
  have m := r.ready.model
  have k : κ < Limit.up σ κ := e.src.trans e.moves
  have o := r.ready.ords _ a.upper
  refine ⟨m,m.rank_mem o,m.rank_mem (r.ready.ords _ j.upper),a.reflected.elem,j.reflected.elem,
    ⟨a.reflected.model m,j.reflected.model m,(tagged_stage e u ranks b).2,
      rankIn_iff.mpr ⟨r.ready.ords _ (p.trans a.upper),(Ordinal.rank_toZFSet _).trans_lt p⟩,
      e.jump.1,?_⟩,tagged_ord e e.src,fun _ h => (rankIn_iff.mp h).2.trans (b.trans e.moves),g⟩
  rw [tagged_ord e e.src,Ordinal.toZFSet_mem_toZFSet_iff]
  exact k

theorem list_links (v : Vopenka Ω) (r : GraphStage Ω (Δ 1) D₀ ρ δ)
    (pre : Prefix Ω A₁ (Reflected D₀)) (Q : Z → Prop)
    (ranks : ∀ t < Ω.ord, A₁ 2 t = rankIn D₀ t)
    (small : ∀ t < Ω.ord, F₁ t < Ω.ord) :
    RankLinks Ω.ord D₀ Good₀ := by
  have pos := (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le).pos
  have choose := fun {i : UniversalDet.Ord} (b : i < Ω.ord) =>
    reflected_choice v (ready_zero r) pos pre Q small b
  intro i hi
  obtain ⟨κ,lt,k,R,w⟩ := choose (max_lt hi (max_lt r.width r.test))
  obtain ⟨h,h₁,h₂⟩ := max_lt_iff.mp lt |>.imp_right max_lt_iff.mp
  refine ⟨κ,h,k.upper,k,?_⟩
  intro j hj
  obtain ⟨α,above,a,_⟩ := choose (max_lt k.upper hj)
  obtain ⟨ka,ja⟩ := max_lt_iff.mp above
  obtain ⟨b,x,ab,all⟩ := r.code α a.upper
  obtain ⟨η,be,ou,ν,_,σ,e,g⟩ := w.2.2.2 b (((base_stage v.1).same _).mpr x)
  have fixed : ∀ y ∈ rankIn V₀ η, y ∈ Δ 1 → σ y ∈ Δ 1 :=
    fun _ y => (e.fixed_stage (show (1 : UniversalDet.Ord) < κ by
      simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 1).trans e.big) y).mp
  have stable : ∀ y ∈ rankIn V₀ η, y ∈ D₀ → σ y ∈ D₀ :=
    fun _ y => (e.fixed_stage k.above y).mp
  have hg := (all Δ _ κ η ν σ h₁ h₂ be e g fixed stable).1
  have ae := ab.trans_lt be
  have l := make_link r e ou ranks a ka ae hg
  have jump := (Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp l.high).2
  have t := (preserve_good e ae).mp a
  exact ⟨α,ja,_,_,ka,ae.trans e.moves,jump,t.upper,a,(preserve_good e e.src).mp k,t,σ,l⟩
end
end CanonicalContinuum.Long
