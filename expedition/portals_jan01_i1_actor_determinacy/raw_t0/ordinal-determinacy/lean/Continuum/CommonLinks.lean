import Continuum.CommonTags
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

def paired (Ω : Cardinal.{0}) (Δ : UniversalDet.Ord → Z)
    (A B : ℕ → UniversalDet.Ord → Z) (F : UniversalDet.Ord → UniversalDet.Ord) (i : UniversalDet.Ord) :=
  Limit.Good Ω Δ 0 A F i ∧ Limit.Good Ω Δ 0 B F i

theorem common_links (v : Vopenka Ω) (r : GraphStage Ω (Δ 1) D₀ ρ δ)
    (a : Prefix Ω A₁ (Reflected D₀)) (b : Prefix Ω A₂ (Reflected D₀))
    (Q : Z → Prop) (ranks : ∀ t < Ω.ord, A₁ 2 t = rankIn D₀ t)
    (small : ∀ t < Ω.ord, F₁ t < Ω.ord) :
    RankLinks Ω.ord D₀ (paired Ω Δ A₁ A₂ F₁) := by
  have choose := fun {i : UniversalDet.Ord} (l : i < Ω.ord) => dual_choice v r a b Q small l
  have left (i) (k : Limit.Good Ω Δ 0 (together A₁ A₂) F₁ i) : Good₀ i := change_order k k.chain
  intro i hi
  obtain ⟨κ,lt,k,k',R,w⟩ := choose (max_lt hi (max_lt r.width r.test))
  obtain ⟨h,h₁,h₂⟩ := max_lt_iff.mp lt |>.imp_right max_lt_iff.mp
  refine ⟨κ,h,k.upper,⟨left _ k,k'⟩,?_⟩
  intro j hj
  obtain ⟨α,above,u,u',_⟩ := choose (max_lt k.upper hj)
  obtain ⟨ka,ja⟩ := max_lt_iff.mp above
  obtain ⟨y,x,ay,all⟩ := r.code α u.upper
  obtain ⟨η,ye,ou,ν,_,σ,e,g⟩ := w.2.2.2 y (((base_stage v.1).same _).mpr x)
  have fixed : ∀ z ∈ rankIn V₀ η, z ∈ Δ 1 → σ z ∈ Δ 1 :=
    fun _ z => (e.fixed_stage (show (1 : UniversalDet.Ord) < κ by
      simpa only [Nat.cast_one] using (Ordinal.natCast_lt_omega0 1).trans e.big) z).mp
  have stable : ∀ z ∈ rankIn V₀ η, z ∈ D₀ → σ z ∈ D₀ :=
    fun _ z => (e.fixed_stage k.above z).mp
  have hg := (all Δ _ κ η ν σ h₁ h₂ ye e g fixed stable).1
  have ae := ay.trans_lt ye
  have l := make_link r e ou ranks u ka ae hg
  have jump := (Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp l.high).2
  have t := (preserve_good e ae).mp u
  exact ⟨α,ja,_,_,ka,ae.trans e.moves,jump,t.upper,⟨left _ u,u'⟩,
    ⟨left _ ((preserve_good e e.src).mp k),extra_good e e.src k'⟩,
    ⟨left _ t,extra_good e ae u'⟩,σ,l⟩
end
end CanonicalContinuum.Long
