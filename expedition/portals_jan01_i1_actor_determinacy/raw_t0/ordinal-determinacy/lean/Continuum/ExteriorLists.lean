import Continuum.OuterCopy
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

structure GraphStage (Ω : Cardinal.{0}) (J K : Z) (ρ δ : UniversalDet.Ord) : Prop where
  ready : Limit.Stage Ω K
  width : ρ < Ω.ord
  test : δ < Ω.ord
  code : ∀ i < Ω.ord, Graphs (vonNeumann Ω.ord) J K ρ δ i

def worlds (K J : Z) (i : UniversalDet.Ord) := if i = 0 then K else J

theorem GraphStage.zero (r : GraphStage Ω J K ρ δ) : Ready Ω (worlds K J) 0 := by
  refine ⟨?_,fun _ h => (not_lt_of_ge bot_le h).elim⟩
  intro i h
  rw [show i = 0 from le_bot_iff.mp h,worlds,ite_eq_left rfl]
  exact r.ready

theorem stage (v : Vopenka Ω) (l : ListsFrom K V₀ ρ)
    (o : ∀ i < Ω.ord, i.toZFSet ∈ K) : Limit.Stage Ω K := by
  refine ⟨l.ground,l.sub,o,?_⟩
  intro f a
  have h := base_closed v.1 f (fun n => l.sub (a n))
  exact l.functions l.ground.omega_mem h (play_isFunc fun n => (⟨f n,a n⟩ : Letter K))
    ((Lists.idle l.outer.1 (l.sub l.width)).adjust (fun _ i => i) (Limit.Packing.sub l.infinite))

theorem exterior_stage (v : Vopenka Ω) (l : ListsFrom (listModel V₀ ρ) V₀ ρ)
    (m : ModelsZF (Berkeley.N V₀).carrier) (d : δ.toZFSet ∈ (Berkeley.N V₀).carrier)
    (ap : Approx.Property V₀ (Berkeley.N V₀).carrier δ) :
    GraphStage Ω (Berkeley.N V₀).carrier (listModel V₀ ρ) ρ δ := by
  have c := auxiliary l.outer.1 (l.sub l.width)
  have o (i : UniversalDet.Ord) (k : i.toZFSet ∈ V₀) :=
    Berkeley.ordinals l.outer.1 k (isOrdinal_toZFSet _)
  have z := base_stage v.1
  exact ⟨stage v l (fun _ b => c.world_ord (base_ord _ b)),
    (z.same _).mpr (l.sub l.width),(z.same _).mpr (Berkeley.sub _ d),
    fun _ i => graphs l.outer.1 c (Berkeley.describes l.outer.1) o l.ground
      l.infinite m d ap (base_ord _ i)⟩

theorem both_exterior (v : Vopenka Ω) (a : Next V₀ Ω₀ α) (b : Next V₀ α β) :
    ∃ d, GraphStage Ω (Berkeley.N V₀).carrier (listModel V₀ α) α d ∧
      GraphStage Ω (Berkeley.N V₀).carrier (listModel V₀ β) β d := by
  obtain ⟨p,q⟩ := list_models (base_zfc v.1) a b
  obtain ⟨m,d,k,g⟩ := original_approximation v
  exact ⟨d,exterior_stage v p m k g,exterior_stage v q m k g⟩
end
end CanonicalContinuum.Long
