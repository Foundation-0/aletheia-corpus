import Continuum.SplitContinuum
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

open CanonicalContinuum.Collapse
local notation "W₀" => extension M G
local notation "W₁" => extension M H

def sizeTest (V w I : Z) :=
  ∃ X ∈ V, (∀ y ∈ V, y ∈ X ↔ ∀ i ∈ y, i ∈ w) ∧
    ∃ F ∈ V, IsFunc I X F ∧ (∀ x ∈ X, ∃ i ∈ I, pair i x ∈ F) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ y ∈ X, pair i y ∈ F → pair j y ∈ F → i = j

theorem size_code (w i : ι) : Expressible (fun V v => sizeTest V (v w) (v i)) := by
  unfold sizeTest
  firstOrder

theorem size_iff (m : ModelsZF V) : sizeTest V omegaZ I ↔
    ∃ F ∈ V, Approx.Surjects I (reals V) F ∧ One I F := by
  constructor
  · rintro ⟨X,x,z,F,f,k,b,c⟩
    have eq : X = reals V := by
      ext y
      rw [reals,in_space]
      exact ⟨fun h => ⟨fun _ i => (z _ (m.trans _ x h)).mp h _ i,m.trans _ x h⟩,
        fun h => (z _ h.2).mpr (fun _ i => h.1 i)⟩
    rw [← eq]
    exact ⟨F,f,⟨k,b⟩,fun i l j h y p q => c i l j h y (pair_mem_prod.mp (k.1 p)).2 p q⟩
  rintro ⟨F,f,⟨k,b⟩,c⟩
  refine ⟨_,reals_mem m,?_,F,f,k,b,fun i l j h y _ => c i l j h y⟩
  intro y h
  rw [reals,in_space,and_iff_left h]
  exact ⟨fun t _ z => t z,fun t _ z => t _ z⟩

theorem next_map (e : Limit.Map M V σ) (a : A₀ ∈ M) (b : Next M α β) :
    Next V (Limit.up σ α) (Limit.up σ β) := by
  have t : Rows.NextTest V (σ A₀) (σ β.toZFSet) :=
    (e.finite (Rows.next_code (0 : Fin 2) 1) (v := ![A₀,β.toZFSet]) (by
      intro i; fin_cases i; exact a; exact b.mem)).mp ((Rows.next_iff b.mem).mpr b)
  rw [e.ord a,e.ord b.mem] at t
  exact (Rows.next_iff (e.ord b.mem ▸ e.elem.maps b.mem)).mp t

theorem two_iff (e : Limit.Map M V σ) (m : ModelsZF M) (v : ModelsZF V) :
    Canonical.ContinuumTwo M ↔ Canonical.ContinuumTwo V := by
  obtain ⟨α,a⟩ := next_exists m m.omega_mem
  obtain ⟨β,b⟩ := next_exists m a.mem
  have f := next_map e m.omega_mem a
  have eq : Limit.up σ Ω₀ = Ω₀ := Ordinal.toZFSet_injective ((e.ord m.omega_mem).symm.trans e.fix)
  rw [eq] at f
  have g := next_map e a.mem b
  have p : sizeTest M omegaZ β.toZFSet ↔ sizeTest V (σ omegaZ) (σ β.toZFSet) :=
    e.finite (size_code (0 : Fin 2) 1) (v := ![omegaZ,β.toZFSet]) (by
      intro i; fin_cases i; exact m.omega_mem; exact b.mem)
  rw [e.fix,e.ord b.mem,size_iff m,size_iff v] at p
  constructor
  · rintro ⟨i,j,t,l,h⟩
    obtain rfl := Rows.next_unique t a
    obtain rfl := Rows.next_unique l b
    exact ⟨_,_,f,g,p.mp h⟩
  rintro ⟨i,j,t,l,h⟩
  rw [Rows.next_unique t f] at l
  rw [Rows.next_unique l g] at h
  exact ⟨_,_,a,b,p.mpr h⟩
end
end CanonicalContinuum.Long
