import Continuum.BranchJoin
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ
variable {f₀ : Z → Play (Letter K)}
local notation "ww" => space M omegaZ
local notation "s₁" => natZ 1


theorem recover_component (m : ModelsZF M) (t : Referee.Chart M omegaZ F)
    (u : IsFunc omegaZ re S) (k : i ∈ omegaZ) (v : pair i A ∈ S) :
    component F (joined M F S) i = A := by
  have a := (pair_mem_prod.mp (u.1 v)).2
  obtain ⟨p,q⟩ := Referee.chart_full m m.omega_mem t
  ext j
  constructor
  · intro b
    obtain ⟨_,_,h,g⟩ := mem_sep.mp b
    obtain ⟨_,_,_,_,_,d,_,_,w,l⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := Referee.number_unique q g d
    exact isFunc_unique u w v ▸ l
  intro b
  have l := (in_space.mp a).1 b
  obtain ⟨_,z,h⟩ := p _ k _ l
  exact mem_sep.mpr ⟨l,_,mem_sep.mpr ⟨z,_,k,_,l,h,_,a,v,b⟩,h⟩

theorem combine (m : ModelsZF M) (s : S ∈ M) (u : IsFunc omegaZ re S) :
    ∃ R ∈ M, R ⊆ omegaZ ∧ ∀ N, ModelsZF N → R ∈ N →
      ∀ i ∈ omegaZ, ∀ A, pair i A ∈ S → A ∈ N := by
  obtain ⟨F,f,t⟩ := Referee.chart_exists m (omega_card m) le_rfl
  obtain ⟨b,r⟩ := in_space.mp (joined_in m f s)
  refine ⟨_,r,b,?_⟩
  intro N n a i k A v
  obtain ⟨G,g,e⟩ := Referee.chart_exists n (omega_card n) le_rfl
  obtain rfl := Referee.chart_agree m n m.omega_mem n.omega_mem t e
  rw [← recover_component m t u k v]
  exact component_in n g a k

theorem countable_failure (m : ModelsZF M) (s : S ∈ M) (u : IsFunc omegaZ re S)
    (h : H ∈ M) (t : Covers K D X omegaZ H)
    (p : ∀ i ∈ omegaZ, ∃ N, ModelsZF N ∧ (∃ A, pair i A ∈ S ∧ A ∉ N) ∧
      ∀ y ∈ X, pair i y ∈ H → y ∈ N) : Failure M K D X := by
  obtain ⟨R,r,b,g⟩ := combine m s u
  refine ⟨_,r,b,_,countable_below m,_,h,t,.inr ?_⟩
  intro i a
  obtain ⟨N,n,⟨_,v,q⟩,e⟩ := p _ a
  exact ⟨_,n,fun k => q (g _ n k i a _ v),e⟩

end
end CanonicalContinuum.Branches
