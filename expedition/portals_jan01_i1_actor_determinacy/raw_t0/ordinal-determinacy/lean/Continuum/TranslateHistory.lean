import Continuum.ReadLabel
namespace CanonicalContinuum.Mixture
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

open CanonicalContinuum.ChainCondition
local notation "Y₀" => Matrix.space M (prod A P)

def Translated (i S X F K U : Z) :=
  IsFunc i X U ∧ ∀ j ∈ i, ∀ x ∈ X,
    (pair j x ∈ U ↔ ∃ y ∈ S, pair j y ∈ F ∧ pair y x ∈ K)

theorem translated (f : IsFunc i S F) (k : IsFunc S X K) :
    Translated i S X F K (Iteration.compose i S X F K) := by
  refine ⟨compose_function f k,?_⟩
  intro j u x v
  rw [pair_mem_compose,and_iff_right u,and_iff_right v]

theorem same (t : Translated i S X F K U) : U = Iteration.compose i S X F K := by
  ext z
  constructor
  · intro h
    obtain ⟨j,u,x,v,rfl⟩ := mem_prod.mp (t.1.1 h)
    exact pair_mem_compose.mpr ⟨u,v,(t.2 _ u _ v).mp h⟩
  intro h
  obtain ⟨j,u,x,v,rfl,k⟩ := mem_pairSep.mp h
  exact (t.2 _ u _ v).mpr k

theorem cut (l : i ⊆ I) :
    takeBelow i (Iteration.compose I S X F K) =
      Iteration.compose i S X (takeBelow i F) K := by
  ext z
  constructor
  · intro h
    have q : z ∈ Iteration.compose I S X F K := by unfold takeBelow at h; exact (mem_sep.mp h).1
    obtain ⟨j,_,x,v,rfl,y,r,s,t⟩ := mem_pairSep.mp q
    have a := (take_pair.mp h).2
    exact pair_mem_compose.mpr ⟨a,v,y,r,take_pair.mpr ⟨s,a⟩,t⟩
  intro h
  obtain ⟨j,u,x,v,rfl,y,r,s,t⟩ := mem_pairSep.mp h
  exact take_pair.mpr ⟨pair_mem_compose.mpr ⟨l u,v,y,r,(take_pair.mp s).1,t⟩,u⟩

def Allowed (I S X K E L H F a : Z) :=
  ∃ i ∈ I, IsFunc i S F ∧ ∃ U ∈ H, Translated i S X F K U ∧
    ∃ x ∈ X, pair a x ∈ E ∧ pair U x ∈ L

theorem request_mem (m : ModelsZF V) (b : B ∈ V) (a : A ∈ V) (j : I ∈ V)
    (s : S ∈ V) (u : X ∈ V) (k : K ∈ V) (e : E ∈ V) (l : L ∈ V) :
    filterPairs (prod B A) (Allowed I S X K E L (histories V I X)) ∈ V := by
  let c := fun t : Fin 7 => some (some (some t))
  have d : Expressible (fun _ (g : Forcing.Three (Fin 7) → Z) =>
      Allowed (g (c 0)) (g (c 1)) (g (c 2)) (g (c 3)) (g (c 4)) (g (c 5)) (g (c 6))
        (g (some none)) (g none)) := by
    unfold Allowed Translated; firstOrder
  have r : InModel V ![I,S,X,K,E,L,histories V I X] := by
    intro i; fin_cases i; exact j; exact s; exact u; exact k; exact e; exact l
    exact histories_mem m j u
  exact Long.filter_in m (m.product b a) d r (fun _ _ _ => Iff.rfl)

end
end CanonicalContinuum.Mixture
