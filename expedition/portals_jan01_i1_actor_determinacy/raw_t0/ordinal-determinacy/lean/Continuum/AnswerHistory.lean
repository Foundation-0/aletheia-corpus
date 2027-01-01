import Continuum.TranslateHistory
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

def Requests (M V I S X K A E L : Z) :=
  filterPairs (prod (Starts M I S) A) (Allowed I S X K E L (histories V I X))

theorem total_requests (m : ModelsZF V) (sub : M ⊆ V) (j : I ∈ V)
    (o : I.IsOrdinal) (s : S ∈ V) (u : X ∈ V) (k : K ∈ V) (v : IsFunc S X K)
    (e : ∀ x ∈ X, ∃ a ∈ A, val G a = x)
    (d : ∀ i ∈ I, ∀ F ∈ V, IsFunc i X F → ∃ x ∈ X, pair F x ∈ L) :
    Total (Starts M I S) A (Requests M V I S X K A (graphOn A (val G)) L) := by
  refine ⟨by unfold Requests filterPairs; exact sep_subset,?_⟩
  intro F z
  obtain ⟨r,i,h,f⟩ := mem_sep.mp z
  have w := m.compose_mem (m.trans _ j h) s u (sub (mem_inter.mp r).2) k
  have t := translated f v
  obtain ⟨x,b,l⟩ := d i h _ w t.1
  obtain ⟨a,n,g⟩ := e x b
  exact ⟨a,n,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,n⟩,
    i,h,f,_,in_histories (o.isTransitive _ h) w t.1,t,x,b,pair_graphOn.mpr ⟨n,g.symm⟩,l⟩⟩

def Correct (M V I S X K A G L U : Z) :=
  ∀ h ∈ Starts M I S, ∀ Y ∈ S, pair h Y ∈ U →
    ∃ a ∈ A, ReadsOne G A Y a ∧ pair h a ∈ Requests M V I S X K A (graphOn A (val G)) L

theorem run (m : ModelsZF M) (n : ModelsZF V) (sub : M ⊆ V) (j : Θ ∈ M)
    (s : S ∈ M) (u : X ∈ V) (k : K ∈ V) (v : IsFunc S X K)
    (r : ∀ Y ∈ S, ∀ x ∈ X, Success G A (graphOn A (val G)) Y x → pair Y x ∈ K)
    (dc : HistoryDC M δ) (w : U ∈ M) (t : Total (Starts M Θ S) S U)
    (c : Correct M V Θ S X K A G L U) :
    ∃ F ∈ V, IsFunc Θ X F ∧
      ∀ i ∈ Θ, ∀ x, pair i x ∈ F → pair (takeBelow i F) x ∈ L := by
  have o := isOrdinal_toZFSet δ
  have b : ∀ i ∈ Θ, ∀ h ∈ M, IsFunc i S h → h ∈ Starts M Θ S :=
    fun i l _ d f => mem_sep.mpr ⟨in_histories (o.isTransitive _ l) d f,i,l,f⟩
  obtain ⟨F,h,f,q⟩ := dc S s U w (fun _ l _ d z => t.2 _ (b _ l _ d z))
  refine ⟨_,n.compose_mem (sub j) (sub s) u (sub h) k,compose_function f v,?_⟩
  intro i l x z
  obtain ⟨_,_,Y,y,a,p⟩ := pair_mem_compose.mp z
  have g := o.isTransitive _ l
  have e := take_function f g
  have d := b i l _ (take_mem m (m.trans _ j l) h) e
  obtain ⟨a,l',r',t'⟩ := c _ d _ y (q i l _ a)
  obtain ⟨_,i',_,e',T,_,b',x',u',a',o'⟩ := pair_filterPairs.mp t'
  have eq := isFunc_unique v p (r Y y _ u' ⟨a,l',r',a'⟩)
  rw [← equal_length e e'] at b'
  rw [eq,cut g,← same b']
  exact o'

end
end CanonicalContinuum.Mixture
