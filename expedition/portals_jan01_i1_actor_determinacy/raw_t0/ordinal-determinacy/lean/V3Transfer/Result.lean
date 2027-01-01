import V3Transfer.Cardinals
import V3Transfer.Hod
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

variable {ι : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet
local notation "P₀" => CanonicalContinuum.Collapse.conditions B L₁ D₁
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H
local notation "I₁" => Tag.vertices B β
local notation "R₁" => Tag.relation B β
local notation "P₁" => poset A₁ I₁ R₁ κ.toZFSet I₁
local notation "S₁" => inclusion P₁
open CanonicalContinuum.Definition CanonicalContinuum.Recovery

/-- The quantitative claims about both posets concern exactly the forcings
in the choice of the model, including the first inaccessible above the chosen bound. -/
theorem ChoiceData.estimates (d₀ : ChoiceData B ι δ G β η κ H) :
    Size B P₀ δ ∧ Size B (reals B) δ ∧ Bounds B P₀ I₁ β η ∧
    FirstPoint B η κ ∧ FirstPoint A₁ η κ ∧
    (∀ i ∈ Λ, Short A₁ κ (powers A₁ (assignments A₁ I₁ (Coding.through i)))) ∧
    (∃ μ, Size A₁ (powers A₁ Λ) μ ∧ Size A₁ (Cutoffs.Normalize.maps A₁ Λ) μ ∧
      Lists A₁ μ.toZFSet P₁) ∧
    rankIn C₁ κ = rankIn A₁ κ ∧ ¬ Cutoffs.Measurable A₁ κ ∧ ¬ Cutoffs.Measurable C₁ κ :=
  ⟨first_size d₀.stage,d₀.stage.target,d₀.bound,d₀.least,d₀.middle,
    fun _ j => rule_bound d₀.setting j,coding_cardinality d₀.setting,d₀.closed⟩

theorem small_step (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (k : Inacc M κ) (l : Short M κ P) :
    Inacc (extension M G) κ ∧
    (∀ α ≥ κ, CardinalIn M α ↔ CardinalIn (extension M G) α) ∧
    (∀ α, Size M (powers M Λ) α ↔ Size (extension M G) (powers (extension M G) Λ) α) ∧
    Secure M (extension M G) κ ∧
    Bijection (extension M G) Λ (MitchellChoice.Descent.normals M Λ)
      (MitchellChoice.Descent.normals (extension M G) Λ) := by
  have d := secure_small m o g l k.1
  exact ⟨⟨d.target,power_up o g l k.1 k.2⟩,fun _ h => cardinals_above o g k.1.uncountable l h,
    fun _ => power_iff d,d,d.corr.all⟩

theorem companion_orders (m : ModelsZFC B) (n : (B : Set Z).Countable)
    (l : UnboundedExtendibles B) :
    ∃ C, Chosen B C ∧ PairProperties B C ∧
      SameOrders (Foundations.Berkeley.N B).carrier B C ∧
      (Many (Foundations.Berkeley.N B).carrier B → Fifth (Foundations.Berkeley.N B).carrier C) ∧
      (Five (Foundations.Berkeley.N B).carrier B → Five (Foundations.Berkeley.N B).carrier C) := by
  obtain ⟨C,c,p,e⟩ := same_orders m n l
  exact ⟨_,c,p,e,fun x => (e.many x).fifth c.zfc c.unbounded,c.five⟩

end
end V3Transfer
