import V3Transfer.Many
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
open UniversalDet.MitchellChoice.Descent

open CanonicalContinuum.Definition

/-- Companion statement for the same two outer models, including the fixed parameter. -/
structure PairProperties (B C : Z) : Prop where
  generic : Geology.Ground B C
  count : (C : Set Z).Countable
  zfc : ModelsZFC C
  ch : CH C
  unbounded : UnboundedExtendibles C
  ground : Class C IsOrdinal B
  ordinals : ∀ α : UniversalDet.Ord, α.toZFSet ∈ C ↔ α.toZFSet ∈ B
  reals : CanonicalContinuum.Collapse.reals C = CanonicalContinuum.Collapse.reals B
  lists : ∀ s : ℕ → Z, (∀ n, (s n).IsOrdinal) → (seqZ s ∈ C ↔ seqZ s ∈ B)
  hod : HOD C = HOD B
  fixed : ∀ s : ℕ → Z, seqZ s ∈ B → (∀ n, (s n).IsOrdinal) →
    Parameters.hereditary C {seqZ s} = Parameters.hereditary B {seqZ s}
  canonical : CanonicalContinuum.Canonical.Identity B C
  payoffs : ∀ X ∈ B, ∀ A, (IsPayoff C X A ∧ OD C A) ↔ (IsPayoff B X A ∧ OD B A)
  parameters : ∀ X ∈ B, ∀ s : ℕ → Z, seqZ s ∈ B → (∀ n, (s n).IsOrdinal) → ∀ A,
    (IsPayoff C X A ∧ Def C (Definition.With (seqZ s)) A) ↔
    (IsPayoff B X A ∧ Def B (Definition.With (seqZ s)) A)
  winners : ∀ X ∈ B, ∀ A, IsPayoff B X A → IsPayoff C X A ∧
    (∀ i, Wins C X A i ↔ Wins B X A i) ∧
    (WinnerIn C X A ↔ WinnerIn B X A) ∧ (¬ WinnerIn C X A ↔ ¬ WinnerIn B X A)
  od : UniversalOD C ↔ UniversalOD B

theorem Chosen.pair_properties (c₀ : Chosen B C) : PairProperties B C := by
  have m := c₀.transfer.model.1
  have s := c₀.shared
  obtain ⟨h,p,q,r⟩ := c₀.transfer.equal c₀.recovered
  refine ⟨c₀.extensionOf,s.count,s.model,c₀.ch,c₀.unbounded,c₀.recovered,s.ordinals,
    reals_eq m s.model.1 s.ground s.plays,fun a o => ⟨fun l => (c₀.transfer.old_list a l o).1,
    fun l => s.ground l⟩,h,fun _ a _ => c₀.parameter_hod a,c₀.identity,p,
    fun _ b _ d _ => q _ b _ d,?_,r⟩
  intro X x A a
  obtain ⟨i,j,k,l,_⟩ := s.games m x a
  exact ⟨i,j,k,l⟩

/-- Both statements use the same coding point and normal-measure bijections. -/
structure SameOrders (D B C : Z) : Prop where
  measurable : ∀ κ, Cutoffs.Measurable B κ ↔ Cutoffs.Measurable C κ
  power : ∀ κ, Cutoffs.Measurable B κ → ∀ δ, Size B (powers B κ.toZFSet) δ →
    Size C (powers C κ.toZFSet) δ
  bijection : ∀ κ, Cutoffs.Measurable B κ →
    Bijection C κ.toZFSet (normals B κ.toZFSet) (normals C κ.toZFSet)
  generated : ∀ κ, Cutoffs.Measurable B κ → ∀ U, OrdNormal B κ.toZFSet U →
    OrdNormal C κ.toZFSet (plus C κ.toZFSet U) ∧ U ⊆ plus C κ.toZFSet U ∧
    (∀ H, OrdNormal C κ.toZFSet H → U ⊆ H → H = plus C κ.toZFSet U) ∧
    (∀ H, OrdNormal B κ.toZFSet H → (Mitchell B κ.toZFSet U H ↔
      Mitchell C κ.toZFSet (plus C κ.toZFSet U) (plus C κ.toZFSet H))) ∧
    (∀ a, AtRank C κ.toZFSet (plus C κ.toZFSet U) a ↔ AtRank B κ.toZFSet U a) ∧
    (plus C κ.toZFSet U ∩ powers D κ.toZFSet = U ∩ powers D κ.toZFSet)
  exactSize : ∀ κ, Cutoffs.Measurable B κ → ∀ T a X, FullFiber D B κ.toZFSet T a X →
    Expanded.Realized D B κ.toZFSet T a → ∀ δ ≥ κ, Size B X δ →
    ∃ Y, FullFiber D C κ.toZFSet T a Y ∧ Bijection C κ.toZFSet X Y ∧ Size C Y δ
  many : Many D B → Many D C

theorem Chosen.orders (c₀ : Chosen B C) (s : D ⊆ B) : SameOrders D B C := by
  refine ⟨fun _ => c₀.measurable,fun _ h => (c₀.preserves _ (.inl h)).power,
    fun _ h => (c₀.preserves _ (.inl h)).corr.all,?_,
    fun _ h _ _ _ x r _ l d => exact_fiber_size (c₀.preserves _ (.inl h)) s x r l d,c₀.many s⟩
  intro κ h U u
  have t := (c₀.preserves _ (.inl h)).corr
  exact ⟨t.up u,inside t.sub u,fun _ w => t.unique_extension u w,
    fun _ w => t.test u w,fun _ => t.rank u,t.trace u (fun _ k => upwards s k)⟩

theorem same_orders (m : ModelsZFC B) (n : (B : Set Z).Countable) (l : UnboundedExtendibles B) :
    ∃ C, Chosen B C ∧ PairProperties B C ∧ SameOrders (Foundations.Berkeley.N B).carrier B C := by
  obtain ⟨C,c⟩ := companion m n l
  exact ⟨_,c,c.pair_properties,c.orders (Foundations.Berkeley.sub B)⟩

end
end V3Transfer
