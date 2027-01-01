import Continuum.PrefixHOD
namespace CanonicalContinuum.Referee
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {π : Z → Prop}
local notation "o₀" => natZ 0
local notation "w₀" => omegaZ

def WinningRule (b : Seat) (M w o X A B h H : Z) :=
  Total M w X B H ∧ ∀ F ∈ M, IsFunc w X F → ∀ R ∈ M, IsFunc w B R →
    Record b M w o X B h H F R → Weak.Outcome b F A

theorem valid_code (b : Seat) (w o x a u h t : ι) :
    Expressible (fun M v => WinningRule b M (v w) (v o) (v x) (v a) (v u) (v h) (v t)) := by
  unfold WinningRule
  apply Expressible.conj (total_code _ _ _ _)
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl (record_code _ _ _ _ _ _ _ _ _)
  cases b <;> firstOrder

theorem valid_iff (m : ModelsZF M) (v : X ∈ M) (a : Weak.Program M X) :
    WinningRule seat M w₀ o₀ X A a.state a.start.val a.rule ↔ a.Wins seat A := by
  constructor
  · exact fun z x f r g p => z.2 _ f (play_isFunc x) _ g (play_isFunc r)
      ((record_iff m v a).mpr p)
  intro z
  refine ⟨(total_iff m a.states v).mpr a.total,?_⟩
  intro F f i R g j p
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp i
  obtain ⟨r,rfl⟩ := isFunc_iff_play.mp j
  exact z x f r g ((record_iff m v a).mp p)

def Stock (b : Seat) (M X A Y : Z) :=
  ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, WinningRule b M w₀ o₀ X A B h H

theorem stock (m : ModelsZF M) (v : X ∈ M) (p : Weak.Can M X A seat) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ Stock seat M X A (rankIn M α) := by
  obtain ⟨a,c⟩ := p
  have u := m.pair _ a.states _ a.instructions
  exact ⟨_,m.rankOrdinal u,_,rankIn_iff.mpr ⟨a.states,rank_lt_of_mem
    (show a.state ∈ ({a.state,a.rule} : Z) by simp)⟩,_,a.start.property,_,
    rankIn_iff.mpr ⟨a.instructions,rank_lt_of_mem (show a.rule ∈ ({a.state,a.rule} : Z)
      by simp)⟩,(valid_iff m v a).mpr c⟩

def tag (B h H s : Z) := pair (pair B (pair h H)) s

theorem tag_ne : tag B h H s ≠ o₀ := by
  have a : ({pair B (pair h H)} : Z) ∈ tag B h H s := by simp [tag,pair]
  intro e
  rw [e] at a
  simp [natZ] at a

theorem tag_eq : tag B h H s = tag C i L t ↔ B = C ∧ h = i ∧ H = L ∧ s = t := by
  simp only [tag,pair_inj,and_assoc]

def Tagged (M B h H s z : Z) :=
  ∃ u ∈ M, ∃ v ∈ M, u = pair h H ∧ v = pair B u ∧ z = pair v s

theorem tagged_code (b h t s z : ι) :
    Expressible (fun M v => Tagged M (v b) (v h) (v t) (v s) (v z)) := by
  unfold Tagged
  firstOrder

theorem tagged_iff (m : ModelsZF M) (k : B ∈ M) (v : h ∈ B) (u : H ∈ M) :
    Tagged M B h H s z ↔ z = tag B h H s := by
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,rfl⟩; rfl
  intro e
  have a := m.ordered (m.trans _ k v) u
  exact ⟨_,a,_,m.ordered k a,rfl,rfl,e⟩

end
end CanonicalContinuum.Referee
