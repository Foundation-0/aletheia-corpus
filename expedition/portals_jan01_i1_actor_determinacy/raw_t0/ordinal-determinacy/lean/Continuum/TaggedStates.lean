import Continuum.ValidProgram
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
local notation "Good" => WinningRule seat M w₀ o₀ X A
local notation "Pool" => Stock seat M X A Y

def StateTest (b : Seat) (M w o X A Y z : Z) :=
  z = o ∨ ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, WinningRule b M w o X A B h H ∧
    ∃ s ∈ B, Tagged M B h H s z

def states (b : Seat) (M X A Y : Z) :=
  M.sep (StateTest b M w₀ o₀ X A Y)

theorem state_code (b : Seat) (w o x a y z : ι) :
    Expressible (fun M v => StateTest b M (v w) (v o) (v x) (v a) (v y) (v z)) := by
  unfold StateTest
  apply Expressible.disj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (valid_code _ _ _ _ _ _ _ _)
  apply Expressible.bounded
  apply tagged_code

local notation "Σ₀" => states seat M X A Y

theorem state_iff (m : ModelsZF M) (l : Y ∈ M) :
    z ∈ Σ₀ ↔ z = o₀ ∨ ∃ B ∈ Y, ∃ h ∈ B, ∃ H ∈ Y, Good B h H ∧ ∃ s ∈ B, z = tag B h H s := by
  unfold states
  rw [mem_sep]
  constructor
  · rintro ⟨_,c|⟨B,b,h,v,H,k,d,s,e,q⟩⟩
    · exact .inl c
    exact .inr ⟨B,b,h,v,H,k,d,s,e,(tagged_iff m (m.trans _ l b) v (m.trans _ l k)).mp q⟩
  rintro (rfl|⟨B,b,h,v,H,k,d,s,e,rfl⟩)
  · exact ⟨natZ_mem m 0,.inl rfl⟩
  have a := m.trans _ l b
  have u := m.trans _ l k
  exact ⟨m.ordered (m.ordered a (m.ordered (m.trans _ a v) u)) (m.trans _ a e),
    .inr ⟨B,b,h,v,H,k,d,s,e,(tagged_iff m a v u).mpr rfl⟩⟩

theorem zero_def (m : ModelsZF M) (o : ∀ x : Z, x.IsOrdinal → π x) :
    Def M π o₀ := parameter (natZ_mem m 0) (o _ ((isOrdinal_toZFSet Ω₀).mem (natZ_in_omega 0)))

theorem states_def (m : ModelsZF M) (o : ∀ x : Z, x.IsOrdinal → π x)
    (v : Def M π X) (a : Def M π A) (u : Def M π Y) (b : Seat) :
    Def M π (states b M X A Y) := by
  have k : Class M π (states b M X A Y) := by
    have i : ∀ j, Def M π (![w₀,o₀,X,A,Y] j) := by
      intro j; fin_cases j
      · exact parameter m.omega_mem (o _ (isOrdinal_toZFSet _))
      · exact zero_def m o
      · exact v
      · exact a
      exact u
    apply ((Pred.of_code m (state_code b (some 0) (some 1) (some 2) (some 3)
      (some 4) none)).constants i).change
    intro x h
    exact ⟨fun t => mem_sep.mpr ⟨h (),t⟩,fun t => (mem_sep.mp t).2⟩
  apply k.capture m (m.adjoin (natZ_mem m 0)
    (m.product (m.product u.1 (m.product (m.union _ u.1) u.1)) (m.union _ u.1)))
  intro z j
  rw [state_iff m u.1] at j
  apply mem_insert_iff.mpr
  rcases j with rfl|⟨B,g,h,l,H,p,_,s,t,rfl⟩
  · exact .inl rfl
  exact .inr (pair_mem_prod.mpr ⟨pair_mem_prod.mpr
    ⟨g,pair_mem_prod.mpr ⟨mem_sUnion.mpr ⟨_,g,l⟩,p⟩⟩,mem_sUnion.mpr ⟨_,g,t⟩⟩)

end
end CanonicalContinuum.Referee
