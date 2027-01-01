import Continuum.LowStage
namespace CanonicalContinuum.Low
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
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
structure Domain (M : Z) (ε : UniversalDet.Ord) (X T : Z) : Prop where
  stage : Stage M ε T
  moves : X ⊆ T
  plays : sequences M X ⊆ T
  histories : Positions M X ⊆ T
  answers : prod (Positions M X) X ⊆ T

theorem domain (m : ModelsZF M) (e : E₀ ∈ M) (h : Ω₀ < ε)
    (r : PowerBound M ε) (l : α < ε) : ∃ T, Domain M ε A₀ T := by
  have s := Stage.initial m e (max_lt h l)
  have x := Limit.Packing.sub (le_max_right Ω₀ α)
  have i := Limit.Packing.sub (le_max_left Ω₀ α)
  have a := s.power m e r
  have b := a.power m e r
  have c := b.power m e r
  have d := c.power m e r
  have f := d.power m e r
  let T := (max Ω₀ α).toZFSet
  let U := space M (space M (space M T))
  have sub : space M (prod omegaZ A₀) ⊆ U := by
    intro z q
    obtain ⟨y,k⟩ := in_space.mp q
    exact in_space.mpr ⟨fun _ g => s.rect m i x (y g),k⟩
  have y : A₀ ⊆ U := fun _ k => b.grow m (a.grow m (s.grow m (x k)))
  have z : Positions M A₀ ⊆ U := fun _ k => sub (mem_sep.mp k).1
  have j : U ⊆ space M (space M U) := fun _ k => d.grow m (c.grow m k)
  exact ⟨_,f,fun _ k => j (y k),fun _ k => j (sub (mem_sep.mp k).1),
    fun _ k => j (z k),c.rect m z y⟩

theorem pay_sub (m : ModelsZF M) (a : IsPayoff M X A) : A ⊆ sequences M X := by
  intro x h
  obtain ⟨y,rfl⟩ := a.2 _ h
  exact all_sequences y (m.trans _ a.1 h)

theorem seq_eq (m : ModelsZF M) (v : ModelsZF V) (s : M ⊆ V)
    (o : OldPlays M V) (x : X ∈ M) : sequences V X = sequences M X := by
  ext z
  constructor
  · intro k
    obtain ⟨y,rfl⟩ := isFunc_iff_play.mp (mem_sep.mp k).2
    exact all_sequences y (o X x y (v.trans _ (sequences_in v (s x)) k))
  intro k
  obtain ⟨y,rfl⟩ := isFunc_iff_play.mp (mem_sep.mp k).2
  exact all_sequences y (s (m.trans _ (sequences_in m x) k))

theorem pos_eq (m : ModelsZF M) (v : ModelsZF V) (s : M ⊆ V) (x : X ∈ M) :
    Positions V X = Positions M X := by
  ext z
  constructor
  · intro k
    obtain ⟨l,rfl⟩ := as_list k
    exact position m x l
  intro k
  obtain ⟨l,rfl⟩ := as_list k
  exact position v (s x) l

end
end CanonicalContinuum.Low
