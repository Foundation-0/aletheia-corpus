import Continuum.LabelCompress
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
local notation "ℜ" => space M omegaZ
local notation "Γ" => Parameters.realSets M
local notation "o₁" => natZ 1

theorem real_lists (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal)
    (g : G ∈ M) (u : IsFunc w₀ Γ G) : G ∈ Inner M x := by
  obtain ⟨F,f,c⟩ := Referee.chart_exists m (Branches.omega_card m) le_rfl
  let S := bundle M F G
  have s : S ∈ Γ := bundle_mem m f g
  let L := Ext M x
  have h : Def M (Params L) w₀ := parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
  let w := fun j : Fin 7 => some j
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ j ∈ v (w 0), ∃ X ∈ v (w 6), v none = pair j X ∧
        Slice (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5)) j X) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply slice_code
  have p := parameters_in m i o
  apply Parameters.introduce m (Parameters.sub p)
  · refine Def.by_members m g e ![w₀,F,o₀,o₁,ℜ,S,Γ] ?_ ?_
    · intro k; fin_cases k
      · exact h
      · exact (Diagram.chart_def m m.omega_mem f c).enlarge (fun _ l => .inl l)
      · exact Parameters.number m 0
      · exact Parameters.number m 1
      · exact h.power m
      · exact parameter (in_space.mp s).2 (.inr (mem_insert_of_mem _ s))
      exact (h.power m).power m
    intro z _
    change (∃ j ∈ w₀, ∃ X ∈ Γ, z = pair j X ∧ Slice w₀ F o₀ o₁ ℜ S j X) ↔ z ∈ G
    constructor
    · rintro ⟨j,a,X,b,rfl,r⟩
      obtain ⟨Y,l,d⟩ := (isFunc_iff.mp u).2.2 j a
      rwa [(unbundle m f c (isFunc_unique u) a l d).mp r]
    intro k
    obtain ⟨j,a,X,b,rfl⟩ := mem_prod.mp (u.1 k)
    exact ⟨_,a,_,b,rfl,(unbundle m f c (isFunc_unique u) a b k).mpr rfl⟩
  intro z k
  obtain ⟨j,a,X,b,rfl⟩ := mem_prod.mp (u.1 k)
  have n := inner_model m i o
  exact n.ordered (n.trans _ n.omega_mem a) (n.trans _ p (mem_insert_of_mem _ b))

end
end CanonicalContinuum.Labels
