import Continuum.ImageRelations
namespace CanonicalContinuum.Images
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
open UniversalDet.Approx
local notation "Θ" => γ.toZFSet

theorem surjection_def (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (f : F ∈ M)
    (t : Surjects ℜ K F) : Def M (Params (Labels.Ext M x)) F := by
  have r := Collapse.reals_mem m
  obtain ⟨A,a,p⟩ := Star.diagram m r k f (isFunc_unique t.1)
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      Surjects (v (some 0)) (v (some 1)) (v none) ∧
      Star.Diagram (v (some 0)) (v (some 1)) (v none) (v (some 2))) := by
    unfold Surjects Star.Diagram
    firstOrder
  refine Def.by_unique m f e ![ℜ,K,A] ?_ ?_
  · intro j; fin_cases j
    · have v : Def M (Params (Labels.Ext M x)) w₀ :=
        parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
      exact v.power m
    · exact parameter k (.inl o)
    exact binary_rel m (in_space.mp a).2 (in_space.mp a).1
  intro G _
  change Surjects ℜ K G ∧ Star.Diagram ℜ K G A ↔ G = F
  refine ⟨?_,fun l => l.symm ▸ ⟨t,p⟩⟩
  rintro ⟨u,q⟩
  ext z
  constructor
  · intro i
    obtain ⟨_,h,_,_,rfl⟩ := mem_prod.mp (u.1.1 i)
    obtain ⟨_,_,l⟩ := (isFunc_iff.mp t.1).2.2 _ h
    rwa [Star.diagram_unique o.isTransitive o.isTransitive u t q p h i l]
  intro i
  obtain ⟨_,h,_,_,rfl⟩ := mem_prod.mp (t.1.1 i)
  obtain ⟨_,_,l⟩ := (isFunc_iff.mp u.1).2.2 _ h
  rwa [Star.diagram_unique o.isTransitive o.isTransitive t u p q h i l]

theorem surjection_in (m : ModelsZF M) (i : x ∈ M) (a : ∀ y ∈ x, y.IsOrdinal)
    (k : K ∈ M) (o : K.IsOrdinal) (f : F ∈ M) (t : Surjects ℜ K F) :
    F ∈ Labels.Inner M x := by
  have n := Labels.inner_model m i a
  have b := Labels.parameters_in m i a
  apply Parameters.introduce m (Parameters.sub b) (surjection_def m k o f t)
  intro z h
  obtain ⟨_,p,_,l,rfl⟩ := mem_prod.mp (t.1.1 h)
  exact n.ordered (n.trans _ b (mem_insert_of_mem _ (Parameters.reals_sub m p)))
    (Parameters.ord_mem m (m.trans _ k l) (o.mem l))

end
end CanonicalContinuum.Images
