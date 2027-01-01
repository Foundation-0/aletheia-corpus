import Continuum.LabelJoin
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

theorem compressed (m : ModelsZF M) (i : x ∈ M) (v : Def M (Params (Ext M x)) y) :
    ∃ S ∈ Γ, Def M (Params {pair x S}) y := by
  obtain ⟨F,f,c⟩ := Referee.chart_exists m (Branches.omega_card m) le_rfl
  obtain ⟨j,n,φ,d,a,b,t⟩ := def_iff.mp v
  obtain ⟨G,g,u,r⟩ := Parameters.make_args (T := Ext M x) m d a
    (fun j => parameter (a j) (b j))
  let S := bundle M F G
  have s : S ∈ Γ := bundle_mem m f g.1
  let L := ({pair x S} : Z)
  have h : Def M (Params L) (pair x S) :=
    parameter (m.ordered i (in_space.mp s).2) (.inr (mem_singleton.mpr rfl))
  obtain ⟨p,q⟩ := components m h
  refine ⟨_,s,Def.compose (T := fun z => ∃ l, d l = z)
    (Def.intro j φ d a (fun l => ⟨l,rfl⟩) t) ?_⟩
  rintro _ _ ⟨l,rfl⟩
  rcases b l with z|z
  · exact parameter (a _) (.inl z)
  rcases mem_insert_iff.mp z with e|e
  · rwa [e]
  have o : Def M (Params L) w₀ := parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
  let w := fun j : Fin 7 => some j
  refine Def.by_unique m (a _) (slice_code (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) none)
    ![w₀,F,o₀,o₁,ℜ,S,natZ l.val] ?_ ?_
  · intro k; fin_cases k
    · exact o
    · exact (Diagram.chart_def m m.omega_mem f c).enlarge (fun _ l => .inl l)
    · exact Parameters.number m 0
    · exact Parameters.number m 1
    · exact o.power m
    · exact q
    exact Parameters.number m l.val
  intro _ _
  exact unbundle m f c (isFunc_unique u) (natZ_in_omega l.val) e (r l)

end
end CanonicalContinuum.Labels
