import Continuum.LabelAsk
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
variable {φ : Letter B → Letter w.state} {hist : List (Letter K)}

structure Translation (T : Z) (w : Weak.Program M K) where
  program : Weak.Program (Parameters.hereditary M T) K
  read : Letter program.state → Letter w.state
  graph : letterZ read ∈ M
  initial : read program.start = w.start
  names : ∀ r, Def M (Params T) (read r).val
  next : ∀ b r, Available T w b (read r) → ∀ (t : Letter program.state) (x : Letter K),
    pair t.val x.val ∈ program.ask b r → pair (read t).val x.val ∈ w.ask b (read r)

theorem translate (m : ModelsZF M) (t : T ∈ I₀) (k : K ∈ I₀) (a : K.Nonempty)
    (h : Def M π w.code) : Nonempty (Translation T w) := by
  have v := Parameters.model m (Parameters.definable m t)
  obtain ⟨s,e⟩ := components m h
  obtain ⟨p,q⟩ := components m e
  obtain ⟨B,φ,c⟩ := codebook m t s
  obtain ⟨j,g⟩ := (c.range w.start).mp p
  obtain ⟨_,u⟩ := a
  let Y := Positions I₀ K
  let L := instructions K B Y b₀ (letterZ φ) r₀
  have l : L ∈ I₀ := install m t k c.small (positions_in v k) s c.graph q
  let r : Weak.Program I₀ K := ⟨B,j,L,c.small,l,
    fun b i => total (position v k b) i ⟨_,u⟩ _ _ _⟩
  refine ⟨⟨r,φ,c.graph.1,g,fun i => (c.range _).mpr ⟨i,rfl⟩,?_⟩⟩
  intro b i f y x z
  have d := position v k b
  have o := (present m k c i d).mp f
  change pair y.val x.val ∈ Weak.request B K L (posZ b) i.val at z
  have g := (mem_sep.mp z).2
  exact (wire_iff φ i y x d).mp (((pair_filterPairs.mp g).2).resolve_right (fun j => j o))

end
end CanonicalContinuum.Labels
