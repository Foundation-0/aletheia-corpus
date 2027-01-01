import Continuum.ParameterFinal
namespace CanonicalContinuum.Composition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K

/-- Read the principal lower set of the second coordinate from a single
nice name for the order on a fixed set. -/
def col (P K T i : Z) := filterPairs (prod K P) fun j p => pair (pair j i) p ∈ T

theorem col_iff : pair j p ∈ col P K T i ↔ j ∈ K ∧ p ∈ P ∧ pair (pair j i) p ∈ T := by
  rw [col,pair_filterPairs,pair_mem_prod,and_assoc]

theorem col_mem (m : ModelsZF M) (p : P ∈ M) (k : K ∈ M) (t : T ∈ M) (l : i ∈ K) :
    col P K T i ∈ M := by
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      pair (pair (v (some none)) (v (some (some (some 0))))) (v none) ∈
        v (some (some (some 1)))) := by apply Limit.pair_link
  exact Long.filter_in m (m.product k p) e (i := ![i,T])
    (by intro j; fin_cases j; exact m.trans _ k l; exact t) (fun _ _ _ => Iff.rfl)

theorem col_down (b : Base M P R) (d : Down K₂ R T) (l : i ∈ K) :
    Down K R (col P K T i) :=
  fun h w e => col_iff.mpr ⟨h,b.left w,d (pair_mem_prod.mpr ⟨h,l⟩) w (col_iff.mp e).2.2⟩

theorem col_read (g : Generic M P R G) (l : i ∈ K) :
    j ∈ readBits K G (col P K T i) ↔ relates (readBits K₂ G T) j i := by
  constructor
  · intro h
    obtain ⟨u,_,k,w⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,l⟩,_,k,(col_iff.mp w).2.2⟩
  intro h
  obtain ⟨u,_,k,w⟩ := mem_sep.mp h
  have a := (pair_mem_prod.mp u).1
  exact mem_sep.mpr ⟨a,_,k,col_iff.mpr ⟨a,g.cond _ k,w⟩⟩

theorem compose (b : Base M P R) (a : Covers P R K T U p) (c : Covers P R K U V p) :
    Covers P R K T V p := by
  intro i h q l t
  obtain ⟨x,_,r,s⟩ := a i h q l t
  obtain ⟨y,k,w,f⟩ := c i h x (b.chain r l) s
  exact ⟨_,k,b.chain w r,f⟩

end
end CanonicalContinuum.Composition
