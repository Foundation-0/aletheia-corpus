import Continuum.DefinedOpens
namespace CanonicalContinuum.Parameters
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

def gather (M P R D : Z) := P.sep fun p =>
  ∃ i ∈ D, ∃ X ∈ opens M P R, Numbered M X i ∧ p ∈ X

theorem gather_iff : p ∈ gather M P R D ↔ p ∈ P ∧
    ∃ i ∈ D, ∃ X ∈ opens M P R, Numbered M X i ∧ p ∈ X := by
  rw [gather,mem_sep]

theorem gather_od (m : ModelsZF M) (o : OD M P) (r : OD M R) (d : D ∈ HOD M) :
    OD M (gather M P R D) := by
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), ∃ X ∈ v (some 1), Numbered M X i ∧ v none ∈ X) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (numbered_code _ _)
    firstOrder
  have a := ((Pred.of_code (T := IsOrdinal) m e).constants (f := ![D,opens M P R]) (by
    intro i; fin_cases i; exact od_iff.mp (HOD.od d); exact od_iff.mp (opens_od m o r)))
  apply od_iff.mpr
  apply Class.capture m _ o.1 (by unfold gather; exact sep_subset)
  exact (Pred.conj (od_iff.mp o).members a).change (fun _ _ => gather_iff.symm)

structure Basis (M N P R I : Z) : Prop where
  ambient : ModelsZF M
  forcing : Base N P R
  points : OD M P
  relation : OD M R
  index : Index M (opens M P R) I
  available : ∀ {X : Z}, OD M X → X ⊆ P → X ∈ N

namespace Basis
local notation "O" => opens M P R
local notation "R₀" => order M O I
variable (d₀ : Basis M N P R I)
include d₀

theorem base : Base (HOD M) I R₀ :=
  present d₀.ambient (opens_od d₀.ambient d₀.points d₀.relation) d₀.index

theorem indexed (x : X ∈ O) : ∃ i ∈ I, Numbered M X i := by
  obtain ⟨i,⟨_,h⟩,_⟩ := number_od d₀.ambient ((open_iff d₀.ambient).mp x).2.2
  exact ⟨_,(d₀.index.entries _).mpr ⟨_,x,h⟩,h⟩

theorem dense (k : D ∈ HOD M) (h : Dense (fun i => i ∈ I) (relates R₀) D) :
    gather M P R D ∈ N ∧ Dense (fun p => p ∈ P) (relates R) (gather M P R D) := by
  have m := d₀.ambient
  have b := d₀.forcing
  have a := gather_od m d₀.points d₀.relation k
  refine ⟨d₀.available a (fun _ i => (gather_iff.mp i).1),fun _ i => (gather_iff.mp i).1,?_,?_⟩
  · intro p i
    by_contra u
    have w : p ∈ away P R (gather M P R D) :=
      away_iff.mpr ⟨i,fun _ _ e j => u ⟨_,j,e⟩⟩
    have x := away_open m b d₀.points d₀.relation a ⟨_,w⟩
    obtain ⟨j,v,y⟩ := d₀.indexed x
    obtain ⟨l,f,g⟩ := h.2.1 _ v
    obtain ⟨Z₀,z,_,_,n,t,s⟩ := (order_iff d₀.index).mp g
    obtain rfl := identifies m y t
    obtain ⟨q,c⟩ := ((open_iff m).mp z).1
    obtain ⟨e,d⟩ := away_iff.mp (s c)
    exact d _ e (b.reflexive e) (gather_iff.mpr ⟨e,l,f,_,z,n,c⟩)
  intro p i q j e
  obtain ⟨_,x,y,X,k,n,w⟩ := gather_iff.mp i
  exact gather_iff.mpr ⟨j,x,y,X,k,n,((open_iff m).mp k).2.1.2 _ w _ j e⟩

end Basis

end
end CanonicalContinuum.Parameters
