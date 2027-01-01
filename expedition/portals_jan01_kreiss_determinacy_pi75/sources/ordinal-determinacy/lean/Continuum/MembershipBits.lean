import Continuum.RestrictedSplit
namespace CanonicalContinuum.Diagram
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
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

theorem upward (m : ModelsZF M) (n : ModelsZF N) (s : M ⊆ N) (k : K ∈ M)
    (p : Chart M K F) : Chart N K F := by
  obtain ⟨X,l,a,D,j,z,d,u,t,r⟩ := p
  have c := (cartesian_iff m k l).mp a
  refine ⟨X,s l,(cartesian_iff n (s k) (s l)).mpr c,D,s j,z,d,u,?_,r⟩
  intro i h
  obtain ⟨A,b,f,q⟩ := t _ h
  exact ⟨A,s b,f,q⟩

theorem chart_def (m : ModelsZF M) (k : Λ ∈ M) (f : F ∈ M) (p : Chart M Λ F) :
    Def M ZFSet.IsOrdinal F := by
  apply Def.by_unique m f (chart_code (some (0 : Fin 1)) none) ![Λ]
  · intro j; fin_cases j; exact parameter k (isOrdinal_toZFSet _)
  intro y _
  change Chart M Λ y ↔ y = F
  exact ⟨fun q => chart_agree m m k k q p,fun r => r.symm ▸ p⟩

def Symbol (M K F q : Z) :=
  ∃ i ∈ K, ∃ j ∈ K, Number F q i j ∧ ∃ x ∈ M, ∃ y ∈ M,
    Computes M K F i x ∧ Computes M K F j y ∧ x ∈ y

def bits (M K F : Z) := K.sep (Symbol M K F)
def Edge (F S i j : Z) := ∃ q ∈ S, Number F q i j

theorem symbol_code (k f q : ι) : Expressible (fun M v => Symbol M (v k) (v f) (v q)) := by
  unfold Symbol
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (number_expr _ _ _ _)
  iterate 2 apply Expressible.bound
  iterate 2 apply Expressible.conj (computes_code _ _ _ _)
  firstOrder

theorem edge_code (f s i j : ι) : Expressible (fun _ v => Edge (v f) (v s) (v i) (v j)) := by
  unfold Edge
  apply Expressible.bounded
  exact number_expr _ _ _ _

theorem bits_od (m : ModelsZF M) (k : Λ ∈ M) (f : F ∈ M) (p : Chart M Λ F) :
    OD M (bits M Λ F) := by
  have e := symbol_code (some (0 : Fin 2)) (some 1) none
  have l : InModel M ![Λ,F] := by intro i; fin_cases i; exact k; exact f
  have t : bits M Λ F ∈ M := e.sep m k _ l
  have a : Expressible (fun M (v : Option (Fin 2) → Z) =>
      v none ∈ v (some 0) ∧ Symbol M (v (some 0)) (v (some 1)) (v none)) :=
    (Expressible.member _ _).conj e
  exact od_iff.mpr (Def.by_members m t a ![Λ,F] (by
    intro i; fin_cases i
    · exact parameter k (isOrdinal_toZFSet _)
    exact chart_def m k f p) (fun _ _ => mem_sep.symm))

theorem edge_iff (p : Full K F) (v : UniqueValues F) (l : i ∈ K) (a : j ∈ K) :
    Edge F (bits M K F) i j ↔ ∃ x ∈ M, ∃ y ∈ M,
      Computes M K F i x ∧ Computes M K F j y ∧ x ∈ y := by
  constructor
  · rintro ⟨q,u,t⟩
    obtain ⟨_,_,_,_,_,r,d⟩ := mem_sep.mp u
    obtain ⟨rfl,rfl⟩ := number_unique v t r
    exact d
  intro h
  obtain ⟨q,u,t⟩ := p i l j a
  exact ⟨q,mem_sep.mpr ⟨u,i,l,j,a,t,h⟩,t⟩

end
end CanonicalContinuum.Diagram
