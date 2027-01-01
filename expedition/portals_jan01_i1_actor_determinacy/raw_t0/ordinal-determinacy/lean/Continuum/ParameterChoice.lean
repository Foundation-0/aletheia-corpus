import Continuum.ParameterZF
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

theorem hod_zf (m : ModelsZF M) : ModelsZF (HOD M) := by
  rw [← hod m]
  exact model m (Def.empty m)

theorem join_hod (m : ModelsZF M) (a : OD M x) (s : x ⊆ HOD M) : x ∈ HOD M := by
  rw [← hod m] at s ⊢
  exact introduce m m.empty ((od_iff.mp a).enlarge (fun _ i => .inl i)) s

def Picks (_ X y : Z) := y ∈ X

def selectOne (M X y : Z) := Referee.Chosen Picks M X y

theorem selects (x y : ι) : Expressible (fun M v => selectOne M (v x) (v y)) :=
  Referee.chosen_code Picks (fun i j => Expressible.member j i) _ _

theorem select_exists (m : ModelsZF M) (h : X ∈ HOD M) (u : X.Nonempty) :
    ∃ y ∈ M, selectOne M X y := by
  obtain ⟨z,k⟩ := u
  exact Referee.chosen_exists Picks m ⟨_,HOD.od (HOD.trans _ _ h k),k⟩

theorem hod_zfc (m : ModelsZF M) : ModelsZFC (HOD M) := by
  have k := hod_zf m
  refine ⟨k,?_⟩
  intro A a e
  let F := filterPairs (prod A (⋃₀ A)) (selectOne M)
  have b := k.union _ a
  have s : F ⊆ prod A (⋃₀ A) := sep_subset
  have h : Def M IsOrdinal A := od_iff.mp (HOD.od a)
  have t : Class M IsOrdinal F := by
    have r : Expressible (fun M (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair x y ∧ selectOne M x y) := by
      iterate 2 apply Expressible.bounded
      apply Expressible.conj
      · firstOrder
      apply selects
    apply ((Pred.of_code m r).constants (f := ![A,⋃₀ A])
      (by intro i; fin_cases i; exact h; exact union_def m h)).change
    intro v _
    change (∃ x ∈ A, ∃ y ∈ ⋃₀ A, v () = pair x y ∧ selectOne M x y) ↔ v () ∈ F
    constructor
    · rintro ⟨x,i,y,j,l,p⟩
      rw [l]
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,p⟩
    intro l
    obtain ⟨x,i,y,j,r⟩ := mem_prod.mp (s l)
    rw [r] at l
    exact ⟨x,i,y,j,r,(pair_filterPairs.mp l).2⟩
  have z := k.product a b
  have f := join_hod m (od_iff.mpr (t.capture m (HOD.od z).1 s))
    (fun _ i => k.trans _ z (s i))
  refine ⟨_,f,isFunc_iff.mpr ⟨s,?_,?_⟩,fun _ _ _ u => (pair_filterPairs.mp u).2.1⟩
  · intro x y z i j
    have u := pair_filterPairs.mp i
    have v := pair_filterPairs.mp j
    have w := m.trans _ (HOD.od b).1
    exact Referee.chosen_unique Picks m (w (pair_mem_prod.mp u.1).2) (w (pair_mem_prod.mp v.1).2)
      u.2 v.2
  intro x i
  obtain ⟨y,_,p⟩ := select_exists m (k.trans _ a i) (e x i)
  have j := mem_sUnion_of_mem p.1 i
  exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,p⟩⟩

end
end CanonicalContinuum.Parameters
