import Continuum.RefereeRecord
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

/-- A unique rank definition, using only ordinal parameters in the rank. -/
def RankOD (M x : Z) := ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ x ∈ rankIn M α ∧
  ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z),
    InModel (rankIn M α) v ∧ (∀ i, (v i).IsOrdinal) ∧
      ∀ y ∈ rankIn M α, Holds (rankIn M α) φ (bindVar y v) ↔ y = x

theorem rank_definition (m : ModelsZF M) (h : OD M x) : RankOD M x := by
  obtain ⟨k,n,φ,v,u,e,t⟩ := h
  have z := m.pair _ k _ (tuple_mem m u)
  obtain ⟨α,l,a,_,q⟩ := (reflects m φ).above m (m.rankOrdinal z)
  have d := rankIn_iff.mpr ⟨z,l⟩
  have tr := rankIn_trans m.trans α
  have b := tr _ d (show x ∈ ({x,ZFSet.range v} : Z) by simp)
  have c := tr _ d (show ZFSet.range v ∈ ({x,ZFSet.range v} : Z) by simp)
  have i : InModel (rankIn M α) v := fun j => tr _ c (mem_range.mpr ⟨j,rfl⟩)
  exact ⟨α,a,b,n,φ,v,i,e,fun y s => (q _ (i.cons s)).trans (t y (rankIn_iff.mp s).1)⟩

theorem generated (m : ModelsZF M) (h : RankOD M x) : Generated M x := by
  obtain ⟨_,a,b,_,φ,v,i,e,t⟩ := h
  exact OrdinalDefinition.read m (OrdinalDefinition.rank m a) v i e b φ t

theorem rank_iff (m : ModelsZF M) : RankOD M x ↔ OD M x :=
  ⟨fun h => OrdinalDefinition.sound m (generated m h),rank_definition m⟩

theorem gen_iff (m : ModelsZF M) : Generated M x ↔ OD M x :=
  ⟨OrdinalDefinition.sound m,fun h => generated m (rank_definition m h)⟩

def Psi (M : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → 0 < α →
  ∀ A, IsPayoff M α.toZFSet A → RankOD M A → Weak.Determined M α.toZFSet A

def Instance (M w X A : Z) := Listing.OrdinalTest X ∧ (∃ x ∈ X, x = x) ∧
  (∀ f ∈ A, IsFunc w X f) ∧ Generated M A

def Solution (M w o X A : Z) :=
  ForceWin .first M w o X A ∨ ForceWin .second M w o X A

theorem instance_code (w x a : ι) :
    Expressible (fun M v => Instance M (v w) (v x) (v a)) := by
  unfold Instance
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply generated_code

theorem solution_code (w o x a : ι) :
    Expressible (fun M v => Solution M (v w) (v o) (v x) (v a)) :=
  (force_code .first _ _ _ _).disj (force_code .second _ _ _ _)

theorem solution_iff (m : ModelsZF M) (k : X ∈ M) :
    Solution M omegaZ (natZ 0) X A ↔ Weak.Determined M X A :=
  or_congr (force_iff m k) (force_iff m k)

theorem instance_iff (m : ModelsZF M) (a : A ∈ M) :
    Instance M omegaZ X A ↔ X.IsOrdinal ∧ X.Nonempty ∧ IsPayoff M X A ∧ RankOD M A := by
  rw [Instance,Listing.ordinal_iff,gen_iff m,rank_iff m]
  refine and_congr_right fun _ => and_congr ?_ (and_congr_left fun _ => ?_)
  · exact ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,rfl⟩⟩
  exact ⟨fun p => ⟨a,fun _ h => isFunc_iff_play.mp (p _ h)⟩,fun p _ h => isFunc_iff_play.mpr (p.2 _ h)⟩

end
end CanonicalContinuum.Referee
