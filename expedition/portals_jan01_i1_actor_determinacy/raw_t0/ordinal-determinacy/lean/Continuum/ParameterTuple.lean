import Continuum.LowGenerics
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

theorem adjoin (m : ModelsZF M) (a : Def M π x) (b : Def M π Y) :
    Def M π (insert x Y) := by
  have e : insert x Y = ({x} : Z) ∪ Y := by
    ext z
    rw [mem_insert_iff,mem_union,mem_singleton]
  rw [e]
  exact (a.singleton m).union b m

theorem number (m : ModelsZF M) (n : ℕ) : Def M (Params T) (natZ n) :=
  parameter (natZ_mem m n) (.inl ((isOrdinal_toZFSet Ω₀).mem (natZ_in_omega n)))

theorem make_args (m : ModelsZF M) (v : Fin n → Z) (a : InModel Y v)
    (c : ∀ i, Def M (Params T) (v i)) :
    ∃ p, Def M (Params T) p ∧ IsFunc (natZ n) Y p ∧ Fits Fin.val v p := by
  induction n with
  | zero =>
    have e : natZ 0 = ∅ := by simp [natZ]
    rw [e]
    exact ⟨_,Def.empty m,⟨fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨p,b,d,g⟩ := ih (v ∘ Fin.castSucc) (fun _ => a _) (fun _ => c _)
    refine ⟨_,adjoin m (Referee.pair_def m (number m n) (c (Fin.last n))) b,
      OrdinalDefinition.extend d (a _),?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (g j)

theorem known_arg {v : Fin n → Z} (d : IsFunc (natZ n) Y p) (a : Fits Fin.val v p)
    (h : z ∈ p) : ∃ i : Fin n, z = pair (natZ i.val) (v i) := by
  obtain ⟨i,l,y,_,rfl⟩ := mem_prod.mp (d.1 h)
  obtain ⟨j,k,rfl⟩ := natZ_cases l
  let w : Fin n := ⟨j,k⟩
  exact ⟨w,congrArg _ (isFunc_unique d h (a w))⟩

def Allowed (T n Y p : Z) :=
  IsFunc n Y p ∧ ∀ i ∈ n, ∀ y ∈ Y, pair i y ∈ p → Listing.OrdinalTest y ∨ y ∈ T

theorem arg_def (m : ModelsZF M) (y : Y ∈ M) (h : Allowed T (natZ n) Y p) :
    Def M (Params T) p := by
  have g : ∀ i : Fin n, ∃ x ∈ Y, pair (natZ i.val) x ∈ p :=
    fun i => (isFunc_iff.mp h.1).2.2 _ (natZ_lt.mpr i.isLt)
  choose v a f using g
  have b (i : Fin n) : Def M (Params T) (v i) := by
    apply parameter (m.trans _ y (a i))
    exact (h.2 _ (natZ_lt.mpr i.isLt) _ (a i) (f i)).imp Listing.ordinal_iff.mp id
  obtain ⟨q,w,d,e⟩ := make_args m v a b
  have l : p = q := by
    ext z
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := known_arg (v := v) h.1 f i
      exact e j
    intro i
    obtain ⟨j,rfl⟩ := known_arg d e i
    exact f j
  rwa [l]

end
end CanonicalContinuum.Parameters
