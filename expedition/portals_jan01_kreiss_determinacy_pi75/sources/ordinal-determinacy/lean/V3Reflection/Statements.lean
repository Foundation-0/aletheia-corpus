import V3Reflection.General
import V3Reflection.Capture
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x


open CanonicalContinuum.Arithmetic

/-- Partial ordinal-definable assignments are allowed. Equal sets of reals
    must force the same output wherever both are defined. -/
def RowAssignment (M F : Z) :=
  OD M F ∧ (∀ x ∈ reals M, ∀ A, pair x A ∈ F → A ⊆ rows M x) ∧
    ∀ x ∈ reals M, ∀ y ∈ reals M, rows M x = rows M y →
      ∀ A B, pair x A ∈ F → pair y B ∈ F → A = B

theorem assigned (m : ModelsZF M) (h : RowAssignment M F)
    (i : x ∈ reals M) (p : pair x A ∈ F) : A ∈ family M (rows M x) := by
  have a := snd_in m.trans (m.trans _ h.1.1 p)
  have b := (word.mp i).1
  have r := Parameters.sub (rows_mem m b)
  let P := fun (M : Z) (v : Option (Fin 3) → Z) => ∃ y ∈ M,
    HasRows M (v (some 0)) y (v (some 1)) ∧ pair y (v none) ∈ v (some 2)
  have c : Expressible P := by
    unfold P
    apply Expressible.bound
    apply Expressible.conj _ (by firstOrder)
    apply hasRows_code
  refine family_iff.mpr ⟨h.2.1 _ i _ p,
    Def.by_unique m a c ![W₀,rows M x,F] ?_ ?_⟩
  · intro j;fin_cases j;exact omega_def m;exact own r;exact plain h.1
  intro D _
  change (∃ y ∈ M, HasRows M W₀ y (rows M x) ∧ pair y D ∈ F) ↔ D = A
  constructor
  · rintro ⟨y,j,q,k⟩
    obtain ⟨l,e⟩ := (hasRows m j r).mp q
    exact h.2.2 _ l _ i e.symm _ _ k p
  rintro rfl
  exact ⟨_,b,(hasRows m b r).mpr ⟨i,rfl⟩,p⟩

theorem assigned_in_model (m : ModelsZF M) (h : RowAssignment M F)
    (i : x ∈ reals M) (p : pair x A ∈ F) : A ∈ T₀ :=
  family_sub m (word.mp i).1 (rows_mem m (word.mp i).1) (assigned m h i p)

/-- The cone is independent of the payoff and even of the assignment. -/
theorem first_reflection (m : ModelsZFC M) (d : DeterminedOD M W₀) :
    ∃ t ∈ reals M, ∀ x ∈ reals M, Computes x t →
      (∀ A, A ⊆ rows M x → Def M (Params {rows M x}) A →
          IsPayoff (Fixed M x) W₀ A ∧ WinnerIn (Fixed M x) W₀ A) ∧
      (∀ F, RowAssignment M F → ∀ A, pair x A ∈ F →
          IsPayoff (Fixed M x) W₀ A ∧ WinnerIn (Fixed M x) W₀ A) ∧
      ModelsZFC (Fixed M x) ∧
      (∃ α β : UniversalDet.Ord, Next (Fixed M x) Ω₀ α ∧ Next (Fixed M x) α β ∧
        EqualSize (Fixed M x) α.toZFSet (space (Fixed M x) W₀) ∧
        EqualSize (Fixed M x) β.toZFSet (space (Fixed M x) α.toZFSet)) ∧
      (∀ A, IsPayoff (Fixed M x) W₀ A → OD (Fixed M x) A → WinnerIn (Fixed M x) W₀ A) := by
  obtain ⟨t,u,h⟩ := integer_cone m.1 d
  refine ⟨_,u,?_⟩
  intro x i c
  obtain ⟨a,g⟩ := h x i c
  exact ⟨fun _ s p => a _ (family_iff.mpr ⟨s,p⟩),
    fun _ l _ p => a _ (assigned m.1 l i p),g⟩

def DefinableReals (M z : Z) := (reals M).sep fun y => Def M (Params {z}) y

theorem definable_reals_eq (m : ModelsZF M) (i : z ∈ M) :
    DefinableReals M z = rows M z := by
  ext y
  rw [DefinableReals,mem_sep]
  constructor
  · exact fun h => (rows_iff m i h.1).mpr h.2
  intro h
  obtain ⟨k,f⟩ := word.mp h
  exact ⟨word.mpr ⟨Parameters.sub k,f⟩,Parameters.definable m k⟩

theorem omega1_le (n : Next T₀ Ω₀ α) (n' : Next M Ω₀ β) : α ≤ β := by
  by_contra! lt
  obtain ⟨F,f,g,h⟩ := n.small _ lt
  exact n'.large ⟨_,Parameters.sub f,g,h⟩

theorem ordinal_games (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (a : z ∈ sequences M ν.toZFSet) :
    (∃ y ∈ sequences M ν.toZFSet,
      (∀ (n : ℕ) t, pair (natZ (2*n)) t ∈ y ↔ pair (natZ n) t ∈ z) ∧
      Fixed M z ⊆ Fixed M y ∧ Good (Fixed M y)) ∧
      ∀ α, Next M Ω₀ α → Lists M α.toZFSet (DefinableReals M z) := by
  obtain ⟨_,_,_,_,_,_,_,_,y,b,q,_,_,_,s,_,p⟩ := enhance m k o g a
  rw [definable_reals_eq m.1 (word.mp a).1]
  exact ⟨⟨_,b,q,s,p⟩,fun _ n => ambient_bound m k o g a n⟩

end
end V3Reflection
