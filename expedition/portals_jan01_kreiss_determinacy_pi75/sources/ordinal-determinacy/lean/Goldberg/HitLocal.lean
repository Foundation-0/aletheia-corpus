import Goldberg.TupleLocal

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}


def localHit (U w o p X z A : Z) :=
  X ∈ A ∧ z ∈ A ∧ ∃ t ∈ U, listsAs U t ![X,z] ∧
    ∃ i ∈ w, Join.Numeral 2 i ∧ ∃ B ∈ U, documents U w o A p i B ∧ t ∈ B

theorem localHit_code (w o p x z a : α) :
    Expressible (fun U v => localHit U (v w) (v o) (v p) (v x) (v z) (v a)) := by
  unfold localHit
  iterate 2 apply Expressible.conj (Expressible.member _ _)
  apply Expressible.bound
  apply Expressible.conj
  · have e (v : Option α → Z) : ![v (some x),v (some z)] = v ∘ ![some x,some z] := by
      funext i; fin_cases i <;> rfl
    have c := listsAs_code (none : Option α) ![some x,some z]
    obtain ⟨ψ,h⟩ := c
    refine ⟨ψ,fun U t F v b => (h _ t F v b).trans ?_⟩
    exact iff_of_eq (congrArg (listsAs U (v none)) (e v).symm)
  apply Expressible.bounded
  apply Expressible.conj (Join.numeral_code _ _)
  apply Expressible.bound
  exact (documents_code _ _ _ _ _ _).conj (Expressible.member _ _)

theorem Window.localHit_iff (d : Window D U) (a : A ∈ U) :
    localHit U omegaZ ∅ p X z A ↔ hit D U p X z A := by
  unfold localHit hit accepts
  apply and_congr_right
  intro x
  apply and_congr_right
  intro y
  have h : InModel U ![X,z] := by
    intro i; fin_cases i; exact d.trans _ a x; exact d.trans _ a y
  simp only [Join.numeral_iff,d.documents_iff]
  constructor
  · rintro ⟨t,b,l,_,_,rfl,r⟩
    rwa [← (d.lists_iff b h).mp l]
  exact fun r => ⟨_,d.listed h,(d.lists_iff (d.listed h) h).mpr rfl,_,natZ_in_omega _,rfl,r⟩

def recognized (U w o p M X z T I H : Z) :=
  ChartShape U M X I H ∧ ChartRecipe U w o X I H ∧ RootedIn U M I H ∧
  z ∈ X ∧ Succ T I ∧ (∃ A ∈ U, pair T A ∈ H ∧ localHit U w o p X z A) ∧
    ∀ i ∈ T, ∀ A ∈ U, pair i A ∈ H → ¬localHit U w o p X z A

theorem recognized_code (w o p m x z t i h : α) :
    Expressible (fun U v =>
      recognized U (v w) (v o) (v p) (v m) (v x) (v z) (v t) (v i) (v h)) := by
  unfold recognized
  apply Expressible.conj (shape_code _ _ _ _)
  apply Expressible.conj (recipe_code _ _ _ _ _)
  apply Expressible.conj (rooted_code _ _ _)
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj
  · unfold Succ; firstOrder
  apply Expressible.conj
  · apply Expressible.bound
    exact (Expressible.link _ _ _).conj (localHit_code _ _ _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.univ
  exact (Expressible.link _ _ _).impl (localHit_code _ _ _ _ _ _).neg

theorem Window.recognized_iff (d : Window D U) (a : M ∈ U) :
    recognized U omegaZ ∅ (natZ (serial φ Fin.val 2)) M X z T I H ↔ Origin φ M X z T I H := by
  rw [← check_origin_iff d.domain a]
  unfold recognized CheckOrigin FirstCheck
  have eq : ∀ A ∈ U, localHit U omegaZ ∅ (natZ (serial φ Fin.val 2)) X z A ↔ entryAt φ X z A :=
    fun _ b => (d.localHit_iff b).trans (d.hit_iff d.model b)
  simp only [and_congr_right_iff]
  intros
  constructor
  · rintro ⟨⟨A,h,c,v⟩,u⟩
    exact ⟨⟨_,h,c,(eq _ h).mp v⟩,fun i r _ k y l => u i r _ k y ((eq _ k).mpr l)⟩
  rintro ⟨⟨A,h,c,v⟩,u⟩
  exact ⟨⟨_,h,c,(eq _ h).mpr v⟩,fun i r _ k y l => u i r _ k y ((eq _ k).mp l)⟩


end
end VerificationMaster.Goldberg
