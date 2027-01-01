import Goldberg.TraceSpace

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

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

variable {p₁ : (Fin 11 → Z) → Prop}

theorem testVector (p : Expressible (fun _ v => p₁ v)) (u v w x y z a b c d e : α) :
    Expressible (fun _ r => p₁ ![r u,r v,r w,r x,r y,r z,r a,r b,r c,r d,r e]) := by
  let f : Fin 11 → α := ![u,v,w,x,y,z,a,b,c,d,e]
  obtain ⟨ψ,t⟩ := p
  refine ⟨rename f ψ,fun M tr P r b' => ?_⟩
  rw [sat_rename]
  have h : InModel M (r ∘ f) := fun i => b' _
  apply (t _ tr _ _ h).trans
  apply iff_of_eq
  apply congrArg p₁
  funext i
  fin_cases i <;> rfl

def checkTest (p : (Fin 11 → Z) → Prop) (U w o X i _z : Z) :=
  ∃ E ∈ U, ∃ S ∈ U, ∃ T ∈ U, hasData U w o X i E S T ∧
  ∃ J ∈ U, Listing.OrdinalTest J ∧ ∃ R ∈ U, ∃ Y ∈ U, ∃ A ∈ U, ∃ H ∈ U,
    p ![i,X,E,w,S,T,J,R,Y,A,H]

theorem checkTest_code (p : Expressible (fun _ v => p₁ v)) : parameterCode (checkTest p₁) := by
  intro α w o x i z
  unfold checkTest
  iterate 3 apply Expressible.bound
  apply Expressible.conj (hasData_code _ _ _ _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest
    firstOrder
  iterate 4 apply Expressible.bound
  exact testVector p _ _ _ _ _ _ _ _ _ _ _

theorem first_reflect (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    CutRanks.Reflect D (firstSup D K) := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  rintro i a n p e ⟨J,j,o,r⟩
  obtain ⟨_,h⟩ := first_ranked w lr ad t _ a n
  have k := m.trans _ (firstSup_old m t.1) a
  have f := (firstSup_ord m dc ad t).mem a
  have q : checkTest p D omegaZ ∅ (Cantor D) i ∅ :=
    ⟨_,m.power _ k,_,sequences_in m (cantor_mem m),_,countable_in m (m.power _ k),
      hasData_zf m dc ad k f h.1,_,j,Listing.ordinal_iff.mpr o,r⟩
  obtain ⟨U,d,_,_,v,_,s,_,_,b,_,z,g,_,c,_,y,_,u,_,l,p'⟩ :=
    parameter_reflection w lr ad t (checkTest_code e) a (empty_real m) q
  obtain ⟨rfl,rfl,rfl⟩ := d.data dc ad f v s b
  exact ⟨_,d.bound _ z (Listing.ordinal_iff.mp g),_,d.old c,_,d.old y,_,d.old u,_,d.old l,p'⟩

theorem first_small (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    Exclusion.SmallOrders D (firstSup D K) := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  exact CutRanks.reflected m dc (firstSup_old m t.1) (firstSup_ord m dc ad t)
    (first_initial w lr ad t) (first_total w lr ad t)
    (fun _ a _ => (first_segment w lr ad t).1 _ a) (first_reflect w lr ad t)

theorem first_thin (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    CutRanks.Thin D (firstSup D K) := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  exact (CutRanks.small_iff m dc (firstSup_old m t.1) (firstSup_ord m dc ad t)
    (first_initial w lr ad t) (first_total w lr ad t)).mp (first_small w lr ad t)

end
end VerificationMaster.Goldberg
