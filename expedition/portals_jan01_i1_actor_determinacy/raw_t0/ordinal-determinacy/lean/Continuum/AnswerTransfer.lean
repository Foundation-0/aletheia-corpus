import Continuum.AnswersAt

/- Bound the actual decision table in a countable ground via a higher elementary map. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

def Test (φ : Recurrence.Rule) (K I : Z) :=
  ∃ A ∈ K, ∃ R ∈ K, At φ K I A R ∧ ∃ Y ∈ K, Hierarchy.Value K I Y ∧
    ∀ X ∈ Y, ∀ F ∈ K, Answers F X I A R → Bounded F X I A

theorem test_code (c : Recurrence.Code φ) (i : ι) :
    Expressible (fun W v => Test φ W (v i)) := by
  unfold Test
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply at_code c
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl
  · unfold Answers OrderTest.Common
    repeat' first
      | apply Limit.pair_link
      | apply Expressible.link
      | apply Expressible.boundedAll
      | apply Expressible.bounded
      | apply Expressible.conj
      | apply Expressible.impl
      | apply Expressible.eq
  unfold Bounded
  repeat' first
    | apply Limit.pair_link
    | apply Expressible.member
    | apply Expressible.boundedAll
    | apply Expressible.bounded
    | apply Expressible.impl

theorem test_iff (w : Family.Process φ K σ) (h : Δ ∈ K) : Test φ K Δ ↔ Safe K σ δ := by
  constructor
  · rintro ⟨A,_,R,_,t,Y,y,v,a⟩
    obtain ⟨rfl,rfl⟩ := (at_iff w h).mp t
    rwa [(Hierarchy.value_iff w.model h y).mp v] at a
  intro a
  exact ⟨_,(w.fields h).1,_,(w.fields h).2.1,(at_iff w h).mpr ⟨rfl,rfl⟩,
    _,w.model.rank_mem h,(Hierarchy.built w.model h).2,a⟩

theorem safe (w : Family.System φ K σ) (v : InnerWorld W K)
    (t : Adequate W K δ) : Safe K σ δ := by
  obtain ⟨f,z⟩ := test_code w.code (0 : Fin 1)
  have h := v.ords _ t.1.1.1
  apply (test_iff w.toProcess h).mp
  apply (z K v.model.trans (fun _ => False) (fun _ => Δ) (fun _ => h)).mp
  apply t.2
  intro i l
  have k := (points v.model).mp l.1
  exact (z K v.model.trans (fun _ => False) (fun _ => i.toZFSet) (fun _ => k)).mpr
    ((test_iff w.toProcess k).mpr (safe_at w v l))

theorem regular (w : Family.System φ K σ) (v : InnerWorld W K)
    (cnt : (K : Set Z).Countable) (t : Adequate W K δ)
    (g : Generic K (σ δ).P (σ δ).R G) : Regular K (extension K G) δ := by
  intro X hx f hf u
  have k := v.ords _ t.1.1.1
  have p : Base K (σ δ).P (σ δ).R := ⟨v.model,(w.basic _ k).base⟩
  obtain ⟨F,h,a,b⟩ := decisions p cnt g (rankIn_iff.mp hx).1 k hf u
  obtain ⟨x,y,z⟩ := safe w v t _ hx F h a
  obtain ⟨i,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp y
  refine ⟨i,l,?_⟩
  intro q e j m s
  have n := Ordinal.toZFSet_mem_toZFSet_iff.mpr m
  obtain ⟨p,r,o⟩ := b q e _ n s
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp (z _ e _ n p r o)

end
end CanonicalContinuum.Reuse
