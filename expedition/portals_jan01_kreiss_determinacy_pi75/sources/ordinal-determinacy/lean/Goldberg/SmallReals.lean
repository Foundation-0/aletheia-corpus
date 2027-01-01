import Goldberg.InternalTruth

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

theorem predecessor (m : ModelsZF D) (n : ℕ) : ⋃₀ (natZ (n+1)) = natZ n := by
  rw [natZ_step]
  have o := (natural_bound m).ord.mem (natZ_in_omega n)
  ext v
  constructor
  · intro t
    obtain ⟨_,e,l⟩ := mem_sUnion.mp t
    rcases mem_insert_iff.mp e with rfl|h
    · exact l
    exact o.mem_trans l h
  exact fun e => mem_sUnion_of_mem e (mem_insert _ _)

theorem real_object (m : ModelsZF D) (a : x ∈ Cantor D) : x ∈ hereditary D := by
  obtain ⟨p,q⟩ := mem_powers.mp a
  have w := m.omega_mem
  have z := natZ_mem m 0
  refine (hereditary_image m).mpr ⟨_,m.adjoin p w,?_,?_,mem_insert _ _⟩
  · intro y i k t
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp i with h|h
    · subst y; exact q t
    exact (natural_bound m).ord.mem_trans t h
  apply image_fn m w (f := fun i => if i = natZ 0 then x else ⋃₀ i) (by model)
  · intro i j
    split
    · exact mem_insert _ _
    apply mem_insert_of_mem
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    cases n with
    | zero => contradiction
    | succ n => rw [predecessor m]; exact natZ_in_omega _
  intro y j
  rcases mem_insert_iff.mp j with rfl|h
  · exact ⟨_,natZ_in_omega 0,ite_eq_left rfl⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  refine ⟨_,natZ_in_omega (n+1),?_⟩
  have u : natZ (n+1) ≠ natZ 0 := fun r => by
    have e := natZ_lt.mpr (Nat.zero_lt_succ n)
    rw [r] at e
    exact mem_irrefl _ e
  rw [ite_eq_right u,predecessor m]

theorem omega_object (m : ModelsZF D) : omegaZ ∈ hereditary D :=
  real_object m (mem_powers.mpr ⟨m.omega_mem,fun _ j => j⟩)

theorem read_naturals (m : ModelsZF D) (dc : DC D)
    (v : Accessible D (hereditary D) F) :
    ∃ W ∈ D, IsFunc omegaZ (Cantor D) W ∧ ∀ n ∈ omegaZ, ev F (ev W n) = n := by
  have f := v.covers.1
  exact choices m dc (cantor_mem m) (E := fun i x => ev F x = i) (by model) fun _ j =>
    im_iff.mp (v.covers.2.2 (objects_trans m m.omega_mem _ (omega_object m) j))

theorem NaturalAt.lookup (m : ModelsZF D) (w : W ∈ D) (v : IsFunc omegaZ (Cantor D) W)
    (u : NaturalAt D A₀ f) :
    ContinuousAt D A₀ (fun x => ev W (f x)) := by
  refine ⟨?_,fun _ j h => value v (u.2.1 _ j h),?_⟩
  · have b := u.1
    repeat' first | apply b.use | modelStep
  intro x s j h p t i _
  obtain ⟨n,l⟩ := u.2.2 j h p t
  exact ⟨n,fun k e => by simp only [l k e]⟩

end
end VerificationMaster.Goldberg
