import Goldberg.LexOrder

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def Samples (D n S : Z) :=
  IsFunc omegaZ (Cantor D) S ∧ ∀ x ∈ Cantor D, ∃ j ∈ omegaZ, Prefix x (ev S j) n

theorem samples (m : ModelsZF D) (n : ℕ) :
    ∃ S ∈ D, Samples D (natZ n) S := by
  have w := m.omega_mem
  have h := m.empty
  induction n with
  | zero =>
    refine ⟨_,graph_mem m w (q := fun _ => ∅) (by model),
      graph_fn (fun _ _ => empty_real m),fun x _ => ⟨_,natZ_in_omega 0,?_⟩⟩
    simp [Prefix,natZ]
  | succ n ih =>
    obtain ⟨F,t,f,a⟩ := ih
    let b := fun i => if Heights.fst D i ∈ omegaZ then Heights.fst D i else natZ 0
    let g := fun i => if Heights.snd D i = natZ 1 then
      ({natZ n} : Z) ∪ (ev F (b i) ∩ natZ n) else ev F (b i) ∩ natZ n
    have z := natZ_mem m 0
    have l := natZ_mem m 1
    have d := natZ_mem m n
    have p := table_mem m
    have u : Fn D g := by
      unfold g b Heights.fst Heights.snd num
      model
    refine ⟨_,graph_mem m w u,graph_fn ?_,?_⟩
    · intro i e
      have v : b i ∈ omegaZ := by unfold b; split <;> first | assumption | exact natZ_in_omega 0
      have e' := (mem_powers.mp (value f v)).2
      refine mem_powers.mpr ⟨u.val (m.trans _ w e),?_⟩
      intro x q
      unfold g at q
      split at q
      · rcases mem_union.mp q with r|r
        · rw [mem_singleton.mp r]; exact natZ_in_omega _
        · exact e' (mem_inter.mp r).1
      exact e' (mem_inter.mp q).1
    intro x e
    obtain ⟨j,r,c⟩ := a x e
    let k := if natZ n ∈ x then natZ 1 else natZ 0
    have s : k ∈ omegaZ := by unfold k; split <;> exact natZ_in_omega _
    have idx := num_mem m r s
    refine ⟨_,idx,?_⟩
    rw [ev_graph idx]
    have e' := Heights.decodes m r s
    have w' : b (num D j k) = j := by simp [b,e'.1,r]
    have v : k = natZ 1 ↔ natZ n ∈ x := by by_cases j : natZ n ∈ x <;> simp [k,j,natZ_inj]
    intro i y
    rw [natZ_step,mem_insert_iff] at y
    unfold g
    rw [w',e'.2]
    rcases y with rfl|y
    · by_cases s' : natZ n ∈ x <;> simp [v,s',mem_irrefl]
    have ne : i ≠ natZ n := fun q => mem_irrefl _ (q ▸ y)
    split <;> simp [ne,y,c _ y]

end
end VerificationMaster.Goldberg
