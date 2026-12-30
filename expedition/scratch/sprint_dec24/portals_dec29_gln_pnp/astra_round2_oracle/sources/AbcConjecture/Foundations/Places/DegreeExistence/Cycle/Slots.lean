module

public import AbcConjecture.Foundations.Places.DegreeExistence.Cycle.Copies

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
namespace DegreeCycle
variable {A : Arith} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem closable_directSum {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.Closable S α s) (hT : A.Closable T α s') :
    A.Closable (subDirectSum S T) α (s + s') := by
  have h1 : flat (subDirectSum S T) = T := sub_ext fun x => by
    rw [mem_flat, mem_subDirectSum]
    exact and_iff_right S.1.zero_mem
  have h2 : sharp (subDirectSum S T) = S := sub_ext fun x => by
    simp only [mem_sharp, mem_subDirectSum]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (Closable.nest (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def slotState (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  perm (Equiv.sumSumSumComm ι κ μ ν) (subDirectSum X (subDirectSum Y Z))

theorem mem_slotState (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (slotState X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [slotState, mem_perm, mem_subDirectSum, mem_subDirectSum]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem flat_slotState (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (slotState X Y Z) = subDirectSum (flat X) Z :=
  sub_ext fun x => by
    rw [mem_flat, mem_slotState, mem_subDirectSum, mem_flat]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem sharp_slotState (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    sharp (slotState X Y Z) = subDirectSum (sharp X) Y :=
  sub_ext fun x => by
    simp only [mem_sharp, mem_slotState, mem_subDirectSum]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem le_eTotalTorsion_slotState (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.eTotalTorsion (fstProjMatrix ι κ) X ≤ A.eTotalTorsion (fstProjMatrix _ _) (slotState X Y Z) := by
  rw [slotState, eTotalTorsion_perm _ (.refl _) (t := Matrix.fromBlocks (fstProjMatrix ι κ) 0 0 (fstProjMatrix μ ν)), tauE_fromBlocks_directSum]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [fstProjMatrix, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [fstProjMatrix, Equiv.sumSumSumComm, hi]
    all_goals simp [fstProjMatrix]

theorem closable_slot {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.Word X) (hY : A.Word Y)
    (hZ : A.Word Z) (hopen : A.Closable (subDirectSum (flat X) Z) α s') (hwait : A.Closable (subDirectSum (sharp X) Y) α s) :
    A.Closable (subDirectSum X (subDirectSum Y Z)) α (s + s' + A.tau (fstProjMatrix ι κ) X) := by
  rw [← flat_slotState X Y Z] at hopen
  rw [← sharp_slotState X Y Z] at hwait
  have hw : A.Word (slotState X Y Z) := word_map _ (word_osum_of_word hX (word_osum_of_word hY hZ))
  refine (Iso.symm ⟨_, rfl⟩).closable ((hopen.nest hwait).mono ?_)
  rw [tau_eq (eTotalTorsion_ne_top _ hX)]
  gcongr
  · exact eTotalTorsion_ne_top _ hw
  · exact le_eTotalTorsion_slotState X Y Z

theorem closable_slots_below {X : A.M.Sub (ι ⊕ κ)} (hX : A.Word X) (hmid : A.Closable (subDirectSum (flat X) (sharp X)) α s)
    (q : ℕ) :
    A.Closable (subDirectSum (sharp X) (copies q X)) α (α * FiniteLengthSystem.lg (sharp X) + q * (s + A.tau (fstProjMatrix ι κ) X)) := by
  induction q with
  | zero => simpa using (iso_directSum_empty _ (copies 0 X)).symm.closable (Closable.closable_mul_length (sharp X) α)
  | succ q ih =>
    have h := closable_slot hX (word_copies q hX) (word_map _ hX) hmid ih
    have e : Iso (subDirectSum X (subDirectSum (copies q X) (sharp X))) (subDirectSum (sharp X) (copies (q + 1) X)) :=
      (iso_directSum_assoc _ _ _).symm.trans (((iso_copies_succ q X).iso_directSum (.refl _)).trans (iso_directSum_comm _ _))
    refine (e.closable h).mono (le_of_eq ?_)
    push_cast
    ring

theorem closable_slots {X : A.M.Sub (ι ⊕ κ)} (hX : A.Word X) (hmid : A.Closable (subDirectSum (flat X) (sharp X)) α s)
    (q : ℕ) : A.Closable (copies (q + 1) X) α (α * FiniteLengthSystem.lg X + q * s + (q + 1) * A.tau (fstProjMatrix ι κ) X) := by
  have h := closable_slot hX (word_copies q hX) (word_bot (ι := Empty))
    ((iso_directSum_empty _ _).symm.closable (Closable.closable_mul_length (flat X) α)) (closable_slots_below hX hmid q)
  have e : Iso (subDirectSum X (subDirectSum (copies q X) (⊥ : A.M.Sub Empty))) (copies (q + 1) X) :=
    ((Iso.refl X).iso_directSum (iso_directSum_empty _ _)).trans (iso_copies_succ q X)
  refine (e.closable h).mono (le_of_eq ?_)
  rw [← length_flat_add_length_sharp X]
  ring

theorem closable_middle {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.steps) (hc : Iso (subDirectSum (subDirectSum I K) (HarderNarasimhan.directSumSub U)) (subDirectSum S T))
    (hl : FiniteLengthSystem.lg K + FiniteLengthSystem.lg I = FiniteLengthSystem.lg S) (n : ℕ) (h : A.Closable (copies n S) α s) :
    A.Closable (subDirectSum (copies n K) (copies n I)) α (s - n * ∑ j, Real.binEntropy (FiniteLengthSystem.lg (U j))) := by
  have hT : FiniteLengthSystem.lg T = ∑ j, FiniteLengthSystem.lg (U j) := by
    have := hc.lg_eq
    simp only [FiniteLengthSystem.length_oplus, length_tensorDirectSum] at this
    linarith
  have e : Iso (subDirectSum (copies n S) (copies n T))
      (subDirectSum (subDirectSum (copies n K) (copies n I)) (HarderNarasimhan.directSumSub fun p : μ × Fin n => U p.1)) := by
    rw [← copies_familyDirectSum]
    exact (iso_copies_directSum n S T).symm.trans <| (hc.symm.copies n).trans <|
      (iso_copies_directSum n (subDirectSum I K) (HarderNarasimhan.directSumSub U)).trans <|
        ((iso_copies_directSum n I K).trans (iso_directSum_comm _ _)).iso_directSum (.refl _)
  have h' := Closable.fresh (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.closable (closable_directSum h (Closable.closable_mul_length (copies n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [freshCostRowWeight, length_copies₂, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end DegreeCycle
end Arith
end AbcFoundations
