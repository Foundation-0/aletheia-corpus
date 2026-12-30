module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum

@[expose] public section

namespace AbcFoundations.HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem map_directSum_le_of_triangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (directSumSub U).map T ≤ directSumSub U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub U _).2 fun i => ?_
  have e : (fun _ : Unit => act M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [act]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_directSumSub U x).1 hx j))

theorem comap_directSum_of_triangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (directSumSub U).comap T = directSumSub U := by
  refine le_antisymm (fun x hx => (mem_directSumSub U x).2 fun i => ?_) fun x hx => map_directSum_le_of_triangular hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => act M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [act, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((mem_directSumSub U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end AbcFoundations.HarderNarasimhan
