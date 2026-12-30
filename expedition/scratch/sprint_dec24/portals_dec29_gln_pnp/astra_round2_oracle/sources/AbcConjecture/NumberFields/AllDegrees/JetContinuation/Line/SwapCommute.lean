import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets
open AbcFoundations.JetTheory (AA FinitaryGLZModPow eA)

variable {p m : ℕ}

private lemma basis_mem_hyp {k l : ℕ} (hkl : k ≠ l) : (eA k : AA p m) ∈ hyp (1 : FinitaryGLZModPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 hkl, rfl⟩

private lemma coord_eq_zero_of_mem_hyp {l : ℕ} {x : AA p m} (hx : x ∈ hyp (1 : FinitaryGLZModPow p m) l) : x l = 0 := by
  have hle : hyp (1 : FinitaryGLZModPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have hkl : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [AbcFoundations.JetTheory.fr, eA, hkl]
  simpa using hle hx

private lemma swap_apply_single {s : FinitaryGLZModPow p m} {i : ℕ} (hs : IsSwap s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : AA p m) = c • eA k := by simp [eA]
  rw [hk, map_smul, hs k]
  simp [eA]

private lemma swap_apply_of_coord_eq_zero {s : FinitaryGLZModPow p m} {i : ℕ} (hs : IsSwap s i) {x : AA p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [swap_apply_single hs, Equiv.swap_apply_of_ne_of_ne hk0 hki]

private lemma swap_comm_basis {g s : FinitaryGLZModPow p m} {i : ℕ} (hs : IsSwap s i) (hg0 : g.1 (eA 0) = eA 0)
    (hgi : g.1 (eA i) = eA i) (hh0 : mv g (hyp 1 0) = hyp 1 0) (hhi : mv g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (eA k)) = g.1 (s.1 (eA k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hmem0 : g.1 (eA k) ∈ hyp (1 : FinitaryGLZModPow p m) 0 := by
    rw [← hh0]; exact Submodule.mem_map_of_mem (basis_mem_hyp hk0)
  have hmemi : g.1 (eA k) ∈ hyp (1 : FinitaryGLZModPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (basis_mem_hyp hki)
  rw [swap_apply_of_coord_eq_zero hs (coord_eq_zero_of_mem_hyp hmem0) (coord_eq_zero_of_mem_hyp hmemi), hs k,
    Equiv.swap_apply_of_ne_of_ne hk0 hki]

theorem swapCommute : SwapCommute := by
  intro p _ m g s i hs hg0 hgi hh0 hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : AA p m) = c • eA k := by simp [eA]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [swap_comm_basis hs hg0 hgi hh0 hhi k]

end AbcNumberFields.DegreeFree.Continued.Line
