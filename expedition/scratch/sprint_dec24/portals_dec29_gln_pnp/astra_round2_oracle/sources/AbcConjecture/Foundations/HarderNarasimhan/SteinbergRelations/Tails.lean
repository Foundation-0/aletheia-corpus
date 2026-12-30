module

public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.RootGroup

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open PP
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

private theorem length_finsetSup_le_card_mul {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, FiniteLengthSystem.lg (A j) ≤ c) : FiniteLengthSystem.lg (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FiniteLengthSystem.length_bot₂]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [FiniteLengthSystem.length_sup_le₃ (A j) (s.sup A), h j]

namespace PreSL2Structure
variable (S : PreSL2Structure M) (N : ℕ)

def tail : M.Sub Unit := ⨆ i, ((S.toIntGrading.ge N).mapEnd (S.u 1)).mapEnd (S.π i)

theorem tail_eq_U : S.tail N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, im (S.U m * S.π l) := S.rootGroup_one.iSup_components _

theorem tail_eq_V : S.tail N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, im (S.V m * S.π l) := by
  rw [tail, S.join]
  exact S.rootGroup_neg_one.iSup_components _

theorem stable_tail [Infinite K] : S.Stable (S.tail N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [tail_eq_U]
    exact (S.rootGroup_one.stab_span _).1 i
  · rw [tail_eq_U]
    exact (S.rootGroup_one.stab_span _).2 l
  · rw [tail_eq_V]
    exact (S.rootGroup_neg_one.stab_span _).2 l

theorem ge_le_tail : S.toIntGrading.ge N ≤ S.tail N := by
  rw [tail_eq_U]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem lt_le_tail : S.toIntGrading.lt (-N) ≤ S.tail N := by
  rw [tail_eq_V]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.V_zero, one_mul])

theorem length_lt_neg_eq_length_ge (i : ℤ) : FiniteLengthSystem.lg (S.toIntGrading.lt (-i)) = FiniteLengthSystem.lg (S.toIntGrading.ge i) := by
  rw [← length_mapEnd_unit (S.rootGroup_neg_one.unit 1), ← length_mapEnd_unit (S.rootGroup_one.unit 1) (S.toIntGrading.ge i)]
  exact congrArg FiniteLengthSystem.lg (S.join i).symm

theorem length_tail_le : FiniteLengthSystem.lg (S.tail N) ≤ (2 * N + 2) * FiniteLengthSystem.lg (S.toIntGrading.ge N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toIntGrading.ge N).mapEnd (S.u 1)).mapEnd (S.π i)
  have le : S.tail N ≤ S.toIntGrading.ge N ⊔ S.toIntGrading.lt (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ im (S.π i) := Sub.mapEnd_mono _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toIntGrading.im_le_cell (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toIntGrading.im_le_cell (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := length_finsetSup_le_card_mul (Finset.Ico (-N : ℤ) N) P fun i =>
    (FiniteLengthSystem.length_mapEnd_le _ _).trans (FiniteLengthSystem.length_mapEnd_le _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [FiniteLengthSystem.length_mono₂ le, FiniteLengthSystem.length_sup_le₃ (S.toIntGrading.ge N ⊔ S.toIntGrading.lt (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    FiniteLengthSystem.length_sup_le₃ (S.toIntGrading.ge N) (S.toIntGrading.lt (-N)), S.length_lt_neg_eq_length_ge N]

theorem exists_length_tail_le {ε : ℝ} (hε : 0 < ε) : ∃ N, FiniteLengthSystem.lg (S.tail N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toIntGrading.tendsto_ge.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := FiniteLengthSystem.length_nonneg₃ (S.toIntGrading.ge N)
  exact ⟨N, by nlinarith [S.length_tail_le N]⟩
end PreSL2Structure
end AbcFoundations.JetTheory
