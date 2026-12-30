module

public import AbcConjecture.Foundations.Tiling.UniformTypes
import AbcConjecture.Foundations.Places.VariableEntropy.Basic
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support
import AbcConjecture.Foundations.Tiling.EvenCover.Translates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {I I' J : Finset Bit} {j : ℕ}

def Words.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : Words J j) : Words I j × Words I' j := (ω.res h, ω.res h')

theorem Words.split_injective (h : I ⊆ J) (h' : I' ⊆ J) (hJ : J ⊆ I ∪ I') :
    Function.Injective (Words.split h h' : Words J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (hJ n.2) with hn | hn
  · exact congrArg (fun η : Words I j × Words I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : Words I j × Words I' j => η.2.1 i ⟨n, hn⟩) e

private theorem Words.label_eq_iff {Y : Var Bit} {ω ω' : Words I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extend I (ω.1 i)) (extend I (ω'.1 i)) := by
  simp only [funext_iff, Words.lab, cls, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem Words.label_inf_eq_iff (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : Var Bit} (hY : Y.IsVariableOn I) (hY' : Y'.IsVariableOn I') (ω ω' : Words J j) :
    ω.lab (Y ⊓ Y') = ω'.lab (Y ⊓ Y') ↔
      (ω.res h).lab Y = (ω'.res h).lab Y ∧ (ω.res h').lab Y' = (ω'.res h').lab Y' := by
  rw [← Words.label_eq_iff_label_res_eq h hY, ← Words.label_eq_iff_label_res_eq h' hY']
  simp only [Words.label_eq_iff]
  exact forall_and

private theorem card_label_inf_le (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : Var Bit} (hY : Y.IsVariableOn I) (hY' : Y'.IsVariableOn I') :
    #(univ.image (Words.lab (Y ⊓ Y') : Words J j → Labels J j)) ≤
      #(univ.image (Words.lab Y : Words I j → Labels I j)) *
        #(univ.image (Words.lab Y' : Words I' j → Labels I' j)) := by
  let pair (ω : Words J j) := ((ω.res h).lab Y, (ω.res h').lab Y')
  have hfac : Function.FactorsThrough (Words.lab (Y ⊓ Y')) pair := fun ω ω' e =>
    (Words.label_inf_eq_iff h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (Words.lab (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem card_label_pos (hj : #I ≤ j) (Y : Var Bit) :
    (0 : ℝ) < #(univ.image (Words.lab Y : Words I j → Labels I j)) :=
  have := Words.nonempty hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem logLabelCount_inf (I I' : Finset Bit) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : Var Bit, Y.IsVariableOn I → Y'.IsVariableOn I' →
      logLabelCount (Y ⊓ Y') (I ∪ I') j ≤ logLabelCount Y I j + logLabelCount Y' I' j ∧
      logLabelCount Y I j + logLabelCount Y' I' j ≤ logLabelCount (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := logLabelCount_approx I
  obtain ⟨C', hC'⟩ := logLabelCount_approx I'
  obtain ⟨C'', hC''⟩ := logLabelCount_approx (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [logLabelCount, logLabelCount, logLabelCount, ← Real.log_mul (card_label_pos hI Y).ne' (card_label_pos hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (card_label_pos hj _)
      (Nat.cast_le.2 (card_label_inf_le subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [ent_inf_of_disjoint hd hY hY'] at h₃
    linarith

private theorem logLabelCount_fine : logLabelCount (fine I) I j = Lam I j := by
  have hinj : Function.Injective (Words.lab (fine I) : Words I j → Labels I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [extend] using Supp.fine_iff.1 (Words.label_eq_iff.1 e i) n n.2
  rw [logLabelCount, card_image_of_injective _ hinj, card_univ, Lam]

private theorem logLabelCount_le_Lam (hj : #I ≤ j) (Y : Var Bit) : logLabelCount Y I j ≤ Lam I j :=
  Real.log_le_log (card_label_pos hj Y) (Nat.cast_le.2 card_image_le)

private theorem card_words_pos (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (Words I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (Words.nonempty hj))

private theorem card_words_le : Fintype.card (Words I j) ≤ Fintype.card (Cube I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : Words I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem exists_density (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (Words I j) * Fintype.card (Words I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (Words (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := logLabelCount_inf I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have hJ : #(I ∪ I') ≤ j := by omega
  have hI := card_words_pos ((card_le_card subset_union_left).trans hJ)
  have hI' := card_words_pos ((card_le_card subset_union_right).trans hJ)
  have h := (hC j hJ (fine I) (fine I') le_rfl le_rfl).2
  rw [logLabelCount_fine, logLabelCount_fine] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have hlog : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (card_words_pos hJ)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (card_words_pos hJ).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (logLabelCount_le_Lam hJ _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem even_cover (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (hJ : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (Words J j) ≤
        lo * (Fintype.card (Words I j) * Fintype.card (Words I' j)) ∧
      (hi : ℝ) * (Fintype.card (Words I j) * Fintype.card (Words I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (Words J j) ∧
      ∀ (a : Words I j) (a' : Words I' j),
        #{c | ∃ ω : Words J j, ((g c).1 • ω.res h, (g c).2 • ω.res h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := hJ.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := exists_density hd
  let D := Fintype.card (Cube I) * Fintype.card (Cube I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have hJj : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (Words I j) * Fintype.card (Words I' j) with hN
  have hN0 : 0 < N :=
    mul_pos (card_words_pos ((card_le_card h).trans hJj)) (card_words_pos ((card_le_card h').trans hJj))
  have hND : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul card_words_le card_words_le
  let p : ℝ := Fintype.card (Words (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (card_words_pos hJj) hN0
  have hpN : p * N = Fintype.card (Words (I ∪ I') j) := div_mul_cancel₀ _ hN0.ne'
  have hdens : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div hN0, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := EvenCover.enough hk hN0 hND hdens
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := EvenCover.exists_even_pair (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨Words.split h h', Words.split_injective h h' hJ⟩) (p := p) (by rw [card_map, card_univ, hpN])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← hpN, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN0.le
  · rw [← hpN, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hN0.le
  · convert hg (a, a') using 4
    simp [Words.split]

end AbcFoundations.Tiling
