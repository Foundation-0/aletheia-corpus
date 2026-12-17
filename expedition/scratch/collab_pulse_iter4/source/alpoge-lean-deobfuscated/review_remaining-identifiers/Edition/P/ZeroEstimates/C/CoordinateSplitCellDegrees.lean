/- Reading edition
Defines truncation and cell closure of submodules in a coordinate frame, relates them
through the splitting equivalence, and bounds the degree loss when decomposing into cells.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.R.ReindexedSubmoduleSystemMembership
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

open Polynomial in
def truncateSub {A : ArithmeticModel} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (LocalModels.multMatrix (X ^ q : ℤ[X]) (r - q) r)) G

def cellClosure {A : ArithmeticModel} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  ArithmeticModel.mapIntMatrix (LocalModels.coord2 ℤ (r - i) 0) (truncateSub i G)

variable {A : ArithmeticModel}

def prependZeros (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem arithmetic_action_mult_matrix_X_pow (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (LocalModels.multMatrix (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = prependZeros q x := by
  funext j
  rw [AuxiliaryTheory.arithmeticAction_apply]
  simp only [intMatrixCast, Matrix.map_apply, LocalModels.multMatrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold prependZeros
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem arithmetic_action_coord_zero {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    AuxiliaryTheory.act2 A.M.W (intMatrixCast ℚ (LocalModels.coord2 ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [AuxiliaryTheory.arithmeticAction_apply]
  simp only [intMatrixCast, Matrix.map_apply, LocalModels.coord2]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem mem_tail_iff {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (truncateSub q G).1 ↔ prependZeros q x ∈ G.1 := by
  unfold truncateSub
  rw [SubmoduleModel.Sub.mem_comap2, arithmetic_action_mult_matrix_X_pow]

theorem mem_cell_closure_iff {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (cellClosure i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold cellClosure ArithmeticModel.mapIntMatrix
  rw [SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_tail_iff] at hx
    refine ⟨prependZeros i x, hx, fun j hj => ?_, ?_⟩
    · simp [prependZeros, not_le.mpr hj]
    · rw [arithmetic_action_coord_zero (by omega)]
      simp [prependZeros]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [mem_tail_iff]
      convert hg using 1
      funext j
      unfold prependZeros
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [arithmetic_action_coord_zero (by omega)]
      funext u
      simpa using hc

def finSumFinEquivOfLe (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem split_coordinate_inl {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    finSumFinEquivOfLe a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [finSumFinEquivOfLe]

theorem finSumFinEquivOfLe_inr {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    finSumFinEquivOfLe a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [finSumFinEquivOfLe]

theorem finSumFinEquivOfLe_symm_apply_of_lt {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (finSumFinEquivOfLe a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, split_coordinate_inl]

theorem flat_split_eq_tail {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    ArithmeticModel.flat (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r h).symm G) = truncateSub a G := by
  refine ArithmeticModel.PointFamily.sub_ext fun x => ?_
  rw [ArithmeticModel.PointFamily.mem_flat, ArithmeticModel.PointFamily.mem_reindex, mem_tail_iff]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (finSumFinEquivOfLe a r h).symm) = prependZeros a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (finSumFinEquivOfLe a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [split_coordinate_inl, prependZeros]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [finSumFinEquivOfLe_inr, prependZeros]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem cell_closure_split_left {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    cellClosure i (ArithmeticModel.sharp_inequalities_and_all_degrees (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r h).symm G)) = cellClosure i G := by
  refine ArithmeticModel.PointFamily.sub_ext fun c => ?_
  rw [mem_cell_closure_iff hi, mem_cell_closure_iff (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [ArithmeticModel.PointFamily.mem_fstProjection] at hg
    obtain ⟨z, hz⟩ := hg
    rw [ArithmeticModel.PointFamily.mem_reindex] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, finSumFinEquivOfLe_symm_apply_of_lt h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, finSumFinEquivOfLe_symm_apply_of_lt h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ finSumFinEquivOfLe a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [ArithmeticModel.PointFamily.mem_fstProjection]
      refine ⟨g ∘ finSumFinEquivOfLe a r h ∘ Sum.inr, ?_⟩
      rw [ArithmeticModel.PointFamily.mem_reindex]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (finSumFinEquivOfLe a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, split_coordinate_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, split_coordinate_inl]
      exact hc

theorem cell_closure_tail_eq {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    cellClosure j (truncateSub a G) = cellClosure (a + j) G := by
  refine ArithmeticModel.PointFamily.sub_ext fun c => ?_
  rw [mem_cell_closure_iff hj, mem_cell_closure_iff (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [mem_tail_iff] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold prependZeros
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold prependZeros
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [mem_tail_iff]
      convert hg using 1
      funext t
      unfold prependZeros
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem cell_closure_zero_fin_one (G : A.M.Sub (Fin 1)) : cellClosure 0 G = ArithmeticModel.perm_matrix finOneEquiv G := by
  refine ArithmeticModel.PointFamily.sub_ext fun c => ?_
  rw [mem_cell_closure_iff (by norm_num), ArithmeticModel.PointFamily.mem_reindex]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem tau_nonneg2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.tau2 t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem deg_le_sum_cell_deg_add_err {A : ArithmeticModel} (d : DegreeTheory A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.Generated G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (cellClosure i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [cell_closure_zero_fin_one, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have haLeR : a ≤ r := by omega
    have haLtR : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.Generated (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r haLeR).symm G) := ArithmeticModel.generated_map _ hG
    have hIndexWeightEq : d.deg (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r haLeR).symm G) = d.deg G := d.reindex _ _ hG
    have hCut3 := d.cut _ hG'
    have hProjEq5 := tau_nonneg2 (A := A) (projLeft (Fin a) (Fin (r - a))) (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r haLeR).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' haLeR]
    rw [flat_split_eq_tail, hIndexWeightEq, hcard] at hCut3
    have h1 := ih a haLtR (G := ArithmeticModel.sharp_inequalities_and_all_degrees (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r haLeR).symm G))
      (ArithmeticModel.generated_map (intMatrixCast ℚ (projLeft (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := truncateSub a G) (ArithmeticModel.generated_comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (cellClosure i (ArithmeticModel.sharp_inequalities_and_all_degrees (ArithmeticModel.perm_matrix (finSumFinEquivOfLe a r haLeR).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (cellClosure i G) :=
      Finset.sum_congr rfl fun i hi => by rw [cell_closure_split_left haLeR (Finset.mem_range.1 hi)]
    have hDegreeSumEq : ∑ j ∈ Finset.range (r - a), d.deg (cellClosure j (truncateSub a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (cellClosure (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [cell_closure_tail_eq haLeR (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (cellClosure i G)) a (r - a)
    rw [Nat.add_sub_cancel' haLeR] at hsplit
    rw [hs1] at h1
    rw [hDegreeSumEq] at h2
    rw [hsplit]
    have hClogEq : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have hClogSubLe : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hRCastSplit : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub haLeR]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast hClogSubLe
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have hProductLeU : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [hClogEq]
      push_cast
      rw [hRCastSplit]
      ring
    linarith

theorem deg_le_partial_cells_add_trunc {A : ArithmeticModel} (d : DegreeTheory A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.Generated G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (cellClosure i G) + d.deg (truncateSub q G) := by
  have hG' : A.Generated (ArithmeticModel.perm_matrix (finSumFinEquivOfLe q r hq).symm G) := ArithmeticModel.generated_map _ hG
  have hIndexWeightEq : d.deg (ArithmeticModel.perm_matrix (finSumFinEquivOfLe q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have hCut3 := d.cut _ hG'
  have hProjEq5 := tau_nonneg2 (A := A) (projLeft (Fin q) (Fin (r - q))) (ArithmeticModel.perm_matrix (finSumFinEquivOfLe q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [flat_split_eq_tail, hIndexWeightEq, hcard] at hCut3
  have h1 := deg_le_sum_cell_deg_add_err d (ArithmeticModel.generated_map (intMatrixCast ℚ (projLeft (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (cellClosure i (ArithmeticModel.sharp_inequalities_and_all_degrees (ArithmeticModel.perm_matrix (finSumFinEquivOfLe q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (cellClosure i G) :=
    Finset.sum_congr rfl fun i hi => by rw [cell_closure_split_left hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hClogEq : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have hClogNonneg : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr hClogEq hClogNonneg (Nat.cast_nonneg _)) hL.le
  have hProductLeU : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end ZeroEstimates
