import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma
import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.OneIndex
import AbcConjecture.Foundations.Places.Real.Limits.SlimSequences
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

theorem sum_Ioc_int_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem sum_Ioc_int_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem rest_step_int {A : Arith} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Heights.FiltrationInterval.rest_step]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem integral_step_eq_rest_add_window {A : Arith} {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have hyM : HarderNarasimhan.IsIntegerLabel y (R + L + a.natAbs) := hy.of_le (by omega)
  have hrM : HarderNarasimhan.IsIntegerLabel (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Heights.FiltrationInterval.intLab_rest a L hy).of_le (by omega)
  have hyI := hyM.integral_step χ h₀ h₁
  have hrI : ∫ c, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_step χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hrI
  have hR0 : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high hRM
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.within.high _ hj', h₀]
    have hyS := sum_Ioc_int_split (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hyS2 := sum_Ioc_int_split (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hyS3 := sum_Ioc_int_split (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := sum_Ioc_int_split (fun i => χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := sum_Ioc_int_shift (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [rest_step_int, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [rest_step_int, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a]) (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hrI).symm

theorem rest_const {A : Arith} (a c : ℝ) (k : ℝ≥0) :
    Heights.FiltrationInterval.rest a k (Fil.const c : A.M.F) = Fil.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [Heights.FiltrationInterval.rest_step, Fil.const_step, Fil.const_step, Fil.const_step]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem rest_window : T5 := by
  intro A d q n y R L a hn hfin hlab hL
  have zfin : A.Fin' (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) := hfin.of_steps Heights.FiltrationInterval.onChain_rest
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have degSplit := integral_step_eq_rest_add_window hlab a L (fun S => d.deg S) d.deg_bot d.deg_top
  have bSplit := integral_step_eq_rest_add_window hlab a L (fun S => A.bAt q S n) (bAt_bot q n) (bAt_top q hn)
  have window_nonpos : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨zfin, Heights.FiltrationInterval.intLab_rest a L hlab, ?_, ?_, ?_, ?_⟩
  · simp only [Degree.D]
    linarith
  · have center : dist y (Fil.const (Fil.mean y)) = nrm y.ctr := by
      have e := Fil.dist_const_sq hm y (Fil.mean y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (nrm_nonneg _) two_ne_zero).1 e
    calc nrm (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).ctr
        ≤ dist (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y)
            (Fil.const (max (min (Fil.mean y) (a : ℝ)) (Fil.mean y + -((L : ℝ≥0) : ℝ)))) :=
          Fil.norm_centered_le_dist_const hm _ _
      _ = dist (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y)
            (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) (Fil.const (Fil.mean y) : A.M.F)) := by rw [rest_const]
      _ ≤ dist y (Fil.const (Fil.mean y)) := Heights.FiltrationInterval.dist_rest_le _ _
      _ = nrm y.ctr := center
  · intro P
    ext1
    funext c
    rw [Arith.reduceFil_step, Heights.FiltrationInterval.rest_step, Heights.FiltrationInterval.rest_step]
    split_ifs <;> rfl
  · obtain ⟨c, hc, best⟩ := (Finset.Ioc a (a + L)).exists_max_image (fun j : ℤ => Phi d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have sumPhi := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L)) (fun j : ℤ => Phi d q n (y.step (j : ℝ))) _ best
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at sumPhi
    have expand : ∑ i ∈ Finset.Ioc a (a + L), Phi d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.bAt q (y.step (i : ℝ)) n := by
      simp only [Phi, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.bAt q (y.step c) n) =
        Real.log q * (∫ c, A.bAt q ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.bAt q (y.step (i : ℝ)) n := by
      rw [bSplit, mul_add]
    simp only [TwistedHeight₂, Degree.D]
    rw [b_eq_integral_bAt q zfin.1 hn, b_eq_integral_bAt q hfin.1 hn]
    linarith

end AbcNumberFields.E.Exact
