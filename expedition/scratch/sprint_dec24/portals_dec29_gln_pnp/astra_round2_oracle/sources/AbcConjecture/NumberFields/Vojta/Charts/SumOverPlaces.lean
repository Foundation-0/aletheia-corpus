module
public import AbcConjecture.NumberFields.Vojta.Charts.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Charts
open NumberField Height Real Module IsDedekindDomain

namespace PlaceSum

variable {F : Type} [Field F] [NumberField F]

theorem apply_le_inv_absNorm_of_mem (w : FinitePlace F) (r : 𝓞 F) (h : r ∈ w.maximalIdeal.asIdeal) :
    w (r : F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  have h1 : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) :=
    HeightOneSpectrum.one_lt_absNorm_nnreal _
  have hv : w.maximalIdeal.valuation F (r : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [show (r : F) = algebraMap (𝓞 F) F r from rfl, HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ r 1).mpr (by rwa [pow_one])
  have he : WithZeroMulInt.toNNReal (ne_zero_of_lt h1) (WithZero.exp (-((1 : ℕ) : ℤ))) =
      (Ideal.absNorm w.maximalIdeal.asIdeal : NNReal)⁻¹ := by
    rw [← zpow_neg_one]; exact NNReal.eq_iff.mpr rfl
  rw [← FinitePlace.norm_embedding_eq w, FinitePlace.norm_embedding']
  have hm := (WithZeroMulInt.toNNReal_strictMono h1).monotone hv
  rw [he] at hm
  exact_mod_cast hm

theorem natCast_le_one (w : FinitePlace F) (R : ℕ) : w (R : F) ≤ 1 := by
  induction R with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem logNorm_le_neg_log_of_lt_one (w : FinitePlace F) {R : ℕ} (hR : 0 < R) (h : w (R : F) < 1) :
    logNorm w ≤ -log (w (R : F)) := by
  have e : (R : F) = algebraMap (𝓞 F) F (R : 𝓞 F) := (map_natCast _ R).symm
  have hmem : (R : 𝓞 F) ∈ w.maximalIdeal.asIdeal := by
    rw [← FinitePlace.norm_embedding_eq w, e] at h
    exact (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal _).mp h
  have hle := apply_le_inv_absNorm_of_mem w _ hmem
  rw [show ((R : 𝓞 F) : F) = (R : F) from e.symm] at hle
  have hpos : 0 < w (R : F) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hR.ne')
  have hl := Real.log_le_log hpos hle
  rw [Real.log_inv] at hl
  unfold logNorm
  linarith

theorem iSup_pos_of {ν : Type} [Finite ν] (f : ν → ℝ) (j : ν) (hj : 0 < f j) : 0 < ⨆ i, f i :=
  lt_of_lt_of_le hj (le_ciSup (Set.finite_range f).bddAbove j)

theorem iSup_eq_one {ν : Type} [Finite ν] (z : ν → F) (w : FinitePlace F) (j : ν) (hj : z j ≠ 0)
    (h : ∀ i, z i ≠ 0 → w (z i) = 1) : ⨆ i, w (z i) = 1 := by
  have : Nonempty ν := ⟨j⟩
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hi : z i = 0
    · simp [hi]
    · exact (h i hi).le
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove j (h j hj).ge

theorem logHeight_eq_sum {ν : Type} [Fintype ν] (z : ν → F) (hz : z ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w, w ∉ T → ⨆ i, w (z i) = 1) :
    logHeight z = ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (z i)) +
      ∑ w ∈ T, log (⨆ i, w (z i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (z i) := fun v =>
    iSup_pos_of _ j (InfinitePlace.pos_iff.mpr hj)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (z i) := fun w =>
    iSup_pos_of _ j (FinitePlace.pos_iff.mpr hj)
  rw [show logHeight z = log (mulHeight z) from rfl, NumberField.mulHeight_eq hz,
    finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun w hw => by
      by_contra h
      exact hw (hT w h))]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hinf v) _).ne'
      (Finset.prod_pos fun w _ => hfin w).ne',
    Real.log_prod (fun v _ => (pow_pos (hinf v) _).ne'), Real.log_prod (fun w _ => (hfin w).ne')]
  simp only [Real.log_pow]

theorem sum_neg_log_natCast (R : ℕ) (hR : 0 < R) (T : Finset (FinitePlace F))
    (hT : ∀ w, w ∉ T → w (R : F) = 1) : ∑ w ∈ T, -log (w (R : F)) = finrank ℚ F * log R := by
  have hR0 : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (R : F)) (s := T)
    (fun w hw => by
      by_contra h
      exact hw (hT w h))
  rw [FinitePlace.prod_eq_inv_abs_norm hR0] at hp
  have hn : Algebra.norm ℚ (R : F) = (R : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F) R, Algebra.norm_algebraMap]
  rw [hn, abs_of_nonneg (by positivity)] at hp
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr hR0).ne'), ← hp]
  push_cast
  rw [Real.log_inv, Real.log_pow]
  ring

end PlaceSum

open PlaceSum in
theorem sumOverPlaces : SumOverPlaces := by
  intro F B ι κ μ _ _ _ _ _ _ m k R y x J U bad atInf atFin hR hy hx hJ hU hbad hL
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hx
  have : Nonempty κ := ⟨i₀⟩
  have hR0 : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hfin : ∀ z : F, {w : FinitePlace F | z ≠ 0 ∧ w z ≠ 1}.Finite := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun w hw => hw.2
  set S : Set (FinitePlace F) := {w | bad w} ∪ {w | (R : F) ≠ 0 ∧ w (R : F) ≠ 1} ∪
    (⋃ i, {w | y i ≠ 0 ∧ w (y i) ≠ 1}) ∪ (⋃ b, {w | x b ≠ 0 ∧ w (x b) ≠ 1}) ∪
    (⋃ a, {w | J a ≠ 0 ∧ w (J a) ≠ 1}) ∪ ⋃ a, ⋃ i, {w | U a i ≠ 0 ∧ w (U a i) ≠ 1} with hS
  have hSf : S.Finite :=
    ((((hbad.union (hfin _)).union (Set.finite_iUnion fun i => hfin _)).union
      (Set.finite_iUnion fun b => hfin _)).union (Set.finite_iUnion fun a => hfin _)).union
      (Set.finite_iUnion fun a => Set.finite_iUnion fun i => hfin _)
  set T := hSf.toFinset with hTdef
  have hT : ∀ w, w ∉ T → ¬ bad w ∧ w (R : F) = 1 ∧ (∀ i, y i ≠ 0 → w (y i) = 1) ∧
      (∀ b, x b ≠ 0 → w (x b) = 1) ∧ (∀ a, w (J a) = 1) ∧ ∀ a i, w (U a i) = 1 := by
    intro w hw
    simp only [hTdef, Set.Finite.mem_toFinset, hS, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
      not_or, not_exists, not_and, not_not] at hw
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hw
    exact ⟨h1, h2 hR0, h3, h4, fun a => h5 a (hJ a), fun a i => h6 a i (hU a i)⟩
  have hy' := logHeight_eq_sum y hy T fun w hw => iSup_eq_one y w i₀ hi₀ (hT w hw).2.2.1
  have hx' := logHeight_eq_sum x hx T fun w hw => iSup_eq_one x w b₀ hb₀ (hT w hw).2.2.2.1
  have hinf : ∀ v : InfinitePlace F, log (⨆ i, v (y i)) ≤
      log R + k * log (⨆ b, v (x b)) + ∑ l, log (v (J (atInf l v))) := by
    intro v
    have hX : 0 < ⨆ b, v (x b) := iSup_pos_of _ b₀ (InfinitePlace.pos_iff.mpr hb₀)
    have hY : 0 < ⨆ i, v (y i) := iSup_pos_of _ i₀ (InfinitePlace.pos_iff.mpr hi₀)
    have hJv : ∀ l, 0 < v (J (atInf l v)) := fun l => InfinitePlace.pos_iff.mpr (hJ _)
    have hle : ⨆ i, v (y i) ≤ R * (⨆ b, v (x b)) ^ k * ∏ l, v (J (atInf l v)) :=
      ciSup_le fun i => hL.infinite v i
    calc log (⨆ i, v (y i)) ≤ log (R * (⨆ b, v (x b)) ^ k * ∏ l, v (J (atInf l v))) :=
          Real.log_le_log hY hle
      _ = _ := by
        rw [Real.log_mul (mul_pos hRr (pow_pos hX k)).ne' (Finset.prod_pos fun l _ => hJv l).ne',
          Real.log_mul hRr.ne' (pow_pos hX k).ne', Real.log_pow, Real.log_prod (fun l _ => (hJv l).ne')]
  have hfinb : ∀ w : FinitePlace F, log (⨆ i, w (y i)) ≤
      -log (w (R : F)) + k * log (⨆ b, w (x b)) + ∑ l, log (w (J (atFin l w))) := by
    intro w
    have hX : 0 < ⨆ b, w (x b) := iSup_pos_of _ b₀ (FinitePlace.pos_iff.mpr hb₀)
    have hY : 0 < ⨆ i, w (y i) := iSup_pos_of _ i₀ (FinitePlace.pos_iff.mpr hi₀)
    have hJw : ∀ l, 0 < w (J (atFin l w)) := fun l => FinitePlace.pos_iff.mpr (hJ _)
    have hRw : 0 < w (R : F) := FinitePlace.pos_iff.mpr hR0
    have hle : ⨆ i, w (y i) ≤ (⨆ b, w (x b)) ^ k * (∏ l, w (J (atFin l w))) / w (R : F) :=
      ciSup_le fun i => (le_div_iff₀' hRw).2 (hL.finite w i)
    calc log (⨆ i, w (y i)) ≤ log ((⨆ b, w (x b)) ^ k * (∏ l, w (J (atFin l w))) / w (R : F)) :=
          Real.log_le_log hY hle
      _ = _ := by
        rw [Real.log_div (mul_pos (pow_pos hX k) (Finset.prod_pos fun l _ => hJw l)).ne' hRw.ne',
          Real.log_mul (pow_pos hX k).ne' (Finset.prod_pos fun l _ => hJw l).ne', Real.log_pow,
          Real.log_prod (fun l _ => (hJw l).ne')]
        ring
  have hframe : ∀ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v (J (atInf l v))) +
      ∑ w ∈ T, log (w (J (atFin l w))) - ∑ w ∈ T, (if bad w then logNorm w else 0) -
      ∑ w ∈ T, -log (w (R : F)) ≤ frameSum J U (atInf l) (atFin l) := by
    intro l
    unfold frameSum
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra h
      apply hw
      obtain ⟨-, -, -, -, h5, h6⟩ := hT w h
      simp [h5, h6])]
    refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum
      (f := fun w => log (w (J (atFin l w))) - (if bad w then logNorm w else 0) - -log (w (R : F)))
      fun w _ => ?_))
    · simp only [Finset.sum_sub_distrib]
      linarith
    · have hN : 0 ≤ logNorm w := Real.log_natCast_nonneg _
      have hR1 := natCast_le_one w R
      have hRw : 0 < w (R : F) := FinitePlace.pos_iff.mpr hR0
      have hlog : 0 ≤ -log (w (R : F)) := by
        have := Real.log_nonpos hRw.le hR1
        linarith
      have key : (∃ i, w (U (atFin l w) i) ≠ 1) → ¬ bad w → logNorm w ≤ -log (w (R : F)) := by
        intro ⟨i, hi⟩ hb
        have hne : w (R : F) ≠ 1 := fun he => hi (hL.unit w he hb l i)
        exact logNorm_le_neg_log_of_lt_one w hR (lt_of_le_of_ne hR1 hne)
      have hN' : logNorm w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := rfl
      split_ifs <;> first | linarith | linarith [key (by assumption) (by assumption)]
  have hbadsum : ∑ᶠ (w) (_ : bad w), logNorm w = ∑ w ∈ T, (if bad w then logNorm w else 0) := by
    rw [show (∑ᶠ (w) (_ : bad w), logNorm w) = ∑ᶠ (w) (_ : w ∈ {w | bad w}), logNorm w from rfl,
      finsum_mem_eq_finite_toFinset_sum _ hbad, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨by simp [hTdef, hS, h], h⟩
    · exact fun h => h.2
  have hP := sum_neg_log_natCast R hR T fun w hw => (hT w hw).2.1
  have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hYinf : ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (y i)) ≤
      finrank ℚ F * log R + k * ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ b, v (x b)) +
      ∑ l, ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v (J (atInf l v))) := by
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * log (⨆ i, v (y i)) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (log R + k * log (⨆ b, v (x b)) +
          ∑ l, log (v (J (atInf l v)))) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [← Finset.sum_mul, hmult]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun v _ => by ring
        · exact Finset.sum_comm
  have hYfin : ∑ w ∈ T, log (⨆ i, w (y i)) ≤ ∑ w ∈ T, -log (w (R : F)) +
      k * ∑ w ∈ T, log (⨆ b, w (x b)) + ∑ l, ∑ w ∈ T, log (w (J (atFin l w))) := by
    calc ∑ w ∈ T, log (⨆ i, w (y i)) ≤ ∑ w ∈ T, (-log (w (R : F)) + k * log (⨆ b, w (x b)) +
          ∑ l, log (w (J (atFin l w)))) := Finset.sum_le_sum fun w _ => hfinb w
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (s := T)]
  have hF := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hframe l
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hF
  rw [hy', hx', hbadsum]
  rw [hP] at hF hYfin
  nlinarith [hYinf, hYfin, hF]

end AbcNumberFields.V.Charts
