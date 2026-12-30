import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements

noncomputable section
namespace AbcNumberFields.Relative
open NumberField Module AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree
open AbcVojtaHyperbolicity (ht normalizedLogRadical)

namespace SlopeGainFrom

theorem preimage_finite {A B : Type} (below : A → B) (exists_place_above₆ : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := exists_place_above₆ v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_le_sum {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (loss : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (loss (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (loss (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have hmin : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (hmin a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (hmin a).ne', Real.log_exp]

theorem log_le_arch {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (hz0 : ∀ a, z a ≠ 0) (hz1 : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have hmin : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (hz0 a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (hz1 a).symm))
  have hprod : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => hmin a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (hmin a).ne', ← Real.log_mul hc hprod.ne']
  exact Real.log_le_log hy h

theorem log_const (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have hpow : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) hpow, Real.log_pow]
  push_cast
  ring

end SlopeGainFrom

theorem slopeGainFrom : SlopeGainFrom := by
  intro hMinor hOver hRow hFin hArch hDesc hTotal hConst k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 hlin harcs hsym
  have hyp : GainHyp k d s e x₀ v x V := ⟨hd, hx0, hx1, hlin, harcs, hsym⟩
  have harc : ∀ b, ∃ γ, IsArc (charCoeff k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := harcs (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have hsd : s ≤ d := by simpa using hlin.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := hMinor k F d s x₀ v hd hlin harc
  have hCM : ∀ C : Matrix (Fin s) (Fin s) k,
      slopeMinor x₀ ψ (C * v) = algebraMap k L C.det * slopeMinor x₀ ψ v := hC
  obtain ⟨S, loss, hS, hsum, hrowAt⟩ := hRow k F d x₀ hd hx0 hx1
  have hrow : RowBoundAt k d x₀ loss := hrowAt
  choose below m hbm exists_place_above₆ using fun a : Fin s => (hOver F L (ψ a).toRingHom).1
  have hbm' : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := hbm
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (loss (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => SlopeGainFrom.preimage_finite (below a)
      (fun w => (exists_place_above₆ a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨hSa, h0⟩, h1⟩ := h
    rw [hS _ hSa, h0, h1, min_self, Real.log_one]
    simp
  refine hDesc k L (Fin s) ι x V (slopeMinor x₀ ψ v) β β' _ hM hfin (fun C hCdet => ?_) ?_
  · have hne : algebraMap k L C.det * slopeMinor x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hCdet) hM
    refine ⟨fun w W hW hlat => ?_, fun W hlat => ?_⟩
    · have h := hFin k F L ι d s e x₀ v x V ψ loss W w (fun a => below a W) (fun a => m a W) C hyp hrow hW
        (fun a z => (hbm' a W).2 z) hlat
      rw [hCM] at h
      rw [hβ]
      exact neg_le_neg (SlopeGainFrom.log_le_sum x₀ hx0 hx1 loss _ _ (FinitePlace.pos_iff.2 hne) h)
    · have h := hArch k F L ι d s e x₀ v x V ψ W C hyp hlat
      rw [hCM] at h
      have h' := SlopeGainFrom.log_le_arch W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 hne) h
      rw [hβ']
      linarith
  · have htot := hTotal k F L s x₀ ψ loss S _ below m hx0 hx1 hS hsum hbm' exists_place_above₆
    have hfs : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (loss (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have hmult : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hmult]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (normalizedLogRadical x₀ + logRootDisc F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        normalizedLogRadical x₀ + logRootDisc F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := hConst d s hsd
    have key : (s * excess x₀ - symbolSize d : ℝ) ≤
        -(s * (normalizedLogRadical x₀ + logRootDisc F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [SlopeGainFrom.log_const, excess]
      nlinarith
    rw [hB] at htot
    rw [hfs, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end AbcNumberFields.Relative
