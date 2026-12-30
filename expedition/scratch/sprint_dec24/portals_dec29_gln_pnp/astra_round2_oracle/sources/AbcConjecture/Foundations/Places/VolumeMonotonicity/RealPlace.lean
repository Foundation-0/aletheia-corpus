module

public import AbcConjecture.Foundations.Places.VolumeMonotonicity.Monotonicity
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthModular

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace AbcFoundations
namespace VolMon
open Arith PP.Sub Matrix
variable {A : Arith} (d : Degree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem word_pre (h₀ : A.Word S₀) (hU : A.Word U) : A.Word (S₀ ⊓ U.comap t) := word_inf h₀ (word_comap t hU)

theorem map_pre (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.comap t).map t = U := by
  rw [map_inf_comap, ht, top_inf_eq]

theorem bFin_approx_vol (h₀ : A.Word S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Word U) {q : ℚ} (hq : 0 < q)
    (hn : NormLe t q) : |d.bFin S₀ t U - (d.ratVolume S₀ t - d.ratVolume (subDirectSum S₀ U) (fromCols t (q • 1)) +
      FiniteLengthSystem.lg U * Real.log q)| ≤ 3 * mg (2 * Fintype.card ι + 1) := by
  classical
  set K := subDirectSum S₀ U ⊓ PP.Sub.comap (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with hKdef
  have hK : A.Word K := word_inf_comap_bot (word_osum_of_word h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have memK : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      act A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [hKdef, mem_inf, mem_oplus, mem_comap, mem_bot, act_fromCols, act_smul, act_one, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.comap t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := memK.1 hx
    rw [act_fromCols, act_one, act_zero, add_zero]
    exact ⟨ha, mem_comap.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.comap t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [act_fromRows, act_one, act_smul]
    refine memK.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (act A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.comap t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← PP.Sub.map_map]; exact map_mono t fst
    · exact (congrArg (PP.Sub.map · _) e₂).trans_le ((PP.Sub.map_map _ _ _).symm.trans_le (map_mono _ graph))
  have up := mon d (word_pre h₀ hU) hK one_pos
    (show NormLe (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [normLe_one k i, normLe_zero k i])
    fst (by rw [← e₁, sub_self, comap_zero]; exact le_top) image
  have down := mon d hK (word_pre h₀ hU) one_pos
    (show NormLe (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact normLe_one k i
      · refine normLe_mono (normLe_smul hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, comap_zero]; exact le_top) image.symm
  have agree : K ≤ PP.Sub.comap (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [mem_comap, mem_bot, act_sub, act_smul, act_fromCols, act_fromCols, act_zero, act_zero, act_one, add_zero,
      zero_add, (memK.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← map_smul_of_isUnit (neg_ne_zero.2 hq.ne').isUnit, ← map_pre ht U, ← image]
    refine ext_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot.1 (mem_comap.1 (agree hx))
    rw [act_sub, sub_eq_zero] at this
    rw [this]
  have scale := d.ratVolume_congr hK agree
  have plus := d.ratVolume_fromCols_eq_sub_snd h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.ratVolume_smul hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [Degree.bFin, abs_le, plus]
  constructor <;> linarith

theorem ratVolume_le_bFin_add_length (h₀ : A.Word S₀) (hS' : A.Word S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : NormLe g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ PP.Sub.comap (t' - q • (t * g)) ⊥) :
    d.ratVolume S' t' ≤ d.bFin S₀ t (S'.map t') + FiniteLengthSystem.lg (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * mg (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [PP.Sub.map_map, ← map_smul_of_isUnit hq.isUnit]
    refine ext_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot.1 (mem_comap.1 (h₂ hx))
    rw [act_sub, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').comap t := le_inf h₁ (map_le_iff_le_comap.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').comap t).map t = S'.map t' :=
    le_antisymm (map_le_iff_le_comap.2 inf_le_right) (image.ge.trans (map_mono t le))
  have hX := word_pre (t := t) h₀ (word_map t' hS')
  have := mon d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [map_smul_of_isUnit hq.isUnit, image'])
  rwa [d.ratVolume_smul hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem tauAtE_add [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.tauAtE ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (subDirectSum X X') =
      (A.pl ℓ).T.rel (A.bar ℓ (X ⊔ X')) (A.bar ℓ X ⊔ A.bar ℓ X') := by
  have cast : intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [tauAtE, cast, A.bar_oplus, map_fromCols, map_fromCols, PP.Sub.map_one, PP.Sub.map_one, PP.Sub.map_one,
    PP.Sub.map_one]

theorem tauAtE_modular [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : img s (X ⊓ X') = img s X ⊓ img s X') :
    A.tauAtE ℓ s X + A.tauAtE ℓ s X' + A.tauAtE ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (subDirectSum (img s X) (img s X')) ≤
      A.tauAtE ℓ s (X ⊔ X') + A.tauAtE ℓ s (X ⊓ X') + A.tauAtE ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (subDirectSum X X') := by
  set T := (A.pl ℓ).T.toPreLen
  have modular := T.rel_modular (A.bar_map ℓ s X) (A.bar_map ℓ s X')
  have meet : T.rel (A.bar ℓ (img s X) ⊓ A.bar ℓ (img s X')) ((A.bar ℓ X).map s ⊓ (A.bar ℓ X').map s) ≤
      A.tauAtE ℓ s (X ⊓ X') := by
    rw [← bar_inf, ← h, tauAtE, bar_inf ℓ X X']
    exact T.rel_anti_right _ (map_inf_le _ _ _)
  have join : T.rel (A.bar ℓ (img s X ⊔ img s X')) (A.bar ℓ (img s X) ⊔ A.bar ℓ (img s X')) +
      T.rel (A.bar ℓ (img s X) ⊔ A.bar ℓ (img s X')) ((A.bar ℓ X).map s ⊔ (A.bar ℓ X').map s) ≤
      A.tauAtE ℓ s (X ⊔ X') + T.rel (A.bar ℓ (X ⊔ X')) (A.bar ℓ X ⊔ A.bar ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.bar_map ℓ s X) (A.bar_map ℓ s X'))
      (sup_le ((A.bar ℓ).mono le_sup_left) ((A.bar ℓ).mono le_sup_right)), ← PP.Sub.map_sup, ← PP.Sub.map_sup]
    exact (T.rel_triangle _ ((A.bar ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.rel_map_le _ _ _) _)
  rw [tauAtE_add, tauAtE_add, show A.tauAtE ℓ s X + A.tauAtE ℓ s X' = _ from modular, add_right_comm,
    add_right_comm (A.tauAtE _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem tau_modular [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.Word X)
    (hX' : A.Word X') (h : img s (X ⊓ X') = img s X ⊓ img s X') :
    A.tau s X + A.tau s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ (img s X) (img s X') ≤
      A.tau s (X ⊔ X') + A.tau s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ X X' := by
  have sum : A.eTotalTorsion s X + A.eTotalTorsion s X' + A.eTotalTorsion (fromCols (1 : Matrix κ κ ℤ) 1) (subDirectSum (img s X) (img s X')) ≤
      A.eTotalTorsion s (X ⊔ X') + A.eTotalTorsion s (X ⊓ X') + A.eTotalTorsion (fromCols (1 : Matrix ι ι ℤ) 1) (subDirectSum X X') := by
    simp only [eTotalTorsion, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (tauAtE_modular ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (word_osum_of_word (word_map (intCastMatrix₂ ℚ s) hX) (word_map (intCastMatrix₂ ℚ s) hX'))
  have f₄ := d.summable s _ (word_sup hX hX')
  have f₅ := d.summable s _ (word_inf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (word_osum_of_word hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← tau_eq f₁, ← tau_eq f₂, ← tau_eq f₃, ← tau_eq f₄, ← tau_eq f₅, ← tau_eq f₆] at this
  simpa only [supDef_eq, tau] using this

theorem img_matrixNumer (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : img (matrixNumer t) X = X.map t := by
  rw [img, castMatrix_matrixNumer, map_smul_of_isUnit (IsUnit.mk0 _ (by exact_mod_cast (matrixDenom_pos t).ne'))]

theorem bFin_add_deg (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.bFin S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ PP.Sub.comap t ⊥) +
      A.tau (matrixNumer t) (S₀ ⊓ U.comap t) - FiniteLengthSystem.lg U * Real.log (matrixDenom t) := by
  have hker : ker (matrixNumer t) (S₀ ⊓ U.comap t) = S₀ ⊓ PP.Sub.comap t ⊥ := by
    rw [ker, castMatrix_matrixNumer, comap_smul_of_isUnit (IsUnit.mk0 _ (by exact_mod_cast (matrixDenom_pos t).ne')), inf_assoc,
      ← PP.Sub.comap_inf, inf_bot_eq]
  rw [Degree.bFin, Degree.ratVolume, Degree.vol, hker, img_matrixNumer, map_pre ht]
  ring

theorem bFin_deg_supermodular (h₀ : A.Word S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Word U) (hU' : A.Word U') :
    (d.bFin S₀ t U + d.deg U) + (d.bFin S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ U U' -
      4 * Fintype.card ι ≤ (d.bFin S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.bFin S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [PP.Sub.comap_inf, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    have hle : (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : PP.Sub.comap t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (comap_mono t bot_le)))
    conv_lhs => rw [← map_pre ht U, ← map_pre ht U', ← PP.Sub.map_sup, PP.Sub.comap_map, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have modular := tau_modular d (matrixNumer t) (word_pre (t := t) h₀ hU) (word_pre (t := t) h₀ hU')
    (by rw [← meet, img_matrixNumer, img_matrixNumer, img_matrixNumer, map_pre ht, map_pre ht, map_pre ht])
  have sup := d.sup_le (word_pre (t := t) h₀ hU) (word_pre (t := t) h₀ hU')
  have lg := congrArg (· * Real.log (matrixDenom t)) (FiniteLengthSystem.length_modular₂ U U')
  rw [img_matrixNumer, img_matrixNumer, map_pre ht, map_pre ht] at modular
  simp only [bFin_add_deg d ht, meet, join]
  linarith

end VolMon
end AbcFoundations
