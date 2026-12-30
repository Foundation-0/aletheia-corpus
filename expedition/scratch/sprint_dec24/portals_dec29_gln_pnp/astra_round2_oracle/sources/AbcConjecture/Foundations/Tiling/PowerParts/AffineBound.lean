module

public import AbcConjecture.Foundations.Tiling.PowerParts.LegSizes

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace AbcFoundations.Tiling.PowerParts
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ} {j n : ℕ}
  {s : Sys Bit ρ κ} {τ : TileParty E → κ ⊕ ρ → ℕ}

theorem logLabelCount_nonneg (Y : Var Bit) (I : Finset Bit) (j : ℕ) : 0 ≤ logLabelCount Y I j := Real.log_natCast_nonneg _

theorem logLabelCount_anti {Y Y' : Var Bit} (h : Y ≤ Y') : logLabelCount Y' I j ≤ logLabelCount Y I j := by
  classical
  have hf : Function.FactorsThrough (Words.lab Y' : Words I j → _) (Words.lab Y) := fun _ _ => Words.label_eq_of_le h
  refine log_nat_mono (card_le_card_of_surjOn (Function.extend (Words.lab Y) (Words.lab Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrableOn_logLabelCount {x : LeveledPartitionParty Bit} (hx : x.IsOn I) (j : ℕ) :
    IntegrableOn (fun t => logLabelCount (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => logLabelCount (x t) I j := fun _ _ h => logLabelCount_anti (hx.mono h)
  have h1 : IntegrableOn (fun t => logLabelCount (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), logLabelCount_top]

theorem latWt_eq (x : LeveledPartitionParty Bit) (I : Finset Bit) (j : ℕ) :
    latWt x I j = (∫ t in Set.Ioi (0 : ℝ), logLabelCount (x (t * (wd j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => logLabelCount (x t) I j) 0 (inv_pos.2 (wd_pos j)), latWt, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem latArea_le (hx : ∀ c, (s.x c).IsOn I) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : tilePart s I E j n τ ≠ 0) : latArea (tilePart s I E j n τ) (fun e : E => e * wd j) ≤
      ∑ c, colCount τ c * latWt (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := wd_pos j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * wd j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => colCount τ c * logLabelCount (s.x c (t * (wd j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have hbi (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => logLabelCount (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using integrableOn_logLabelCount (hx c) j)
    exact this.const_mul _
  have hb0 (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (logLabelCount_nonneg ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * wd j then legLog (tilePart s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => hbi c)) ?_
    · split_ifs
      exacts [legLog_nonneg .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (hb0 t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * wd j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (legLog_lat_le hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (logLabelCount_anti ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (hb0 t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * wd j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg hM0 hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, colCount τ c * latWt (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, latWt_eq]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => hbi c), integral_finsetSum _ fun c _ => hbi c,
    hA, hB] at hle
  rw [latArea]
  nlinarith [mul_le_mul_of_nonneg_left (wd_le j) (mul_nonneg hM0 hκ)]

end AbcFoundations.Tiling.PowerParts
