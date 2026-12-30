module

public import AbcConjecture.Foundations.Places.VolumeMonotonicity.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace VolMon
open Arith PP.Sub Matrix
variable {A : Arith} (d : Degree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev shear {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev diag (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem ker_plus_eq_shear [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ PP.Sub.comap (t' - t * g) ⊥) :
    (subDirectSum (S ⊓ PP.Sub.comap t ⊥) S').map (shear (-g)) = subDirectSum S S' ⊓ PP.Sub.comap (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, act A.M.W t' b = act A.M.W t (act A.M.W g b) := fun b hb => by
    have := mem_bot.1 (mem_comap.1 (h₂ hb))
    rwa [act_sub, act_mul, sub_eq_zero] at this
  refine ext_mem fun y => ?_
  simp only [mem_map, mem_inf, mem_comap, mem_oplus, mem_bot, act_fromBlocks, act_fromCols, act_one, act_zero,
    act_neg, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change act A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + act A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change act A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem mon_one (hS : A.Word S) (hS' : A.Word S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : NormLe g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ PP.Sub.comap (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.ratVolume S' t' ≤ d.ratVolume S t + 2 * mg (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := word_osum_of_word (word_inf_comap_bot hS t) hS'
  have plus := d.ratVolume_fromCols_eq_sub_snd hS hS' t t' h₃.le
  have plus' := ratVolume_fromCols_eq_sub_fst d hS hS' t t' h₃.ge
  have cut := ratVolume_fst_le_margin d (word_inf_comap_bot (word_osum_of_word hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * shear (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := ratVolume_mul_of_fix d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := shear (-g)) fun x hx => by
    have h₀ := mem_bot.1 (mem_comap.1 hx.2)
    rw [snd, act_fromCols, act_zero, act_one, zero_add] at h₀
    rw [mem_comap, mem_bot, act_sub, act_one, act_fromBlocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have img := ratVolume_le_margin_of_leftInverse d hK (g := shear (-g)) (s := shear g)
    (by simp [fromBlocks_multiply])
    (normLe_fromBlocks normLe_one (fun k i => by simpa using hg k i) normLe_zero normLe_one)
  rw [snd, volQ_osum_snd_eq_zero d (word_inf_comap_bot hS t) hS', ker_plus_eq_shear h₁ h₂] at mul
  rw [Fintype.card_sum] at img
  linarith

theorem mon (hS : A.Word S) (hS' : A.Word S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : NormLe g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ PP.Sub.comap (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.ratVolume S' t' ≤ d.ratVolume S t + FiniteLengthSystem.lg (M := A.M) (S.map t) * Real.log N +
      3 * mg (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, hxN, hgx⟩ := exists_rat_normLe hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := mon_one d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (normLe_mono (normLe_smul hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((map_smul_le _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [map_smul_of_isUnit hx.ne'.isUnit, h₃])
  rw [d.ratVolume_smul hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' hxN) (FiniteLengthSystem.length_nonneg₃ (M := A.M) (S.map t))
  have := margin_nonneg₂ (Fintype.card ι + Fintype.card ι')
  linarith

theorem tri (hS : A.Word S) (hS' : A.Word S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratVolume S t₁ + d.ratVolume S' t₂ - mg (Fintype.card ι + Fintype.card ι') ≤
      d.ratVolume (subDirectSum S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := word_inf_comap_bot hS' t₂
  have onto : (subDirectSum S S').map (fromBlocks t₁ t₃ 0 t₂) = subDirectSum ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨mem_top _, mem_top _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ mem_top _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - act A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ mem_top _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [act_fromBlocks, act_zero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, eq_elim]
  have hker : subDirectSum S S' ⊓ PP.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = subDirectSum S (S' ⊓ PP.Sub.comap t₂ ⊥) :=
    ext_mem fun x => by
      simp only [mem_inf, mem_comap, mem_oplus, act_fromCols, act_zero, zero_add, and_assoc]
  have top : d.ratVolume (subDirectSum S (S' ⊓ PP.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.ratVolume (subDirectSum S (S' ⊓ PP.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← ratVolume_fromRows_zero d (κ' := κ') (word_osum_of_word hS hK) (fromCols t₁ t₃)]
    refine d.ratVolume_congr (word_osum_of_word hS hK) fun x hx => ?_
    rw [mem_comap, mem_bot, act_sub, act_fromBlocks, act_fromRows, act_fromCols, act_zero, act_zero,
      mem_bot.1 (mem_comap.1 (mem_oplus.1 hx).2.2), add_zero, sub_self]
  have mul := d.ratVolume_mul (word_osum_of_word hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.ratVolume_fromCols_eq_sub_snd hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := ratVolume_snd_le_margin d (word_inf_comap_bot (word_osum_of_word hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hker, top, onto, volQ_osum_snd_eq_zero d word_top word_top, ratVolume_zero_fromCols d hS hS'] at mul
  linarith

theorem map_diag_ker [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (subDirectSum S S' ⊓ PP.Sub.comap (fromCols t (x • t')) ⊥).map (diag ι ι' x) =
      subDirectSum S S' ⊓ PP.Sub.comap (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * diag ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← comap_comap, map_inf_comap, map_fromBlocks, map_smul_of_isUnit hx.isUnit, PP.Sub.map_one,
    PP.Sub.map_one]

theorem sc (hS : A.Word S) (hS' : A.Word S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.ratVolume (subDirectSum S S') (fromCols t (x • t')) ≤ d.ratVolume (subDirectSum S S') (fromCols t t') +
      FiniteLengthSystem.lg S' * Real.log |(x : ℝ)| + mg (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := word_inf_comap_bot (word_osum_of_word hS hS') (fromCols t t')
  have plus := d.ratVolume_fromCols_eq_sub_snd hS hS' t t' h
  have plusx := d.ratVolume_fromCols_eq_sub_snd hS hS' t (x • t') ((map_smul_le _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * diag ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := ratVolume_mul_of_fix d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := diag ι ι' x⁻¹) fun y hy => by
    have h₀ := mem_bot.1 (mem_comap.1 hy.2)
    rw [snd, act_smul, act_fromCols, act_zero, act_one, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [mem_comap, mem_bot, act_sub, act_one, act_fromBlocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := map_diag_ker (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have img := ratVolume_le_margin_of_leftInverse d hK (g := diag ι ι' x⁻¹) (s := diag ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (normLe_fromBlocks normLe_one normLe_zero normLe_zero (normLe_mono (normLe_smul normLe_one _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have lg_le : FiniteLengthSystem.lg (M := A.M) ((subDirectSum S S' ⊓ PP.Sub.comap (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ FiniteLengthSystem.lg S' := FiniteLengthSystem.length_mono₂ <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [act_fromCols, act_zero, act_one, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right lg_le (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.ratVolume_smul hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at img
  linarith

theorem ratVolume_diag [DecidableEq ι] [DecidableEq ι'] (hS : A.Word S) (hS' : A.Word S') {x : ℚ} (hx : x ≠ 0) :
    d.ratVolume (subDirectSum S S') (diag ι ι' x) =
      FiniteLengthSystem.lg S' * Real.log |(x : ℝ)| := by
  rw [d.volQ_osum_fromBlocks hS hS', d.ratVolume_smul hS' _ hx, d.ratVolume_one hS, d.ratVolume_one hS', PP.Sub.map_one, zero_add, zero_add]

theorem ratVolume_fromCols_smul_add [DecidableEq ι] (hS : A.Word S) (hS' : A.Word S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.ratVolume (subDirectSum S S') (fromCols t (x • t')) +
        d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.ratVolume (subDirectSum S S') (fromCols t t') +
        d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteLengthSystem.lg (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have whole := d.ratVolume_mul (word_osum_of_word hS hS') (fromCols t t') (diag ι ι' x)
  have kern := d.ratVolume_mul (word_inf_comap_bot (word_osum_of_word hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (diag ι ι' x)
  have hker : (subDirectSum S S' ⊓ PP.Sub.comap (fromCols t (x • t')) ⊥) ⊓
      PP.Sub.comap (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = subDirectSum ⊥ (S' ⊓ PP.Sub.comap t' ⊥) :=
    ext_mem fun y => by
      simp only [mem_inf, mem_comap, mem_oplus, mem_bot, act_fromCols, act_zero, act_one, add_zero, act_smul]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at whole kern
  rw [map_fromBlocks, map_smul_of_isUnit hx.isUnit, PP.Sub.map_one, PP.Sub.map_one, ratVolume_diag d hS hS' hx] at whole
  rw [hker, map_diag_ker t t' hx, ratVolume_diag d word_bot (word_inf_comap_bot hS' t') hx] at kern
  rw [FiniteLengthSystem.length_eq_map_add_ker t' S'] at whole
  linarith

end VolMon
end AbcFoundations
