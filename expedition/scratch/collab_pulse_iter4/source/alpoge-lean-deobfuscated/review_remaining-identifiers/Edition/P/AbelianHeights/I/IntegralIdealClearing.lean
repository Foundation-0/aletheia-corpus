/- Reading edition
Uses a transfer hypothesis and an integral ideal comparison to build a fractional
submodule over the ring of integers, establishing the assumed denominator clearing
statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.C.ChartIntegralityOfLocalFormNorm
public import P.AbelianHeights.F.FractionalIdealOrderForTopForms
public import P.AbelianHeights.C.ChartStabilityUnderBaseChange
public import P.AbelianHeights.C.ConductorSubmoduleHeightBound

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron2 faltingsComparisonAssembly Module
open scoped nonZeroDivisors

public theorem integral_ideal_clearing : HeightComparisonStep := by
  rintro K₀ g L K _ _ _ _ m _ H hCond ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers2 L (𝓞 L) (m.formIn2 L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact heightBoundOfLocalArchBounds.regular_on_zero _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact heightBoundOfLocalArchBounds.add5 (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact heightBoundOfLocalArchBounds.smul_of_mem (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.dual_points_input L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.dual_imported_bound g L K m I 1 I₀ one_pos hCond ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* AlgebraicNumbers3) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] AlgebraicNumbers3)⟩
    obtain ⟨s, hs'⟩ := (K₀.dual_auxiliary_reduction L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.dual_auxiliary_reduction L (a'.comp j)).2.1 s
    obtain ⟨O, hOSubring, hMemIff, hOBound⟩ := multiplier_count_le_order L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := exists_chart_of_transcendence_basis L K g w O _ m.isTranscendenceBasis hOSubring hMemIff
    obtain ⟨O', hT', up⟩ := chart_baseChange_stable L K g w O T hT L' K' w' hb (LocalChartIntegrality.is_above_place_of_compatible_embeddings rfl hs hs')
    obtain ⟨f, hf⟩ := LocalChartIntegrality.exists_tripleForm_eq_in_smooth_frame K₀.dual_foundation hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (LocalChartIntegrality.tripleForm_coeff_injective K₀.dual_foundation basis.1
      (hf.trans (by simp [q, tripleForm]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := exists_constant_associate L K w O hOSubring hMemIff f f₀
    have ord := hOBound e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.formIn2 L K = _ from hf, Fin.sum_univ_one, tripleForm, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, hdSpec⟩ := FormIdealOrderBound.exists_mem_order_le_count w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (hMemIff _).2 ((valuation_le_one_iff_order_nonneg4 w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [placeOrder_inv] at ord ⊢; rw [placeOrder_mul w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := LocalChartIntegrality.mem_chart_of_regular_form K₀.dual_foundation hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.formIn2 L' K' = _ from LocalChartIntegrality.top_form_eq_map K₀.dual_foundation_step j (algebraMap K K') hj.symm hf, tripleForm,
        smul_smul] at this)
    refine ⟨d, sub hd, ?_⟩
    rw [pow_one, ← div_le_one₀ (zero_lt_iff.2 (by simpa using d₀)), ← map_div₀, ← hT'.above]
    convert O'.mul_mem reg (up _ (O.mul_mem int h₂)) using 1
    have q : f * (algebraMap L K (d * e)⁻¹ * (algebraMap L K e / f)) = (algebraMap L K d)⁻¹ := by
      have : algebraMap L K e ≠ 0 := by simpa using e₀
      rw [map_inv₀, map_mul]
      field_simp
    rw [mul_assoc, ← map_mul, q, map_div₀, show algebraMap L' K' (j d) = _ from RingHom.congr_fun hj d, div_eq_mul_inv,
      RingHom.comp_apply, map_inv₀]⟩
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => (h L' K' b hb).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩⟩
  rwa [Nat.cast_one, div_one, neg_div, add_div]

end ArithmeticCore.AbelianHeights2.Semistable2
