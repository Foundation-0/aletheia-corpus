import AbcConjecture.NumberFields.FieldSide.LetterMap

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality

theorem rawOf : RepresentativeElementsOf := by
  intro hRep hRad hTruncatedSeriesSplitting hSmallSpreadSmallDefect hBez F _ _ r hr X hX0 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, bc, ba, bb, hnc, hgcd⟩ := hRep F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero hX0 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have hXac : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have hrad := hRad F a c ha hc hb
  rw [hXac] at hrad
  obtain ⟨ua, na, a₂, hna, sa1, ea, sa2, sa3⟩ := hTruncatedSeriesSplitting F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, sb1, eb, sb2, sb3⟩ := hTruncatedSeriesSplitting F r hr (c - a) hb
  obtain ⟨uc, nc', c₂, hnc', sc1, ec, sc2, sc3⟩ := hTruncatedSeriesSplitting F r hr c hc
  obtain ⟨ζ, α, sa, hsa, eα, na1, na2, na3⟩ := hSmallSpreadSmallDefect F r (by omega) a ha
  obtain ⟨ξ, β, sb, hsb, eβ, nb1, nb2, nb3⟩ := hSmallSpreadSmallDefect F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, eM, bzM, auxiliaryProperty⟩ := hBez F a c hc
  refine ⟨⟨a, c, ua, ub, uc, na, nb, nc', a₂, b₂, c₂, ζ, α, ξ, β, sa, sb, s₀, t₀, M₀,
    ea, eb, ec, eα, eβ, eM, hc, ⟨hna, hnb, hnc', hsa, hsb, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      bc := bc
      ba := ba
      bb := bb
      nc := hnc
      gcd := hgcd
      rad := by linarith
      sa := ⟨sa1, sa2, sa3⟩
      sb := ⟨sb1, sb2, sb3⟩
      sc := ⟨sc1, sc2, sc3⟩
      nearUnitBoundsFirst := ⟨na1, na2, na3⟩
      nub := ⟨nb1, nb2, nb3⟩
      bzM := bzM
      auxiliaryProperty := auxiliaryProperty }

end AbcNumberFields.F
