import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Statement
import AbcConjecture.NumberFields.GridTemplates.ValueLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc TemplateValuesAdmissible UniformInequality
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
variable [Size]

namespace AdicValuesAdmissibleOfFit

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_intCast₃ (a : ℤ) : lh (a : 𝓞 F) = lp a := by
  unfold lh lp
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem logHouse_zero₄ : lh (0 : 𝓞 F) = 0 := by
  have h := logHouse_intCast₃ (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, lp_zero']

theorem logHouse_natCast_le₃ (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    lh (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : lh (a : 𝓞 F) = lp (a : ℤ) := by rw [← logHouse_intCast₃ (F := F), Int.cast_natCast]
  rw [e]; exact lp_nat_le k h

theorem mul_le_of_mul_le_of_le {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJ : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end AdicValuesAdmissibleOfFit

open AdicValuesAdmissibleOfFit in
theorem valuesOfFit : AdicValuesAdmissibleOfFit := by
  intro h8s F _ _ ι κ _ _ n s k c1 c2 c3 c4 hLg Q J pl w g τ γ M q y e ρ x hJ hτ hw hye hρ hplw hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hR24, he2, he12, hL⟩ := consts hLg hk
  have hRpos : (0:ℝ) < Size.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (Size.sz k : ℝ) ≤ J := by exact_mod_cast hJ
  have hQ0 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJR : (Size.sz k : ℝ) ≤ J := by nlinarith
  have hJpos : (0:ℝ) < J := by linarith
  have hJ0 : (0:ℝ) ≤ J := hJpos.le
  have he1 : 1 / (Size.sz k : ℝ) ≤ eC k / k := by
    have : 1 / (Size.sz k : ℝ) ≤ 2 / (Size.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hQ'R' : ((Q:ℝ) + 1) * (Size.sz k : ℝ) ≤ (((Q + 1) * Size.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * Size.sz k : ℕ) : ℝ) := by nlinarith
  have hQPositive : 0 < (Q + 1) * Size.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := Size.big k; omega)
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htM : ∀ m, 1 / (Size.sz k : ℝ) ≤ (mainTowerWeight₂ x m : ℝ) := fun m => by linarith [(hA2 m).1, hτ0 m]
  have htT : ∀ l, 1 / (Size.sz k : ℝ) ≤ (templateWeight₂ (κ := κ) x l : ℝ) := by
    have h1 : 1 / (Size.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hRpos]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htM m
    · exact h1
    · exact h1
    · exact htM m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (bT ι n s k + 1)) m, ((gp m : ℕ)) ≤ gB (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have hsz : ∀ l, (Q:ℝ) * (lh (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_mul_le_of_le hQ0 hQQ' hJ0 (hye l).2
  have hz0 : ∀ l : TemplateTower ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((templateWeight₂ (κ := κ) x l : ℝ) - 1 / (Size.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * lh a ≤ J → (Q:ℝ) * (lh a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hlz : (Q:ℝ) * lh (0 : 𝓞 F) ≤ J := by rw [logHouse_zero₄, mul_zero]; exact hJ0
  have hnat : ∀ a : ℕ, a ≤ gB (Fintype.card ι) n k s → (Q:ℝ) * lh (a : 𝓞 F) ≤ J := fun a ha =>
    s1 hQ0 (logHouse_natCast_le₃ k ha) hL he12 hRpos hJ'
  have hpl : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hye (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJ0
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((templateExponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((templateWeight₂ (κ := κ) x l : ℝ) - 1 / (Size.sz k : ℝ)) * J ∧
      (Q : ℝ) * (lh (templateNumerator (s := s) (k := k) n y ρ pl v l) -
        ((templateExponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨a1 hJ0 (hye m).1 (hA2 m).1 he1, hsz m⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨a2 NNReal.coe_one hJ0 (hpl j) hR24, hsz (pl j)⟩
    · by_cases hji : j ≤ i
      · have hv : templateNumerator (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have hev : templateExponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hv, hev]; exact ⟨a1 hJ0 (hye m).1 (hA2 m).1 he1, hsz m⟩
      · have hv : templateNumerator (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have hev : templateExponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hv, hev]; exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ (hnat _ (hgp gp m))⟩
    · exact ⟨hz0 _, hs0 _ (s2 hQ0 (h8s F ι k _ (gB (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPositive (hgp gp) (hρ c)) hQ'R' hR24 hL he12 hJ')⟩
    · exact ⟨hz0 _, hs0 _ (hnat _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hv : templateNumerator (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hv]; exact ⟨hz0 _, hs0 _ (hnat _ (hgp gp m))⟩
      · have hv : templateNumerator (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hv]; exact ⟨hz0 _, hs0 _ hlz⟩
    · exact ⟨hz0 _, hs0 _ hlz⟩
  · intro v hv
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hv i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change omT κ x i l = templateWeight₂ (κ := κ) x l ∨
      (omT κ x i l = 0 ∧ templateNumerator (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold omT
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [StageTowers]) hl
      · exact absurd (by simp [StageTowers]) hl
      · exact absurd (by simp [StageTowers]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [StageTowers, h])
        exact ite_eq_right hji
      · exact absurd (by simp [StageTowers]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * logNorm (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (Size.sz k : ℝ)) * J
    obtain ⟨-, hwM, hwJ⟩ := hw i i.2
    rw [hplw i i.2]
    exact ⟨hwM, a2p NNReal.coe_one hJ0 hwJ hR24⟩

theorem tplOnePlace : TemplateOnePlace := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end AbcNumberFields.BlockC.Gridded.Over
