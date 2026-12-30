import AbcConjecture.NumberFields.GridTemplates.ValueLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations MvPolynomial TemplateValuesAdmissible
open AbcNumberFields.E AbcNumberFields.E.Homog

variable [Size]

theorem mul_le_of_mul_le_of_le {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJ : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem fractionValuesAdmissibleOfFit_holds₂ : FractionValuesAdmissibleOfFit := by
  intro h8s ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 hLg Q J pl w g τ γ M q y e ρ x hJ hτ hw hqM hye hρ hplw hA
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
  have hsz : ∀ l, (Q:ℝ) * (lp (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_mul_le_of_le hQ0 hQQ' hJ0 (hye l).2
  have hz0 : ∀ l : TemplateTower ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((templateWeight₂ (κ := κ) x l : ℝ) - 1 / (Size.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0
  have hs0 : ∀ a : ℤ, (Q:ℝ) * lp a ≤ J → (Q:ℝ) * (lp a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hpl : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hye (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ0
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((evQ (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((templateWeight₂ (κ := κ) x l : ℝ) - 1 / (Size.sz k : ℝ)) * J ∧
      (Q : ℝ) * (lp (fractionPointNumerators (s := s) (k := k) n y w ρ pl v l) -
        ((evQ (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨a1 hJ0 (hye m).1 (hA2 m).1 he1, hsz m⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · refine ⟨a2 NNReal.coe_one hJ0 (hpl j f) hR24, ?_⟩
      have h := hsz (pl j f)
      rw [hplw j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have hv : fractionPointNumerators (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          if_pos hji
        have hev : evQ (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := if_pos hji
        rw [hv, hev]; exact ⟨a1 hJ0 (hye m).1 (hA2 m).1 he1, hsz m⟩
      · have hv : fractionPointNumerators (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        have hev : evQ (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [hv, hev]; exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s1 hQ0 (lp_nat_le k (hgp gp m)) hL he12 hRpos hJ')⟩
    · exact ⟨hz0 _, hs0 _ (s2 hQ0 (h8s ι k _ (gB (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPositive (hgp gp) (hρ c)) hQ'R' hR24 hL he12 hJ')⟩
    · have hv : fractionPointNumerators (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hv]
      exact ⟨hz0 _, hs0 _ (s1 hQ0 (lp_nat_le k (hgp gp _)) hL he12 hRpos hJ')⟩
    · by_cases hji : j ≤ i
      · have hv : fractionPointNumerators (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hv]; exact ⟨hz0 _, hs0 _ (s1 hQ0 (lp_nat_le k (hgp gp m)) hL he12 hRpos hJ')⟩
      · have hv : fractionPointNumerators (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [hv]; exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
    · exact ⟨hz0 _, hs0 _ (s0 hJ0)⟩
  · intro v hv
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hv i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change omT κ x i l = templateWeight₂ (κ := κ) x l ∨
      (omT κ x i l = 0 ∧ fractionPointNumerators (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold omT
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [StageTowers]) hl
      · exact absurd (by simp [StageTowers]) hl
      · exact absurd (by simp [StageTowers]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [StageTowers, h])
        exact if_neg hji
      · exact absurd (by simp [StageTowers]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hwM, hwJ⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * lp (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (Size.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => hqM (hq.trans hwM), a2p NNReal.coe_one hJ0 hwJ hR24⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end AbcNumberFields.BlockC.Gridded
