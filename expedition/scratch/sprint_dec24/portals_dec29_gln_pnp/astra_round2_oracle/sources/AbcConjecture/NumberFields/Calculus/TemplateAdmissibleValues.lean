import AbcConjecture.NumberFields.Calculus.StepStatements
import AbcConjecture.NumberFields.Calculus.UniformStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace TemplateValuesAdmissible

theorem lp_zero' : lp 0 = 0 := by simp [lp]

theorem lp_nat_le (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    lp (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have haB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have hlog : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : lp (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem consts (h11 : CountExceedsError) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ szC k ∧ 2 / (szC k : ℝ) ≤ eC k / k ∧ eC k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gB d n k s + 2) * (k + 1)) + 2 ≤ eC k / k * szC k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h11 k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ szC k := by exact_mod_cast one_le_sizeBound k
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eC k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eC; ring
  have hlog1 : 0 ≤ Real.log (szC k : ℝ) := Real.log_nonneg hR1
  have hlog2 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (szC k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) hlog1, mul_nonneg (by linarith : (0:ℝ) ≤ k) hlog2]
  have h24 : 24 * (k:ℝ) ^ 3 ≤ szC k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem a0 {t R J : ℝ} (hJ : 0 ≤ J) (ht : 1 / R ≤ t) : lp 0 ≤ (t - 1 / R) * J := by
  rw [lp_zero']; exact mul_nonneg (by linarith) hJ

theorem a1 {a τ t e R J : ℝ} (hJ : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJ
  linarith

theorem a2 {a t R J : ℝ} (ht : t = 1) (hJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJ
  nlinarith

theorem a2p {a t R J : ℝ} (ht : t = 1) (hJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJ
  nlinarith

theorem a3 {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hJR : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hJR hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem a4 {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJR : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hRpos : 0 < R := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJ0 hRpos hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem s0 {Q J : ℝ} (hJ : 0 ≤ J) : Q * lp 0 ≤ J := by rw [lp_zero', mul_zero]; exact hJ

theorem s1 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem s2 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hRpos : 0 < R := by linarith
  have hJ0 : 0 ≤ J := by nlinarith
  have hQ'pos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hQ'pos hRpos]; nlinarith
  have h1' : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6 : Q * R ≤ J := by nlinarith
  nlinarith

end TemplateValuesAdmissible

open TemplateValuesAdmissible in
theorem c8v : C8v := by
  intro h8s h11 ι κ φ _ _ _ n s k c1 c2 c3 c4 c5 c6 Q J z ρ u g τ γ x hJ hH hA hinc
  have hk : 1 ≤ k := by omega
  obtain ⟨hR24, he2, he12, hL⟩ := consts h11 (d := Fintype.card ι) (n := n) hk c6 c1 c5
  have hRpos : (0:ℝ) < szC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (szC k : ℝ) ≤ J := by exact_mod_cast hJ
  have hQ0 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJR : (szC k : ℝ) ≤ J := by nlinarith
  have hJpos : (0:ℝ) < J := by linarith
  have hJ0 : (0:ℝ) ≤ J := hJpos.le
  have he1 : 1 / (szC k : ℝ) ≤ eC k / k := by
    have : 1 / (szC k : ℝ) ≤ 2 / (szC k : ℝ) := by gcongr; norm_num
    linarith
  have hQ'R : (szC k : ℝ) ≤ (((Q + 1) * szC k : ℕ) : ℝ) := by push_cast; nlinarith
  have hQ'R' : ((Q:ℝ) + 1) * (szC k : ℝ) ≤ (((Q + 1) * szC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQPositive : 0 < (Q + 1) * szC k := Nat.mul_pos (Nat.succ_pos Q) (one_le_sizeBound k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ lp (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hJpos
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have htM : ∀ m, 1 / (szC k : ℝ) ≤ (mainTowerWeight x m : ℝ) := fun m => by linarith [(hA2 m).1, hτ0 m]
  have htT : ∀ l, 1 / (szC k : ℝ) ≤ (templateWeight (κ := κ) x l : ℝ) := by
    have h1 : 1 / (szC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change lp (yv (s := s) (k := k) n z ρ u v l) ≤ ((templateWeight (κ := κ) x l : ℝ) - 1 / (szC k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact a0 hJ0 (htT _)
    · exact a0 hJ0 (htT _)
    · exact a0 hJ0 (htT _)
    · exact a0 hJ0 (htT _)
    · exact a0 hJ0 (htT _)
    · exact a1 hJ0 (hz m).1 (hA2 m).1 he1
    · exact a0 hJ0 (htT _)
    · exact a2 NNReal.coe_one hJ0 ((hu j j.2).1 f).2.2.2 hR24
    · by_cases hji : j ≤ i
      · have hv : yv (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [hv]; exact a1 hJ0 (hz m).1 (hA2 m).1 he1
      · have hv : yv (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hv]; exact a0 hJ0 (htT _)
    · exact a0 hJ0 (htT _)
    · exact a3 (lp_nat_le k (hgp gp m)) hL (hA2 m).1 (hτ0 m) he2 hRpos hJR
    · exact a4 NNReal.coe_one (h8s ι k _ (gB (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPositive
        (hgp gp) (hρ c).1) hQ'R hR24 hL he12 hJR
    · exact a4 NNReal.coe_one (h8s ι k _ (gB (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPositive
        (hgp gp) ((hu j j.2).1 f).1) hQ'R hR24 hL he12 hJR
    · by_cases hji : j ≤ i
      · have hv : yv (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hv]; exact a3 (lp_nat_le k (hgp gp m)) hL (hA2 m).1 (hτ0 m) he2 hRpos hJR
      · have hv : yv (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hv]; exact a0 hJ0 (htT _)
    · exact a0 hJ0 (htT _)
  · intro v hv l
    change (Q : ℝ) * lp (yv (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact s0 hJ0
    · exact absurd rfl (hv i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact s1 hQ0 (lp_nat_le k (hgp gp m)) hL he12 hRpos hJ'
      · exact s2 hQ0 (h8s ι k _ (gB (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPositive
          (hgp gp) (hρ c).1) hQ'R' hR24 hL he12 hJ'
      · exact s2 hQ0 (h8s ι k _ (gB (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPositive
          (hgp gp) ((hu j j.2).1 f).1) hQ'R' hR24 hL he12 hJ'
      · by_cases hji : j ≤ i
        · have hv : yv (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [hv]; exact s1 hQ0 (lp_nat_le k (hgp gp m)) hL he12 hRpos hJ'
        · have hv : yv (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [hv]; exact s0 hJ0
      · exact s0 hJ0
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change omT κ x i l = templateWeight (κ := κ) x l ∨ (omT κ x i l = 0 ∧ yv (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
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
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have hin := hinc i f hfi
      rw [le_div_iff₀ hJpos] at hin
      change 0 < eval z (u i f) ∧ J / (szC k : ℝ) ≤ lp (eval z (u i f)) ∧
        2 * lp (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (szC k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, a2p NNReal.coe_one hJ0 hf'.2.2.2 hR24⟩
      have : J / (szC k : ℝ) = 1 / (szC k : ℝ) * J := by ring
      rw [this]; exact hin
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end AbcNumberFields.BlockC
