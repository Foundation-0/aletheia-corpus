module

public import AbcConjecture.Foundations.Places.RunBound.Indices
public import AbcConjecture.Foundations.Places.RunBound.FeasibleSetCompactness

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace RunBound
open PP PP.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def sys (x : ρ → LeveledPartitionParty Name) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : Sys Name ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).scale ξ) fun _ => LeveledPartitionParty.zero, heights n b ξ ϑ⟩

def expN (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem expN_ne_zero (t : ℝ) : expN t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : Full} {x : ρ → LeveledPartitionParty Name} (hx : ∀ j, (x j).Plus) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : IsRun (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hϑ : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem valid_sys (t : ℝ) : (sys x b v (Real.exp t) ϑ).Valid LeveledPartitionParty.Plus := by
  refine ⟨?_, hasUnits_fromCols v⟩
  rintro (j | i)
  · exact isLeveledPartitionPartyClass_plus.scale (hx j) (Real.exp_pos t)
  · exact isLeveledPartitionPartyClass_plus.zero

omit [Fintype ρ] in
include hx in
theorem F_sys (t : ℝ) :
    (fun i => Z.F ((sys x b v (Real.exp t) ϑ).x i)) = columnFiltrations n (fun j => Z.F (x j)) (expN t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.F_scale isLeveledPartitionPartyClass_plus Z.model (hx j) (expN_ne_zero t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local ℓ)

def windowIndex (D : Z.Local ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.bars.bar (S (i + 1)))
    (D.R.T.win ϑ (D.bars.bar (S i) ⊔ col (fun j => v j i) D.R.T.o))

def rayErr (D : Z.Local ℓ) (x : ρ → LeveledPartitionParty Name) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.rayAt (x j) (b j) t) (D.R.T.win φ (D.R.ray (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_rayErr (φ : ℝ) : Tendsto (rayErr D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.rayAt (x j) (b j) t) (D.R.T.win φ (D.R.ray (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (Closed.exists_closed_inf_tendsto_rel_window (fun t => (D.R.T.C Unit).inf_mem o_mem_C (D.R.T.power_mem_aux _ _
      (D.R.T.L_le _ (D.R.U_mem (isLeveledPartitionPartyClass_plus.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone_rayAt isLeveledPartitionPartyClass_plus (Z.model.under_prime hℓ).laws (Z.pairLaw hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendsto_windowIndex : Tendsto (windowIndex D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.bars.bar (S (i + 1)))
    (D.bars.bar (S i) ⊔ col (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (Closed.tendsto_rel_window_of_closed (D.bars.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.bars.pure (S i)).1.1 (col_mem_C _ o_mem_C))).congr fun φ => ?_
  rw [Closed.win, sup_comm]
  exact D.R.T.toPreLen.rel_sup_of_le le_sup_right _

include hx h in
theorem rel_low_le (hϑ : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((span (sys x b v (Real.exp t) ϑ).v fun i => D.R.T.pw (-(sys x b v (Real.exp t) ϑ).β i)
        (D.R.U ((sys x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.bars.bar (S 0)) (fun i : Fin n => col (fun j => v j i) D.R.T.o) ϑ) ≤ rayErr D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.pw (ϑ * ((i : ℕ) + 1)) (col (fun j => v j i) D.R.T.o) with hY
  have hYo : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.powUniformizerLe _ (by positivity) _ (col_mem_C _ o_mem_C)).trans (col_le_pow _ _)
  have e : (span (sys x b v (Real.exp t) ϑ).v fun i => D.R.T.pw (-(sys x b v (Real.exp t) ϑ).β i)
      (D.R.U ((sys x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ span 1 fun j => D.R.rayAt (x j) (b j) t := by
    simp only [sys, span_fromCols, heights, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have eY : (span v fun i : Fin n => D.R.T.pw (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, piPow_col _ _ o_mem_C, span]
    rw [eY, sup_comm, sup_inf_assoc_of_le _ hYo, span_one_inf_pow]
    rfl
  have hYN : Y ≤ low (D.bars.bar (S 0)) (fun i : Fin n => col (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toPreLen.rel_sup_of_le hYN]
  refine (rel_span_le _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toPreLen.rel_anti_right _ ?_) (D.R.T.toPreLen.rel_map_le _ _ _)
  rw [Closed.win, PP.Sub.map_sup, pow_unit]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.bar_step _ _ (hx j)]
    refine (bar_col_le D.bars _ _).trans (D.bars.bar.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (col_le_span (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (col · _) (cast_one_col v j)
  · rw [Closed.uniformizerPow_pow _ o_mem_C]
    exact col_le_pow _ _

include hx h hϑ hℓ in
theorem windowIndex_le (t : ℝ) : windowIndex D v S ϑ ≤
    ENNReal.ofReal (Z.J (sys x b v (Real.exp t) ϑ) - Z.Δ ℓ (sys x b v (Real.exp t) ϑ)) +
      rayErr D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := exists_join hℓ D (valid_sys hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [F_sys hx] at hB
  have hpure := fun k => (D.bars.pure (S k)).1
  have h₁ := sum_rel_window_le (P := fun k => D.bars.bar (S k))
    (V := fun i : Fin n => col (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.bars.bar.monotone (h.mono hik hk)) (fun i => col_mem_C _ o_mem_C) (fun i => ?_) hϑ.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toPreLen.rel_triangle _ _ _).trans (add_le_add ?_ (rel_low_le hx h D hϑ.le t)))
    exact (D.R.T.toPreLen.rel_inf_le _ _ _).trans hrel.le
  · have ho : D.bars.bar (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.bars.bar_top Z.rep.mass).trans (pow_unit _)
    rw [← ho]
    exact (bar_col_le D.bars _ _).trans (D.bars.bar.monotone (h.col_le i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((Closed.uniformizerPow_le_uniformizerPow_iff _ (hpure k).1 (D.bars.pure _).1.1).2
      (D.bars.bar.monotone (h.le_stepSpanAtHeight (expN_ne_zero t) hϑ hk le_rfl))).trans h₂
  · exact (D.R.T.powUniformizerLe _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h hϑ in
theorem exists_coupling_le_couplingEntropy_add (D : ∀ ℓ : Nat.Primes, Z.Local ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ stochasticMatricesColumnSumLe (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FiniteLengthSystem.lg ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FiniteLengthSystem.lg (S (i + 1)) - FiniteLengthSystem.lg (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * windowIndex (D ℓ) v S ϑ ≤
        ENNReal.ofReal (couplingLogRatioSumCost (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have ev₁ : ∀ᶠ t in atTop, ∀ j, FiniteLengthSystem.lg ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      FiniteLengthSystem.lg ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_length_step _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have ev₂ : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * rayErr (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendsto_rayErr hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (ev₁.and ev₂).exists
  have hs := valid_sys hx (b := b) (v := v) (ϑ := ϑ) t
  set s := sys x b v (Real.exp t) ϑ with hsdef
  obtain ⟨sh, w, hsh, hw, hle⟩ := Z.model.towers.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have hsh' : ∀ β', jd (Matrix.fromCols 1 v) (columnFiltrations n (fun j => Z.F (x j)) (expN t)) (heights n b (expN t) ϑ) +
      ∑ i, sh i * (β' i - heights n b (expN t) ϑ i) ≤
      jd (Matrix.fromCols 1 v) (columnFiltrations n (fun j => Z.F (x j)) (expN t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.withβ β') := hsh β'
    rw [J_eq_joinDegree hs, J_eq_joinDegree (s := s.withβ β') hs] at this
    rw [← F_sys hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, mem_stochasticMatricesColumnSumLe hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.share_inl (expN_ne_zero t) hϑ Z.rep.mass hsh' j).trans (h₁ j)
    · exact (h.share_inr (expN_ne_zero t) hϑ Z.rep.mass hsh' i).trans (le_add_of_nonneg_right hε.le)
  · have hlog : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have hJ : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.towers.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * rayErr (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (hlog ℓ), ← mul_add]
          exact mul_le_mul_right (windowIndex_le hx h hϑ ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (couplingLogRatioSumCost s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (hlog ℓ) (hJ ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end RunBound
end AbcFoundations
