import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

section
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem size_add_logBound_le_rungHeight {K : Ctx d n} (hK : K.Nums) : K.zX + K.S.lP ≤ K.L := by
  have h1 := hK.zs.2.2.1
  have h2 := hK.mul_div_le hK.J_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.J_pos.le (hK.pow_pos' 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem L_le_J {K : Ctx d n} (hK : K.Nums) : K.L ≤ K.J :=
  div_le_self hK.J_pos.le (hK.one_le_pow 13)

theorem consecutive_rungs_curve_hypotheses {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.Nums) (rl : RungLaws K dep τ)
    (R : Ref K dep τ) (β : Blk dep) (i : ℕ) (hi : i + 1 ≤ rr K τ (G.Blk.l β)) :
    K.CurveIn R.Z (sz K dep) (rung K dep β (i + 1)) (rung K dep β i) (aP K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (rl.effectiveRungBounds (G.Blk.l β)).2.1
  have hi0 : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.conf, fun δ => (rl.size δ).2, rl.card.1, ?_, ?_, R.repP.1, R.repP.2, ?_, rl.sum.2.1⟩
  · intro h
    have := (rl.rung_injective β β (i + 1) i hi1 hi0 h).2
    omega
  · rw [rl.size_rung β i hi0, rl.size_rung β (i + 1) hi1]
    have h1 := size_add_logBound_le_rungHeight hK
    have h2 := hK.zs.2.1
    push_cast
    linarith
  · have e1 : (fun j => aP K dep τ (rung K dep β (i + 1), j)) = wtN (G.Blk.j β) (i + 1) :=
      funext fun j => rl.profile_rung β (i + 1) j hi
    have e0 : (fun j => aP K dep τ (rung K dep β i, j)) = wtN (G.Blk.j β) i :=
      funext fun j => rl.profile_rung β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact rl.interlace β i
end

theorem goodExistsOf : GoodExistsOf := by
  intro kits rungCombinatoricsOf₂ mildClosure stepMove A d n ι _ _ K dep τ hK hS R cuts M hcuts hM hMb
  obtain ⟨-, -, -, -, -, -, -, mostMono, mostAnd, mostAll, mostExists, mostOfForall, -, mostNotDvd, -⟩ := kits.world
  obtain ⟨-, -, -, transfer, -⟩ := kits.rep
  have hN := hK.num
  have rl := rungCombinatoricsOf₂ K dep τ hN hS
  have ml := mildClosure K hN
  have hμ := hN.mu_nonneg
  have hStep := mostAll K.S (Finset.univ : Finset (EffectiveUpperChainIndex K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + sz K dep (rung K dep x.1 x.2) + K.zX ≤ sz K dep (rung K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → IsCarriedByNearlyFixingElement (A := A) (q := P) R.Z ((A.pl P).nu ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (rung K dep x.1 ((x.2 : ℕ) + 1))
          (v (rung K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (rung K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1)
      · exact mostMono K.S _ _ _ _ (stepMove K hK R.Z (sz K dep) _ _ (aP K dep τ) R.yp
          (consecutive_rungs_curve_hypotheses hN rl R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact mostMono K.S 0 _ _ _ (mostOfForall K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.Low (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine ml.low _ _ (ml.smul (K.Q ^ 24) 1 R.y₀ R.rep₀'.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.Q_ge; omega) (by norm_num)
  have hCut := mostAll K.S cuts.toFinset K.S.lost
    (fun ω P => A.col P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => mostMono K.S _ _ _ _
      (transfer K.S _ _ hy₀ (ml.low 1 _ (R.repΘ ω).1 (hN.nat_one_le_pow 60))) le_rfl fun P _ h => h.1
  have hNot := mostNotDvd K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have hAll := mostAnd K.S _ _ _ _ (mostAnd K.S _ _ _ _ hStep hCut) hNot
  have hU : ((Finset.univ : Finset (EffectiveUpperChainIndex K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast rl.card.2.1
  have hQ15 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_le_pow (show 1 ≤ 15 by norm_num)
  have hC : (cuts.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le cuts).trans hcuts) hQ15
  have hQ20 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.pow_le_pow (show 1 ≤ 20 by norm_num)
  have hQJ : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right hQ20 hN.J_pos.le).trans hN.pow_mul_J_le_mu
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.Q_ge']) hμ
  have hUμ := mul_le_mul_of_nonneg_right hU hμ
  have hCl := mul_le_mul hC hN.lost.2.1 hN.lost.1 (hN.pow_pos' 15).le
  have h100 := mul_le_mul_of_nonneg_right (hN.mul_pow_le (show 15 < 60 by norm_num)) hμ
  have hQμ : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.pow_pos' 15).le hμ
  obtain ⟨q, hq, ⟨hqS, hqC⟩, hqM, -⟩ := mostExists K.S _ _ hAll (hN.lt_card (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.lP := (K.S.hP q hq).2
  have hlq0 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hzL := size_add_logBound_le_rungHeight hN
  have hlP0 := hN.zs.2.1
  have hzJ := hN.zs.2.2.1
  have hLJ := L_le_J hN
  have hpos : 0 ≤ (K.L - K.zX) / Real.log (q : ℕ) := div_nonneg (by linarith) hlq0.le
  have hhi : (⌊(K.L - K.zX) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.zX :=
    (le_div_iff₀ hlq0).1 (Nat.floor_le hpos)
  have hlo : K.L - K.zX < ((⌊(K.L - K.zX) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hlq0).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.zX) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hlq0).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.zX) / Real.log (q : ℕ)⌋₊, ⟨hq, hmpos, by linarith, hhi, fun β i hi => ?_⟩, hqM,
    fun ω hω => hqC ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (rl.effectiveRungBounds (G.Blk.l β)).2.1)
  have hgap : (⌊(K.L - K.zX) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + sz K dep (rung K dep β i) + K.zX ≤
      sz K dep (rung K dep β (i + 1)) := by
    rw [rl.size_rung β i hi1.le, rl.size_rung β (i + 1) hi1]
    push_cast
    linarith
  exact hqS ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hgap (by linarith [hN.zs.1])

end AbcNumberFields.E.Scale
