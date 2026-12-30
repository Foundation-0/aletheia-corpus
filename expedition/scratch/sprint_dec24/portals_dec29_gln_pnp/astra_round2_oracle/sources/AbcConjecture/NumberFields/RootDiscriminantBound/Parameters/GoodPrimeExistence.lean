import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (wtN)
open AbcNumberFields.G (Blk BlockVariableName)

namespace GoodExists

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sizeX_add_logBound_le_L {K : Ctx A n} (hK : K.Nums) : K.zX + K.S.lP ≤ K.L := by
  have h1 := hK.zs.2.2.1
  have h2 := hK.mul_div_le hK.J_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.J_pos.le (hK.pow_pos' 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem two_mul_sizeX_le_L {K : Ctx A n} (hK : K.Nums) : 2 * K.zX ≤ K.L := by
  have h1 := hK.zs.2.2.1
  have h2 := hK.mul_div_le hK.J_pos.le (show 13 < 60 by norm_num)
  have h3 := hK.zs.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.J_pos.le (hK.pow_pos' 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem L_le_J {K : Ctx A n} (hK : K.Nums) : K.L ≤ K.J :=
  div_le_self hK.J_pos.le (hK.one_le_pow 13)

theorem low_smul {K : Ctx A n} (hK : K.Nums) (ml : MildLaws K) {c : ℕ} (y : A.M.F)
    (hy : K.Mild (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.Low (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine ml.low _ _ (ml.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.Q_ge; omega) (by omega)

theorem most_step (stepMove : StepMove) {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.Nums) (ml : MostLaws K.S) (rl : RungLaws K dep τ) (R : Ref K dep τ) (x : UpperChainIndex K dep) :
    K.S.Most K.μ fun P => (x.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + sz K dep (rung K dep x.1 x.2) + K.zX ≤
        sz K dep (rung K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      IsCarriedByMove (X := A.X P.1) R.Z ((A.pl P.1).nu ((m : ℝ≥0) • R.yp))
        (each (addTo (rung K dep x.1 ((x.2 : ℕ) + 1)) (rung K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (rl.rungBounds (G.Blk.l x.1)).2.1
    have hi0 : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hne : rung K dep x.1 ((x.2 : ℕ) + 1) ≠ rung K dep x.1 x.2 := by
      intro h
      have := (rl.rung_injective _ _ _ _ hi1 hi0 h).2
      omega
    have hkind : Kind.int (rung K dep x.1 ((x.2 : ℕ) + 1)) = Kind.int (rung K dep x.1 x.2) :=
      (rl.kind.1 _ _).trans (rl.kind.1 _ _).symm
    have hgap : sz K dep (rung K dep x.1 x.2) + 2 * K.zX ≤
        sz K dep (rung K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [rl.size_rung _ _ hi0, rl.size_rung _ _ hi1]
      have := two_mul_sizeX_le_L hK
      push_cast
      linarith
    have e1 : (fun j => aP K dep τ (rung K dep x.1 ((x.2 : ℕ) + 1), j)) =
        wtN (G.Blk.j x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => rl.profile_rung _ _ j hx
    have e0 : (fun j => aP K dep τ (rung K dep x.1 x.2, j)) = wtN (G.Blk.j x.1) x.2 :=
      funext fun j => rl.profile_rung _ _ j (Nat.le_of_succ_le hx)
    have hint : Interlace (fun j => aP K dep τ (rung K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => aP K dep τ (rung K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact rl.interlace x.1 x.2
    exact ml.mono (stepMove K hK R.Z (sz K dep) _ _ (aP K dep τ) R.yp R.conf
      (fun δ => (rl.size δ).2) rl.card.1 hne hkind hgap R.repP.1 R.repP.2 hint) le_rfl
      fun P _ h _ => h
  · exact ml.mono (ml.of_forall (q := fun _ => True) fun _ _ => trivial) hK.mu_nonneg
      fun _ _ _ h => absurd h hx

end GoodExists

open GoodExists in
theorem goodExistsOf : GoodExistsOf := by
  intro pairCountingLawsOf transfer rungCombinatoricsOf₂ mildClosure stepMove A n ι _ _ K dep τ hN hS R cuts M hcuts hM hMb
  have ml := pairCountingLawsOf K.S
  have rl := rungCombinatoricsOf₂ K dep τ hN hS
  have mk := mildClosure K hN
  have hμ := hN.mu_nonneg
  have hl0 := hN.lost.1
  have hlμ := hN.lost_le_mu
  have hStep := ml.all (Finset.univ : Finset (UpperChainIndex K dep)) K.μ _
    fun x _ => most_step stepMove hN ml rl R x
  have hMerge := ml.all (Finset.range K.j₀) (K.S.lost + K.S.lost)
    (fun l P => A.B.col P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.col P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.copies.2.2 l (Finset.mem_range.1 hl).le).1
      have hhU := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.Q_ge; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hhU' := mk.low _ _ hhU (Nat.pow_le_pow_right hQ (by norm_num))
      exact ml.and
        (ml.mono (transfer K.S _ _ (low_smul hN mk _ hU le_rfl) hhU').2.2 le_rfl
          fun _ _ h => h.1)
        (ml.mono (transfer K.S _ _ (low_smul hN mk _ hhU le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.Low (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.copies.2.2 0 (Nat.zero_le _)).1
    rw [R.copies.1] at h0
    exact low_smul hN mk _ h0 (by norm_num)
  have hCut := ml.all cuts.toFinset K.S.lost
    (fun ω P => A.B.col P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => ml.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.repΘ' ω).1 (hN.nat_one_le_pow 200))).2.2 le_rfl fun _ _ h => h.1
  have hNot := ml.depth M (K.Q * K.J) hM hMb
  have hAll := ml.and (ml.and (ml.and hStep hMerge) hCut) hNot
  have hQ15 := hN.pow_pos' 15
  have hU : ((Finset.univ : Finset (UpperChainIndex K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast rl.card.2.1
  have hQ1 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_le_pow (show 1 ≤ 15 by norm_num)
  have hQ2 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.pow_pos' 2]) (hN.mul_pow_le (show 2 < 15 by norm_num))
  have hC : (cuts.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le cuts).trans hcuts) hQ1
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have hQJ : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.pow_le_pow (show 1 ≤ 20 by norm_num))
      hN.J_pos.le).trans hN.pow_mul_J_le_mu
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hlμ hl0 hQ15.le
  have t3 : ((Finset.range K.j₀).card : ℝ) * (K.S.lost + K.S.lost) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lost + K.S.lost)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.pow_pos' 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2 hμ
  have t4 : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.Q_ge']) hQ1) hμ
  have h100 := mul_le_mul_of_nonneg_right (hN.mul_pow_le (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hPm⟩, hPc⟩, hPd⟩ := ml.exist hAll (hN.lt_card (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.lP := (K.S.hP P hP).2
  have hlq0 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hzL := sizeX_add_logBound_le_L hN
  have hLJ := L_le_J hN
  have hzJ := hN.zs.2.2.1
  have hzs := hN.zs.1
  have hpos : 0 ≤ (K.L - K.zX) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hlq0.le
  have hhi : (⌊(K.L - K.zX) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.zX :=
    (le_div_iff₀ hlq0).1 (Nat.floor_le hpos)
  have hlo : K.L - K.zX <
      ((⌊(K.L - K.zX) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hlq0).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.zX) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hlq0).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.zX) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.win P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hPm l (Finset.mem_range.2 hl)⟩, hPd,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (rl.rungBounds (G.Blk.l β)).2.1)
  have hgap : (⌊(K.L - K.zX) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      sz K dep (rung K dep β i) + K.zX ≤ sz K dep (rung K dep β (i + 1)) := by
    rw [rl.size_rung β i hi1.le, rl.size_rung β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hgap (by linarith)

end AbcNumberFields.DegreeFree.Layer.Bounded
