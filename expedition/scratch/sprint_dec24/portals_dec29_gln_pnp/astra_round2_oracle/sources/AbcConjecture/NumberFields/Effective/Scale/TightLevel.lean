import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem tightLevelOf : TightLevelOf := by
  intro kits mild rp A d n ι _ _ K dep τ a hK _ w x b hx hnrm hD
  have ML := mild K hK
  have RL := rp K hK (BlockVariableName dep)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMono, hComp⟩ := kits.spread
  obtain ⟨hLe, hL2, hLpos, hLρ⟩ := hK.ceil_er_four_bounds
  set L : ℕ := ⌈K.er 4⌉₊
  have hx1 : K.Mild 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨hrf, hrl, hrD, hrn, -, c, hc1, hc2, hcut⟩ :=
    kits.exact.t5 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.vol hfin hlab hLpos
  set r := Heights.FiltrationInterval.rest ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2 : K.Mild 2 r := by
    unfold Ctx.Mild
    refine ⟨hrf, hrl.mono (by omega), ?_⟩
    have h0 := hK.D₀_pos
    push_cast at hDx ⊢
    linarith
  have h2Q : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.Q_ge.trans (Nat.le_self_pow (by norm_num) _))
  have hMid : K.Mid r := ML.mid 2 r hr2 h2Q
  have hshx := RL.shaped a.F w x (K.er 60) 100 1 hx
  have hshr := hComp K.S a.F x (K.er 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ) (FiltrationInterval.restLev ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0))
    (FiltrationInterval.lev_rest _ _) (FiltrationInterval.lipschitz_restLev _ _) hshx
  have hπ := hK.prob.1
  have hμ := hK.mu_nonneg
  have hQ10 := hK.one_le_pow 10
  have hshr' : Spread.Shaped K.S a.F r (K.er 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    hMono K.S a.F r _ _ _ _ _ _ hshr le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.er 60) hMid (hK.errorUnit_pos₂ 60).le hshr'
  have hJ := hK.J_pos
  have hlam := hK.one_le_lam
  have hlJ : 0 ≤ K.lam * K.J := by positivity
  have e9 : (K.Q : ℝ) * K.er 10 = K.er 9 := hK.Q_mul_er_succ 9
  have e49 : (K.Q : ℝ) ^ 11 * K.er 60 = K.er 49 := hK.pow_mul_errorUnit (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.er 4 * K.er 4 = K.er 8 * K.lam := Ctx.Nums.errorUnit_mul_errorUnit (K := K) 4 4
  have m40 := hK.hundred_mul_er_le_of_lt (i := 9) (j := 40) (by norm_num)
  have m49 := hK.hundred_mul_er_le_of_lt (i := 9) (j := 49) (by norm_num)
  have m9 := hK.hundred_mul_er_le_of_lt (i := 8) (j := 9) (by norm_num)
  have p4 := hK.errorUnit_pos₂ 4
  have p10 := hK.errorUnit_pos₂ 10
  have p40 := hK.errorUnit_pos₂ 40
  have t1 : K.er 10 * K.J * nrm r.ctr ≤ K.er 9 * (K.lam * K.J) := by
    calc K.er 10 * K.J * nrm r.ctr ≤ K.er 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans hnrm) (by positivity)
      _ = (K.Q * K.er 10) * (K.lam * K.J) := by ring
      _ = K.er 9 * (K.lam * K.J) := by rw [e9]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.er 60 = K.er 49 * (K.lam * K.J) := by
    rw [← e49]; ring
  have t3 : K.er 40 * K.J ≤ K.er 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg p40.le hJ.le)
    nlinarith
  have t4 : K.er 49 * (K.lam * K.J) + K.er 40 * (K.lam * K.J) ≤ K.er 9 * (K.lam * K.J) :=
    by nlinarith
  have t5 : 4 * (K.er 9 * (K.lam * K.J)) ≤ K.er 8 * (K.lam * K.J) := by nlinarith
  have hyp370 : -TwistedHeight₂ d a.q a.Λ r + TwistedHeight₂ d a.q a.Λ x ≤ K.er 8 * (K.lam * K.J) := by
    have hD' : TwistedHeight₂ d a.q a.Λ x ≤ 2 * (K.er 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2
    linarith [Int.floor_le b]
  · by_contra hlt
    push_neg at hlt
    have hLpos' : (0 : ℝ) < L := by exact_mod_cast hLpos
    have h1 : (L : ℝ) * Phi d a.q a.Λ (x.step c) < (L : ℝ) * (-(K.er 4 * K.J)) := mul_lt_mul_of_pos_left hlt hLpos'
    have h2 : (L : ℝ) * (-(K.er 4 * K.J)) ≤ K.er 4 * (-(K.er 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.er 4 * (-(K.er 4 * K.J)) = -(K.er 8 * (K.lam * K.J)) := by
      rw [show K.er 4 * (-(K.er 4 * K.J)) = -((K.er 4 * K.er 4) * K.J) by ring, e8]; ring
    linarith

end AbcNumberFields.E.Scale
