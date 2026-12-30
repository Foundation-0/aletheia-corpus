module

public import AbcConjecture.Foundations.Heights.Transfer.FiberBounds
public import AbcConjecture.Foundations.Heights.NodeIncrement.HeightInequality
import AbcConjecture.Foundations.Heights.NodeIncrement.Scale

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.NodeGain
variable {R : Regime} {S : Setup R}

def nodes (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem nodes_injective (k : ℕ) : Function.Injective (nodes k) := fun v w h => by
  simp only [nodes] at h
  exact Fin.ext (by omega)

def den : LimitPlaceIndex → IntegerSeq
  | .fin _ => 1
  | .inf u => cst u
theorem form_eq (𝔭 : LimitPlaceIndex) (X Y : IntVariableSeq) : 𝔭.form X Y = den 𝔭 • X + 𝔭.mult • Y := by
  cases 𝔭 <;> simp [LimitPlaceIndex.form, den, LimitPlaceIndex.mult]
theorem exp_mult_den {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) : R.Exp 𝔭.mult ∧ R.Exp (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, Regime.exp_const 1⟩, ⟨Regime.exp_const 1, h.2.1⟩]
theorem off_nodes {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.mult i) (den 𝔭 i) ∧ ∀ v, 𝔭.mult i ≠ nodes k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendsto_depth {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_log

theorem limit_ineq {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.Rep y x.1) (hz : S.Rep z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * HCone.nrm (y i).ctr ^ 2 -
      k * (L i * HCone.nrm (z i).ctr * HCone.nrm (y i).ctr) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * nrm x ^ 2 - k * (l * nrm c * nrm x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (Setup.Rep.tendsto_nrm hy).2.1
  have nz := (Setup.Rep.tendsto_nrm hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (Setup.Adm.tendsto_ht hy.1).1).sub ((Setup.Adm.tendsto_ht hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, Regime.tendsto_J.eventually_gt_atTop 0] with i hi hJ
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.FibData Z α γ w (k + 1) (nodes k) a)

abbrev rng (S : Setup R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem equal (i : ℕ) : Equal S.d (F.E i) (rng S a i) (S.d.D (F.zt i)) (HCone.nrm (F.zt i).ctr) where
  gz v := by rw [F.gz, nodes, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.D_mv _ (F.rep.1.fin i)
  norm v := by
    have ctr : (F.g v i • F.zt i).ctr = F.g v i • (F.zt i).ctr := by
      rw [LeveledPartitionPartyModel.smul_def, Fil.ctr, LeveledPartitionPartyModel.mean_mv]; rfl
    rw [F.z, ctr, HCone.nrm, HCone.nrm, ← dist_smul (F.g v i) (F.zt i).ctr 0, LeveledPartitionPartyModel.smul_def _ _ 0,
      LeveledPartitionPartyModel.mv_zero]

theorem label_zero (i : ℕ) : (F.E i).z 0 = F.zt i := by
  rw [F.z, F.g_one 0 rfl, Pi.one_apply, one_smul]

theorem tendsto_err : Tendsto (fun i => twistedFiberError S.c₀ (k + 1) (rng S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.H_eq]
  exact tendsto_fiberError_div _ _ _ (ceil_le S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem place_fin {u : ℕ → ℕ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hy : S.Rep y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).fib (qq (u i, 1))) :
    (LimitPlaceIndex.fin u).depth R * nrm x ^ 2 - k * ((LimitPlaceIndex.fin u).depth R * nrm (S.clip a (S.K Z w)) * nrm x) + S.ht y -
      (k + 1) * S.ht F.zt ≤ (LimitPlaceIndex.fin u).depth R * (S.place _).auxiliaryFunction₃ x ((S.place (.fin u)).ν (S.clip a (S.K Z w))) := by
  have zero : (LimitPlaceIndex.fin 1).depth R = 0 := by
    simpa [LimitPlaceIndex.depth, LimitPlaceIndex.u, Regime.sz] using Regime.lim_eq (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have gain := S.finiteIncrement_eq_depth_mul_busemann u 1 u 1 x (S.clip a (S.K Z w)) (by simp) hu zero (Regime.exp_const 1) (by simp)
  rw [Nat.cast_one, one_smul] at gain
  rw [← gain]
  refine limit_ineq hy F.rep (tendsto_depth hu).1 (S.tendsto_finiteIncrement hu.2.1 hy F.rep) (tendsto_err F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [label_zero, LimitPlaceIndex.u] using (equal F i).fin S.hA.twistedFiber hi

theorem place_inf {u : ℕ → ℕ} (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (hy : S.Rep y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).fib (qq (1, u i)) ∧ HarderNarasimhan.IsIntegerLabel (y i) (F.E i).RR) :
    (LimitPlaceIndex.inf u).depth R * nrm x ^ 2 - k * ((LimitPlaceIndex.inf u).depth R * nrm (S.clip a (S.K Z w)) * nrm x) + S.ht y -
      (k + 1) * S.ht F.zt ≤ (LimitPlaceIndex.inf u).depth R * (S.place _).auxiliaryFunction₃ x ((S.place (.inf u)).ν (S.clip a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) ((k + 1) * rng S a i) ∧ HarderNarasimhan.IsIntegerLabel (F.zt i) (rng S a i) ∧
      (((k + 1) * rng S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (rng S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, ceil_le S (2 * a)] with i e hi hr
    have big : (((k + 1) * rng S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, big, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) big, ?_⟩
    · simpa [HarderNarasimhan.Data.RR, F.range, rng] using e.2
    · simpa only [label_zero, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendsto_depth hu).1.mul
    ((S.infLink hu).bInf x (S.clip a (S.K Z w)) y F.zt _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine limit_ineq hy F.rep (tendsto_depth hu).1
    (G := fun i => S.d.bInf (y i) (F.zt i) ((k + 1) * rng S a i) (rng S a i) (u i)) (lim.congr' ?_)
    (tendsto_err F) k ?_
  · filter_upwards [log] with i hi
    simp only [LimitPlaceIndex.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [label_zero, LimitPlaceIndex.u] using (equal F i).inf S.hA.twistedFiber hi

theorem place_ineq {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hy : S.Rep y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).fib (qq (𝔭.mult i, den 𝔭 i)) ∧ HarderNarasimhan.IsIntegerLabel (y i) (F.E i).RR) :
    𝔭.depth R * nrm x ^ 2 - k * (𝔭.depth R * nrm (S.K Z w) * nrm x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.place 𝔭).auxiliaryFunction₃ x ((S.place 𝔭).ν (S.clip a (S.K Z w))) := by
  have main : 𝔭.depth R * nrm x ^ 2 - k * (𝔭.depth R * nrm (S.clip a (S.K Z w)) * nrm x) + S.ht y -
      (k + 1) * S.ht F.zt ≤ 𝔭.depth R * (S.place 𝔭).auxiliaryFunction₃ x ((S.place 𝔭).ν (S.clip a (S.K Z w))) := by
    cases 𝔭
    exacts [place_fin F h hy (e.mono fun _ => And.left), place_inf F h hy e]
  have depth := (tendsto_depth h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.clip_nrm_le a _, S.D_le_ht hy, F.ht]

end AbcFoundations.Heights.NodeGain
