import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open Filter
open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.WittJets HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt er)
open AbcNumberFields.E.LiftsP (FromLevels Admissible TwoTowers Round)

namespace LeastSizesOf

variable [K : LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]

theorem small_lift (num : LiftsP.PrimeNumbers) (zero : LiftsP.RoundZero) (succ : LiftsP.RoundSucc)
    (small : LiftsP.SmallOfRound) (𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s) (hA : d.HeightLaws C) (adm : Admissible n 6 s)
    (h𝒮 : ∀ p, FromLevels (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : NameSampleSpace → ℤ) (hV : Fit s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.sz n 10 (ex n j)) :
    ∃ y, IsRat d y (tt s + 1) (s.lam ^ 256) ∧ AbcNumberFields.LiftsT.IsLift 𝒮 (er s 6) (er s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.ev_pos s adm.ok
  have e : ((s.lN : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : Digits (𝒮 p).W) (L : Levels D (AbcNumberFields.LiftsT.eta s) s.lN), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact h𝒮 p
  choose D L link using low
  let T : TwoTowers 6 𝒮 := ⟨D, L, fun p => (exists_levels (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → Round d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end LeastSizesOf

theorem leastSizesOf : LeastSizesOf := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h𝒮 j hj z hz hz'
  have facts := AbcNumberFields.LiftsT.eventually_adm.1 ((AbcNumberFields.LiftsT.transport (n := n) hA (le_refl 10)).and
    ((AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := 10) (by omega)).and ((AbcNumberFields.LiftsT.ev_Del n (C₀ := 10) (by omega)).and
    ((AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 1 6 (AbcNumberFields.LiftsT.T_num (by norm_num)) (by have := adm.exponent; omega)).and
    (AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale.and (AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num)))))))) s adm.ok
  obtain ⟨htr, fit, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, hJ⟩ := facts
  have hL := hasSize_sized (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.base n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) hJ])) (one_le_pow₀ hJ)) hbase
  have size : Real.exp z ≤ s.sz n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.Del n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.base n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.Del, Real.exp_log (by linarith)]
      _ ≤ (s.base n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := LeastSizesOf.small_lift num zero succ small 𝒮 hA adm h𝒮 hj _ (fit z _ hz hL)
    fun ω => (sized_le (by linarith) 0 ω).trans size
  exact htr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.GIsNormalPoint j hj).eqv, (𝒮 p).T.G_le j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end AbcNumberFields.E.LiftsS
