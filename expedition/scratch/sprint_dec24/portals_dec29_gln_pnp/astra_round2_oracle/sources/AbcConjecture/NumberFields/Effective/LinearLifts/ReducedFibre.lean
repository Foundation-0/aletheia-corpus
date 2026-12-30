import AbcConjecture.NumberFields.Effective.LinearLifts.Statement
import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Curve
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.OnePrime

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node nodeData off_of_ne zData)
open AbcNumberFields.LiftsT (LiftLevelAtScale)

theorem reducedFibre : ReducedFibre := by
  intro _ A d C s _ _ k z R Q hf hz hA hok hQ hk hR hlog hD
  haveI : LiftsT.Bd (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans (LiftsT.Bd.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := LiftsT.eventually_adm.1 (LiftsT.most_not_dvd h₀ 2) s hok
  obtain ⟨_, _, _, anti⟩ := LiftsT.eventually_adm.1 LiftsT.eventually_er_ti_pos_antitone_atScale s hok
  obtain ⟨ht, htl, hlJ⟩ := LiftsT.eventually_adm.1 LiftsT.ev_pos s hok
  have hl : 2 ≤ s.lam := ht.trans htl
  have RR : ((zData z R hf hz).RR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (zData z R hf hz).RR = k * R := by simp [HarderNarasimhan.Data.RR, zData, nodeData]
    rw [this, Nat.cast_mul]
    gcongr
  have exists_place_above₆ := LiftsT.eventually_adm.1 (LiftsT.op_fib hA h₀ 5 (LiftsT.lv (by intro _ _; omega))) s hok
    (zData z R hf hz) (RR.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (exists_place_above₆.and (hdvd k Q hQ hk hlog)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hlJ.trans (this.trans p.2.1))
    have hc := Double.node_injective (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := nodeData (M := (A.res p.1).M) hc (fun v => A.reduceFiltration p.1 (z v)) R
      fun v => Arith.isIntegerLabel_reduceFil _ (hz v)
    have off : D.Off ((Q : ℤ), (1 : ℤ)) := off_of_ne D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.fib ((Q : ℤ), (1 : ℤ)) = hZ p.1 (node k) D.z Q := by
      rw [integerNodeFiber_eq_fib p.1 hc (A.res p.1).mass D (fun v => Double.nodeMat_node _ v), ← D.hnCurve_fiber_of_off off, Int.cast_one]
    have h₂ := lipschitz_dist_integerNodeFiber_le p.1 hc D.z x Q
    have h₃ : s.ti 5 ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((zData z R hf hz).H : ℝ) * (zData z R hf hz).RR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
