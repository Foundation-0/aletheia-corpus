module
public import AbcConjecture.Foundations.WittJets.ExactJets.Cone
import AbcConjecture.Foundations.WittJets.ExactJets.JetProjection.ShearCommutators
import AbcConjecture.Foundations.WittJets.ExactJets.JetProjection.TopDigitCopies
import AbcConjecture.Foundations.JetTheory.MeetLift.Basic

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace Sys

private theorem sh_pow_one (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : WindowJets.Sh ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact JetProj.sh_trans (S.isNormalPoint_exactJet hγ hj) (S.isNormalPoint_exactJet hγ mid) (S.isNormalPoint_exactJet hγ hj').eqv (ih mid (by omega)) step

theorem sh_pow (hγ : IsWindowProfile p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    WindowJets.Sh ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.sh_pow_one hγ hj hj' h).mul χ

theorem condProj_jet_succ (hγ : IsWindowProfile p γ) (hj : j + 1 ≤ n) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) :
    prZ (red p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hj₀ : j ≤ n := j.le_succ.trans hj
  have hL : Unif (red p (j + 1) ∘ E) := hE.comp (balanced_red hj)
  have low : red p j ∘ red p (j + 1) ∘ E = red p j ∘ E := funext fun ω => red_red j.le_succ hj _
  have upper := JetProj.norm_condProj_le_norm_digitSum (D := D) (fun _ => hγ.1) hL ((S.isNormalPoint₂ γ (j + 1) hγ).eqv.fix hL) (S.near γ _ _ hγ hL)
  rw [low, ← (S.near γ j _ hγ (hE.comp (balanced_red hj₀))).law.2.1] at upper
  have lower := (proj_cone (cone_fix _).1 (cone_fix _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.G_fix hγ hj₀ hE)
  have sq := S.gram γ γ n _ _ E hγ hγ hj₀ hj₀ hE
  rw [min_self, coneInner_self] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj hj₀ hE, min_eq_right j.le_succ, ← sq] at lower
  exact MeetLift.eq_of_norm_le_of_norm_sq_le_inner upper lower

end Sys
end AbcFoundations.WittJets
