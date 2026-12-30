import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement
import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.OneIndex
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TwistWindowOf

theorem bAt_bot (A : Host) (q : Nat.Primes) (n : A.X q) : A.B.bAt q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl q).bar_bot, Closed.bSub_bot n.pt.2]

theorem bAt_top (A : Host) (q : Nat.Primes) {n : A.X q} (hn : (A.pl q).vol n = 0) :
    A.B.bAt q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed.bSub_top (ι := Unit) n.pt.2
  rw [Closed.pow_unit] at top
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl q).bar_top, top]
  exact mul_eq_zero_of_right _ hn

theorem b_eq_integral_bAt (A : Host) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite) {n : A.X q}
    (hn : (A.pl q).vol n = 0) : (A.pl q).b y n = ∫ c, A.B.bAt q (y.step c) n := by
  simp only [(A.pl q).b_eq_integral y hy n hn, ArithOver.bAt, A.B.bar_unit]

theorem rest_const (A : Host) (a c : ℝ) (k : ℝ≥0) :
    Heights.FiltrationInterval.rest a k (Fil.const c : A.M.F) = Fil.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [Heights.FiltrationInterval.rest_step, Fil.const_step, Fil.const_step, Fil.const_step]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem norm_centre_collapse_le (A : Host) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    nrm (Heights.FiltrationInterval.rest a k y).ctr ≤ nrm y.ctr := by
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have center : dist y (Fil.const (Fil.mean y)) = nrm y.ctr := by
    have e := Fil.dist_const_sq hm y (Fil.mean y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (nrm_nonneg _) two_ne_zero).1 e
  calc nrm (Heights.FiltrationInterval.rest a k y).ctr
      ≤ dist (Heights.FiltrationInterval.rest a k y) (Fil.const (max (min (Fil.mean y) a) (Fil.mean y + -(k : ℝ)))) :=
        Fil.norm_centered_le_dist_const hm _ _
    _ = dist (Heights.FiltrationInterval.rest a k y) (Heights.FiltrationInterval.rest a k (Fil.const (Fil.mean y) : A.M.F)) := by
        rw [rest_const]
    _ ≤ dist y (Fil.const (Fil.mean y)) := Heights.FiltrationInterval.dist_rest_le _ _
    _ = nrm y.ctr := center

end TwistWindowOf

open TwistWindowOf in
theorem twistWindow_of (split : TwistA.WindowSplit) : TwistWindow := by
  intro A q n y R L a hn hfin hlab hL
  have zfin : A.Fin' (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) := hfin.of_steps Heights.FiltrationInterval.onChain_rest
  have degSplit := split A y R hlab a L (fun S => A.deg S) A.deg_bot A.deg_top
  have bSplit := split A y R hlab a L (fun S => A.B.bAt q S n) (bAt_bot A q n) (bAt_top A q hn)
  have window_nonpos : ∑ i ∈ Finset.Ioc a (a + L), A.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.deg_nonpos (hfin.2 _)
  refine ⟨⟨zfin, Heights.FiltrationInterval.intLab_rest a L hlab, ?_⟩, norm_centre_collapse_le A _ _ y, ?_, ?_⟩
  · simp only [Host.D]
    linarith
  · intro P
    ext1
    funext c
    rw [Host.reduceFiltration_step, Heights.FiltrationInterval.rest_step, Heights.FiltrationInterval.rest_step]
    split_ifs <;> rfl
  · obtain ⟨l, hl, best⟩ := (Finset.Ioc a (a + L)).exists_max_image (fun j : ℤ => A.Phi q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have sumPhi := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L)) (fun j : ℤ => A.Phi q n (y.step (j : ℝ))) _ best
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at sumPhi
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.Phi q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.bAt q (y.step (i : ℝ)) n := by
      simp only [Host.Phi, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.bAt q (y.step c) n) =
        Real.log q * (∫ c, A.B.bAt q ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.bAt q (y.step (i : ℝ)) n := by
      rw [bSplit, mul_add]
    simp only [Host.TwistedHeight, Host.D]
    rw [b_eq_integral_bAt A q zfin.1 hn, b_eq_integral_bAt A q hfin.1 hn]
    linarith

end AbcNumberFields.DegreeFree.Laws
